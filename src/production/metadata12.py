"""Check nullable string replacement and initialized byte spans in multipart metadata."""
import argparse
from itertools import product
import json
import re
from pathlib import Path
import subprocess

from multipart import Contract, Destruction, DOMAIN, NULL, ZERO as EMPTY_LENGTH, verify_destructor
from search_prefix import signed_difference
from translation import Translation
from verify import body, kids, one, parameters, require, typ

HERE = Path(__file__).resolve().parent
SLOTS = ("cur_name", "cur_filename", "cur_ctype")
FUNCTIONS = {
    "kl_ascii_strncasecmp":"int (const char *, const char *, size_t)",
    "mp_memmem":"const void *(const void *, size_t, const void *, size_t)",
    "mp_strdup":"char *(KlAllocator *, const char *, size_t)",
    "mp_quote_close":"const char *(const char *, size_t)",
    "mp_find_param":"const char *(const char *, size_t, const char *, size_t)",
    "mp_has_ctl":"int (const char *, size_t)",
    "mp_parse_disposition":"int (KlHttpMultipartReader *, const char *, size_t)",
    "mp_parse_headers":"int (KlHttpMultipartReader *)",
}


class Lower:
    """Resolve both local objects and external roles before creating comparison terms."""
    def __init__(self, ast, contract, fn, bits, difference_type):
        self.local = {}
        self.names = {}
        self.symbol = {}
        self.fields = contract.fields
        self.bits = bits
        self.difference_type = difference_type
        top = kids(ast)
        aliases = {n["name"]:n for n in top if n.get("kind")=="TypedefDecl"}
        self.native = typ(aliases["size_t"])
        names = {**FUNCTIONS,
                 "mp_free_str":"void (KlAllocator *, char **, size_t *)",
                 "kl_malloc":"void *(KlAllocator *, size_t)",
                 "memchr":"void *(const void *, int, __size_t)",
                 "memcmp":"int (const void *, const void *, __size_t)",
                 "__builtin___memcpy_chk":"void *(void *, const void *, __size_t, __size_t)",
                 "__builtin_object_size":"__size_t (const void *, int)"}
        for name, signature in names.items():
            ds = [d for d in top if d.get("name") == name and d["kind"] == "FunctionDecl"]
            require(ds and all(typ(d) == signature for d in ds), "unexpected metadata callee ABI " + name)
            for d in ds:
                require(all(p["type"].get("desugaredQualType",typ(p))==self.native
                            for p in parameters(d) if typ(p) in {"__size_t","size_t"}),
                        "SDK count ABI differs from native allocation size")
                if name.startswith("mp_"):
                    require(d.get("storageClass") == "static" and len(ds)==1 and body(d),
                            "unexpected internal function linkage")
                elif name=="kl_ascii_strncasecmp":
                    require(ds[0].get("storageClass")=="static" and body(ds[0]) and
                            (d is ds[0] or d.get("previousDecl") in {x["id"] for x in ds[:ds.index(d)]}),
                            "unlinked local comparator")
                else:
                    require(d.get("storageClass","extern") == "extern" and not body(d) and
                            d.get("mangledName",name) in (name, "_"+name) and
                            all(n["kind"] in {"ParmVarDecl","BuiltinAttr","NoThrowAttr"} for n in kids(d)) and
                            all(not kids(p) for p in parameters(d)), "unexpected external effects " + name)
                self.symbol[d["id"]] = name
        enum_alias, = [d for d in top if d.get("name")=="KlHttpMultipartErrorCode" and d["kind"]=="TypedefDecl"]
        enum, = [d for d in top if d.get("id")==one(enum_alias)["decl"]["id"]]
        err, = [d for d in kids(enum) if d.get("name")=="KL_HTTP_MP_ERR_NOMEM"]
        self.symbol[err["id"]] = "nomem"
        require(not any(n["kind"] not in {"ParmVarDecl","CompoundStmt"} for n in kids(fn)),
                "unsupported metadata declaration")
        for p in parameters(fn):
            require(not kids(p),"effectful parameter")
            self.bind(p)

    def bind(self, d):
        require(not d.get("storageClass") and not d.get("tls") and d.get("name"), "unexpected local duration")
        name = d["name"]
        self.names[name] = self.names.get(name,0)+1
        role = name if self.names[name] == 1 else name+str(self.names[name])
        require(role not in self.local.values() and role not in self.symbol.values(), "ambiguous local role")
        self.local[d["id"]] = role
        return role

    def term(self, n):
        k = n.get("kind")
        if not k: return "_"
        t = typ(n)
        ch = kids(n)
        if k == "ParenExpr": return self.term(one(n))
        if k == "DeclRefExpr":
            key = n["referencedDecl"]["id"]
            require(key in self.local or key in self.symbol, "unknown binding in metadata")
            return self.local.get(key,self.symbol.get(key))
        if k == "VarDecl":
            role = self.bind(n)
            require(len(ch)<=1 and (t in {"int","unsigned char","char","size_t","const char *","char *"}),
                    "unmodeled local type")
            return ("var",role,t,*map(self.term,ch))
        if k == "DeclStmt": return self.term(one(n))
        if k == "CharacterLiteral":
            require(t=="int","nonstandard character literal")
            return "ch"+str(n["value"])
        if k == "IntegerLiteral":
            require(t=="int" or (int(n["value"])==2**self.bits-1 and t == self.native),
                    "unmodeled integer type")
            return "MAX" if t != "int" else n["value"]
        if k == "StringLiteral":
            require(t.startswith("char[") and n.get("value"), "unmodeled string literal")
            return n["value"]
        if k == "MemberExpr":
            require(n.get("isArrow") and n["referencedMemberDecl"] in self.fields and
                    self.term(one(n))=="mr", "foreign package field")
            return "."+self.fields[n["referencedMemberDecl"]]
        if k in {"ImplicitCastExpr","CStyleCastExpr"}:
            a = one(n)
            b = typ(a)
            c = n["castKind"]
            child = self.term(a)
            if c in ("LValueToRValue","NoOp"):
                require(b==t or (b=="const char" and t=="char") or (b=="char *" and t=="const char *") or (b=="void *" and t=="const void *"), "non-value-preserving conversion")
            elif c=="IntegralCast":
                pair = (b,"size_t" if t in {self.native,"__size_t"} else t)
                allowed = {("int","size_t"),("unsigned char","int"),("char","int"),("char","unsigned char"),
                           ("int","unsigned char"),("int","char"),("int","KlHttpMultipartErrorCode")}
                if a.get("type",{}).get("desugaredQualType",b) == self.difference_type and t=="size_t":
                    require(k=="CStyleCastExpr" and isinstance(child,tuple) and child[0]=="-",
                            "unknown conversion to size")
                    return ("distance",child)
                require(pair in allowed and (pair[1]!="size_t" or child in {"0","1","2","5","9","12","19"}) and
                        (t!="char" or child=="ch0") and (t!="KlHttpMultipartErrorCode" or child=="nomem"),
                        "unmodeled integral conversion "+str(pair))
                if t=="unsigned char": return ("uchar",child)
            elif c=="NullToPointer":
                require(child in ("0","NULL") and t in ("void *","const void *","char *","const char *"), "unmodeled null")
                return "NULL"
            elif c=="BitCast":
                require((b,t) in {("void *","char *"),("void *","const char *"),("const void *","const char *"),
                                   ("char *","void *"),("char *","const void *"),("const char *","const void *")},
                        "unknown pointer recovery "+str((b,t)))
            elif c=="ArrayToPointerDecay":
                require(a["kind"]=="StringLiteral" and t=="char *","nonliteral decay")
            else:
                require(c in ("FunctionToPointerDecay","BuiltinFnToFnPtr") and a["kind"]=="DeclRefExpr" and
                        a["referencedDecl"]["id"] in self.symbol, "unsupported conversion "+c)
            return child
        if k in {"BinaryOperator","CompoundAssignOperator","UnaryOperator"}:
            return (n["opcode"], *map(self.term,ch))
        if k=="CallExpr":
            require(self.term(ch[0]) in self.symbol.values(), "indirect metadata operation")
            return tuple(map(self.term,ch))
        names={"CompoundStmt":"seq","IfStmt":"if","ReturnStmt":"ret","WhileStmt":"while","ForStmt":"for",
               "BreakStmt":"break","ContinueStmt":"continue","ArraySubscriptExpr":"at","ConditionalOperator":"?"}
        require(k in names,"unsupported metadata syntax "+k)
        return (names[k], *map(self.term,ch))


def render(term, level=0):
    """Readable prefix terms with quoted atoms and significant operand order."""
    if isinstance(term, str):
        return json.dumps(term) if re.search(r'[\s()"\\]', term) else term
    op, *args = term
    rendered = [render(a,level+1) for a in args]
    sep = "\n" + "  "*(level+1) if op=="seq" else " "
    return "(" + op + "".join(sep + a for a in rendered) + ")"


def range_edges(size_max, ptrdiff_max):
    from method import CAP as length, COUNT as count, LIMIT as offset, USED as inner
    from method import ONE, ZERO, literal, possible
    edges = []
    def check(label, facts, goals):
        facts = [length,count,offset,inner,literal(ptrdiff_max)-length,*facts]
        require(possible(facts),"infeasible metadata cut: "+label)
        for g in goals:
            require(not possible([*facts,ZERO-g-ONE]),"missing range fact: "+label)
        edges.append(label)
    check("matched separator leaves a readable suffix",[length-offset-literal(2)],
          [length-offset-literal(2),literal(ptrdiff_max)-offset,length-(offset+literal(2))])
    check("colon splits line into name and value",[length-count,count-offset-ONE],
          [length-count,count-(offset+ONE),literal(ptrdiff_max)-offset])
    check("skip one space or leading quote",[count-ONE,length-offset-count],
          [length-(offset+ONE)-(count-ONE),count-ONE])
    check("trim final byte",[count-ONE,length-offset-count],
          [length-ONE-(offset+count-ONE),count-ONE])
    check("literal parameter comparison and returned end",[count-ONE,length-offset-count],
          [length-offset-count,length-offset-ONE,literal(ptrdiff_max)-(offset+count)])
    check("quote tests including escaped trailing backslash",[length-offset-ONE],
          [literal(size_max)-(offset+literal(2)),length-offset-ONE])
    check("skip quoted parameter remains within value",[length-inner-ONE,inner-offset-ONE],
          [length-(inner+ONE),inner+ONE-offset-ONE])
    check("substring end and search loop increment",[count-ONE,length-offset-count],
          [literal(size_max)-(offset+ONE),length-offset-count])
    check("string allocation has room for terminator",[length-offset-count],
          [literal(size_max)-(count+ONE),count+ONE-count-ONE])
    return edges


# A closed slot is null or the sole permission to a live allocation of the
# recorded length + 1 in the reader's allocator. A pending slot owns a fresh
# allocation but has not installed its extent. Its symbol is the RHS length
# binding. Closed states quotient unobservable fresh identities by renaming.
EMPTY, OWNED = "null", "owner"


class Inventory:
    def __init__(self, programs):
        self.programs = programs

    @staticmethod
    def closed(state):
        require(all(v in (EMPTY,OWNED) for v in state),"return or loop head with unmatched string extent")

    @staticmethod
    def update(state,idx,val):
        return (*state[:idx],val,*state[idx+1:])

    def disposition(self,state):
        self.closed(state)
        return self.execute(self.programs["mp_parse_disposition"],state)

    def execute(self,node,state):
        op,*args = node
        if op == "seq":
            paths = {("next",state)}
            for stmt in args:
                paths = {(edge,out) for reason,cur in paths for edge,out in
                         (self.execute(stmt,cur) if reason=="next" else {(reason,cur)})}
            return paths
        if op=="mp_free_str":
            alloc,ptr,extent = args
            require(alloc==".alloc" and ptr[0]==extent[0]=="&","incorrect field-address arguments")
            slot = ptr[1][1:]
            require(slot in SLOTS and extent[1] == "."+slot+"_len" and state[SLOTS.index(slot)] in (OWNED,EMPTY),
                    "wrong sized-release place or unresolved allocation extent")
            return {("next",self.update(state,SLOTS.index(slot),EMPTY))}
        if op == "=" and isinstance(args[0],str) and args[0].startswith("."):
            place = args[0][1:]
            if place in SLOTS:
                i=SLOTS.index(place)
                rhs=args[1]
                require(state[i]==EMPTY and rhs[0:2]==("mp_strdup",".alloc"),
                        "overwriting owner or incorrect allocation domain")
                return {("next",self.update(state,i,v)) for v in (EMPTY,("pending",rhs[3]))}
            if place.endswith("_len") and place[:-4] in SLOTS:
                i=SLOTS.index(place[:-4])
                require(state[i]==("pending",args[1]),"release size differs from allocated extent")
                return {("next",self.update(state,i,OWNED))}
            require(place=="last_error","unexpected resource mutation")
        if op=="if":
            cond,yes,*no=args
            false = no[0] if no else ("seq",)
            if isinstance(cond,tuple) and cond[0]=="!" and cond[1] in {"."+s for s in SLOTS}:
                return self.execute(yes if state[SLOTS.index(cond[1][1:])]==EMPTY else false,state)
            if isinstance(cond,tuple) and cond[0]=="<" and isinstance(cond[1],tuple) and cond[1][0]=="mp_parse_disposition":
                return {(edge,end) for result,after in self.disposition(state)
                        for edge,end in self.execute(yes if result=="error" else false,after)}
            return self.execute(yes,state) | self.execute(false,state)
        if op=="while":
            # The fixed point contains all reachable loop heads. Scalar guards
            # are abstracted by either result, making the resource proof universal.
            exits=set()
            heads=[state]
            seen=set()
            while heads:
                head=heads.pop()
                if head in seen: continue
                seen.add(head)
                self.closed(head)
                exits.add(("next",head))
                for edge,after in self.execute(args[1],head):
                    if edge=="next": heads.append(after)
                    elif edge=="break": exits.add(("next",after))
                    else: exits.add((edge,after))
            return exits
        if op=="ret":
            self.closed(state)
            if args[0]==("-", "1"): return {("error",state)}
            if args[0]=="0": return {("success",state)}
            require(args[0]==("?","got_disposition","0",("-","1")),"unsupported metadata status")
            return {("success",state),("error",state)}
        if op=="break": return {("break",state)}
        # The complete range rule checked these local operations, including
        # exact targets and operands of every helper nested in their expressions.
        require(op in ("var","=","++","--","-="),"unclassified inventory effect "+op)
        return {("next",state)}


def verify(tx, source, audit):
    raw=(HERE/"metadata12.rules").read_text()
    inventory=json.loads((HERE/"multipart.json").read_bytes())
    selected=[*FUNCTIONS, inventory["destructor"],*inventory["clear_helpers"],inventory["release"],"kl_malloc","kl_ascii_strncasecmp"]
    ast,deps=tx.parse(source,audit,selected)
    contract=Contract(ast,inventory)
    require(all(contract.slots.get(s)==(s+"_len",1) for s in SLOTS) and
            inventory["clear_helpers"]==["mp_free_str"] and inventory["allocator_field"]=="alloc",
            "different string destruction inventory")
    free=verify_destructor(ast,inventory)
    clear,=contract.helpers.values()
    for slot in SLOTS:
        for present in (False,True):
            case=Destruction(contract,[s for s in contract.slots if s!=slot or present])
            other={k:v for k,v in case.live.items() if k!=slot}
            args=(DOMAIN,("address",slot),("address",slot+"_len"))
            case.stmt(body(clear),dict(zip([p["id"] for p in parameters(clear)],args)),False)
            require(case.parent and case.live==other and case.f[slot]==NULL and
                    case.f[slot+"_len"]==EMPTY_LENGTH and case.released==([slot] if present else []),
                    "metadata helper did not release and clear the exact input place")
    bits=tx.size_width()
    diff,_,bound=signed_difference(tx)
    require(bound < ((1<<bits)-1),"missing room above native ptrdiff bound")
    expected_names = {"mp_strdup":["alloc","s","len"], "kl_ascii_strncasecmp":["a","b","n"],
                      "mp_memmem":["hay","hlen","needle","nlen"],"mp_quote_close":["p","n"],
                      "mp_find_param":["val","vlen","needle","nlen"],"mp_has_ctl":["s","len"],
                      "mp_parse_headers":["mr"],"mp_parse_disposition":["mr","val","vlen"]}
    forms={}
    for name in FUNCTIONS:
        fn,=[d for d in kids(ast) if d.get("name")==name and body(d)]
        require([p.get("name") for p in parameters(fn)]==expected_names[name],"metadata parameter roles")
        forms[name]=Lower(ast,contract,fn,bits,diff).term(body(fn))
    actual="\n\n".join("("+name+" "+render(term)+")" for name,term in forms.items())+"\n"
    require(actual==raw,"metadata operation, operand or control path outside reviewed span rules")
    edges=range_edges((1<<bits)-1,bound)
    interpreter=Inventory(forms)
    cases={}
    for fn in ("mp_parse_headers","mp_parse_disposition"):
        outputs=set()
        for state in product((EMPTY,OWNED),repeat=3):
            paths=interpreter.execute(forms[fn],state)
            require(paths and all(edge in ("success","error") for edge,_ in paths),"metadata fallthrough")
            for edge,out in paths:
                interpreter.closed(out)
                outputs.add((edge,out))
        cases[fn]={"entry_masks":8,"closed_output_masks_by_status":{
            label:sorted("".join("1" if p==OWNED else "0" for p in st)
                         for status,st in outputs if status==label) for label in ("success","error")}}
    return {"status":"verified_with_trust","scope":"metadata mutation on initialized bounded header spans",
            "functions":list(FUNCTIONS),"destructor_masks":len(free["cases"]),
            "ownership_slot_order":SLOTS,"exits":cases,"arithmetic_edges":edges,"ptrdiff_max":bound,
            "empty_string_lengths_zero":True,"range_contracts":{
                "mp_quote_close":"On a nonnull result an index j satisfies 0 <= j < n and result == p+j. No caller storage changes.",
                "mp_find_param":"On a nonnull result an index i satisfies i+nlen <= vlen and result == val+i+nlen. The one-past result is admissible. No caller storage changes.",
                "mp_memmem":"For a nonempty needle, a nonnull result is hay+i for i+nlen <= hlen. Zero needle returns hay. No caller storage changes.",
                "kl_ascii_strncasecmp":"Reads at most n bytes from each span, retaining neither. Every return is a scalar with no ownership effect.",
                "mp_strdup":"MAX length or allocation failure returns null. Otherwise the result is a fresh allocation of length+1 in the supplied domain, initialized with the length source bytes and a final zero."
            },
            "size_max":(1<<bits)-1,"requires":[
                "For metadata publication, each absent string starts with an initialized zero length. Clear always restores this stronger predicate.",
                "Closed exclusive destructor package with a stable live allocator; no outstanding metadata loans.",
                "The header has a stable initialized span of hdr_len bytes fitting PTRDIFF_MAX in one allocation. The disposition value is such a subspan, disjoint from all individually released strings.",
                "Standalone span helpers receive readable initialized spans with the declared bounds; quote/parameter search length <= PTRDIFF_MAX."],
            "ensures":["All normal exits retain a destructible inventory. Successful allocations create fresh unique bases of matching length + 1. Failed replacement may discard the old value and retain a newly installed name.",
                       "An absent string retains initialized length zero under the publication precondition; each present string has initialized recorded length.",
                       "The header loop preserves its suffix bound and string inventory on each back edge; input and header ownership and capacities are framed."],
            "trusted":["Selected Clang C11 ABI and source/IR correspondence; range-rule recognition and Python fixed-point implementation.",
                       "The linked kl_malloc and kl_free obey nullable fresh allocation and compatible sized release in this reader domain, with no callbacks or retained arguments.",
                       "memcmp and memchr operate synchronously on the specified initialized bytes; nonnull memchr results are within the searched range. Fortified memcpy obeys the checked disjoint copy contract on normal return."],
            "dependencies":deps,"configuration":tx.profile,"audit":tx.audit_events,
            "validated_ast_operands":tx.operand_coverage}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("source","clang","audit"):
        parser.add_argument("--"+key,required=True,type=Path)
    parser.add_argument("-I",action="append",default=[])
    for key in ("headers","system"):
        parser.add_argument("--"+key,action="append",default=[])
    args=parser.parse_args()
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        report=verify(tx,args.source,args.audit)
    except (ValueError,TypeError,KeyError,IndexError,OSError,subprocess.SubprocessError) as err:
        print(json.dumps({"status":"unsupported","reason":str(err)}))
        return 1
    finally:
        tx.close()
    print(json.dumps(report,indent=2,sort_keys=True))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
