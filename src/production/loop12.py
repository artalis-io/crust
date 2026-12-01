"""Check the structured C control edges used by the multipart induction rules.

loop12.ir is the readable premise of the source rule. Every instruction in the
selected blocks is matched, including both operands of every checked operation.
A changed premise requires a new induction argument.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

from construction10 import verify as check_construction
from compose_input import verify as check_input, spec
from error_frame import check_failures
from event_results import check_results
from method import Linear, possible
from search_prefix import signed_difference, verify as check_search
from translation import Translation, sha
from verify import body, kids, one, parameters, require, typ, walk

HERE = Path(__file__).resolve().parent
PULL = "kl_http_multipart_next"
FACTORY = "kl_http_body_reader_multipart"
METHODS = [PULL, "mp_hdr_reserve", "mp_on_complete", "mp_on_error",
           "mp_fail", "mp_fail_or_keep", "mp_need_or_eof", FACTORY]


class Structure:
    """Assign stable keys to resolved declarations before emitting a structured premise."""
    def __init__(self, ast):
        self.top = kids(ast)
        self.globals = {}
        self.member = {}
        self.definitions = {}
        self.used_functions = set()
        self.symbols = {}
        enums = {}
        records = {}
        for node in self.top:
            if node["kind"] == "TypedefDecl" and len(kids(node)) == 1:
                child = one(node)
                name = node["name"]
                if child["kind"] == "EnumType" and name in {
                        "KlHttpMultipartEvent","KlHttpMultipartParserState","KlHttpMultipartErrorCode"}:
                    enums[child["decl"]["id"]] = name
                if child["kind"] == "RecordType" and name in {
                    "KlHttpMultipartReader","KlHttpMultipartConfig","KlHttpMultipartPartMeta","KlHttpBodyReader"}:
                    records[child["decl"]["id"]] = name
        for node in self.top:
            if node.get("previousDecl") in records:
                records[node["id"]] = records[node["previousDecl"]]
            if node["kind"] == "EnumDecl" and node["id"] in enums:
                value = -1
                for item in kids(node):
                    require(item["kind"] == "EnumConstantDecl", "unsupported enumerator")
                    if kids(item):
                        init = one(item)
                        require(init["kind"]=="ConstantExpr" and typ(init)=="int", "unsupported enum value")
                        value = int(init["value"])
                    else:
                        value += 1
                    self.globals[item["id"]] = item["name"]
                    self.symbols[item["id"]] = f'{enums[node["id"]]}.{item["name"]}={value}'
            if node["kind"] == "RecordDecl" and node["id"] in records and node.get("completeDefinition"):
                require(node["tagUsed"]=="struct", "overlapping loop storage")
                for f in kids(node):
                    require(f["kind"] == "FieldDecl" and not kids(f) and not f.get("isBitfield"),
                            "unsupported aggregate layout")
                    self.member[f["id"]] = f["name"]
                    self.symbols[f["id"]] = f'{records[node["id"]]}.{f["name"]}: {typ(f)}'
            if node["kind"] == "FunctionDecl":
                self.globals[node["id"]] = node["name"]
                self.symbols[node["id"]] = f'{node["name"]}: {typ(node)}'
                self.definitions.setdefault(node["name"], []).append(node)

    def visit(self, n):
        if not n:
            return "_"
        k = n["kind"]
        ch = kids(n)
        if k == "DeclRefExpr":
            d = n["referencedDecl"]
            if d["id"] in self.locals:
                return self.locals[d["id"]]
            require(d["id"] in self.globals, "foreign loop operand " + d.get("name",""))
            self.used.add(d["id"])
            if d["kind"] == "FunctionDecl":
                self.used_functions.add(d["id"])
            return self.globals[d["id"]]
        if k == "MemberExpr":
            ident = n["referencedMemberDecl"]
            require(ident in self.member, "foreign field")
            self.used.add(ident)
            return self.visit(one(n)) + ("->" if n["isArrow"] else ".") + self.member[ident]
        if k in {"IntegerLiteral","CharacterLiteral"}:
            require(not ch and re.fullmatch(r"[0-9]+", str(n["value"])), "unsupported literal")
            return str(n["value"]) if typ(n) == "int" else typ(n)+"("+str(n["value"])+")"
        if k == "ParenExpr":
            return self.visit(one(n))
        if k in {"ImplicitCastExpr","CStyleCastExpr"}:
            src = one(n)
            value = self.visit(src)
            op = n["castKind"]
            if k=="ImplicitCastExpr" and op=="LValueToRValue" and typ(n)==typ(src):
                return value
            if k=="ImplicitCastExpr" and op in {"FunctionToPointerDecay","BuiltinFnToFnPtr"}:
                require(src["kind"]=="DeclRefExpr" and src["referencedDecl"]["kind"]=="FunctionDecl",
                        "unresolved function reference")
                return value
            return f'{op}[{typ(n)}]({value})'
        if k == "ConstantExpr":
            return "const("+self.visit(one(n))+")"
        if k in {"BinaryOperator","CompoundAssignOperator"}:
            a,b = ch
            return f'({self.visit(a)} {n["opcode"]} {self.visit(b)})'
        if k == "UnaryOperator":
            op, value = n["opcode"], self.visit(one(n))
            return f'({value}{op})' if n.get("isPostfix") else f'({op}{value})'
        if k == "ConditionalOperator":
            e,a,b = map(self.visit,ch)
            return f"({e} ? {a} : {b})"
        if k == "ArraySubscriptExpr":
            a,i = map(self.visit,ch)
            return f"{a}[{i}]"
        if k == "CallExpr":
            target,*args = map(self.visit,ch)
            return target+"("+", ".join(args)+")"
        if k in {"DeclStmt","InitListExpr"}:
            return ("declare " if k=="DeclStmt" else "array ") + ", ".join(map(self.visit,ch))
        if k == "VarDecl":
            require(n.get("storageClass","auto") in {"auto","static"} and not n.get("tls"), "unsupported local")
            self.bind(n)
            return n.get("storageClass","auto")+" "+typ(n)+" "+self.locals[n["id"]]+" = "+self.visit(one(n))
        if k == "UnaryExprOrTypeTraitExpr":
            require(n["name"]=="sizeof" and len(ch)==1, "unknown type operand")
            return "sizeof("+self.visit(one(n))+")"
        if k == "ReturnStmt": return "return "+self.visit(one(n))
        if k == "ContinueStmt":
            require(not ch, "continue operand")
            return "continue"
        if k == "CompoundStmt":
            return self.block("begin", ch)
        if k == "IfStmt":
            cond, yes, *no = ch
            require(len(no)<=1, "unsupported conditional")
            out = self.block("if "+self.visit(cond), [yes])
            return out + ("\n"+self.block("else",no) if no else "")
        if k in {"SwitchStmt","CaseStmt","DefaultStmt","ForStmt"}:
            return self.block(k+" "+"; ".join(self.visit(c) for c in ch[:-1]), ch[-1:])
        raise ValueError("unmodeled parser operation "+k)

    def block(self, title, statements):
        children = [self.visit(s) for s in statements]
        return title.rstrip() + "\n" + "\n".join("  "+line for child in children for line in child.splitlines())

    def bind(self, n):
        name = n["name"]
        index = self.names.get(name,0) + 1
        self.names[name] = index
        self.locals[n["id"]] = name if index==1 else f"{name}#{index}"

    def lower(self):
        sections = []
        self.used = set()
        for name in METHODS:
            fn, = [f for f in self.definitions[name] if body(f)]
            require(all(n["kind"] in {"ParmVarDecl","CompoundStmt"} for n in kids(fn)) and
                    all(not kids(p) for p in parameters(fn)), "unsupported method declaration")
            self.locals,self.names = {},{}
            for p in parameters(fn): self.bind(p)
            ops = kids(body(fn))
            if name == FACTORY:
                # The M10 constructor rule checks allocation and zeroing. Derive
                # all additional parser facts from the exact subsequent writes.
                cut, = [i for i,n in enumerate(ops) if n["kind"]=="CallExpr" and
                        any(v.get("referencedDecl",{}).get("name")=="__builtin___memset_chk" for v in walk(n))]
                for st in ops[:cut]:
                    if st["kind"]=="DeclStmt":
                        for var in kids(st): self.bind(var)
                ops = ops[cut:]
            params=", ".join(typ(p)+" "+self.locals[p["id"]] for p in parameters(fn))
            sections.append(self.block(name+"("+params+") "+typ(fn),ops))
        # Function uses must resolve to the very definition checked by the
        # corresponding local rule, or one of the checked compiler primitives.
        for ident in self.used_functions:
            name = self.globals[ident]
            definitions = [f for f in self.definitions[name] if body(f)]
            if definitions:
                fn, = definitions
                chain = {fn["id"]}
                lookup = {f["id"]:f for f in self.definitions[name]}
                while fn.get("previousDecl") in lookup:
                    fn = lookup[fn["previousDecl"]]
                    chain.add(fn["id"])
                require(ident in chain, "callee belongs to a different definition")
            else:
                require(name in {"memcmp","__builtin___memcpy_chk","__builtin___memset_chk","__builtin_object_size"},
                        "unsummarized external parser effect: "+name)
        sections.append("bindings\n"+"\n".join(sorted("  "+self.symbols[i] for i in self.used)))
        return "\n\n".join(sections)+"\n"


def signed_int_max(tx):
    macros = subprocess.check_output([*tx.compile_args(), "-dM", "-E", "-"], input="", text=True,
                                     cwd=tx.work, env=tx.env, timeout=10)
    m = re.search(r"^#define __INT_MAX__ ([0-9]+)$", macros, re.M)
    w = re.search(r"^#define __INT_WIDTH__ ([0-9]+)$", macros, re.M)
    require(m and w and int(w[1]) in (16,32,64) and int(m[1]) == (1 << (int(w[1])-1))-1,
            "unsupported native signed int range")
    return int(m[1])


def admit_limits(values, maximum, ptrmax, intmax):
    """Check a concrete option substitution for a universally conditional judgment."""
    require(isinstance(values,dict) and set(values)=={
        "max_headers_size","max_parts","max_total_size","max_input_buffer","max_part_size"
    } and all(type(n) is int for n in values.values()), "invalid configuration substitution")
    require(-intmax-1<=values["max_parts"]<=intmax and all(
        0<=n<=maximum for k,n in values.items() if k!="max_parts"), "configuration outside native ranges")
    head = values["max_headers_size"] or 8192
    total = values["max_total_size"]
    window = values["max_input_buffer"]
    require(0<total<=ptrmax or (0<window<=ptrmax and head<=ptrmax),
            "missing PTRDIFF_MAX bound on the input or header window")
    require(values["max_parts"]>0 or 0<total<=intmax,
            "unbounded signed parts_begun increment")
    return {**values,"effective_max_headers_size":head}


def prove_loop_edges(maximum, ptrmax, intmax, boundary_limit=70, delimiter_capacity=76):
    # Constraints and negated proof goals use an integer relaxation in the fixed
    # native ranges. Each split also requires a feasible entry.
    terms = ["parts","part_bytes","header_bytes","live","deferred","total","count","limit","offset"]
    def lit(number):
        return Linear((0,)*len(terms)+(number,))
    b,p,h,l,d,t,n,c,i = [Linear(tuple(int(k==j) for k in range(len(terms)))+(0,))
                          for j in range(len(terms))]
    z,one,top,pm,im = map(lit,(0,1,maximum,ptrmax,intmax))
    checked = []

    def edge(name, facts, goals):
        require(possible(facts),"infeasible loop subcase: "+name)
        for goal in goals:
            require(not possible([*facts,z-goal-one]), "unsatisfied loop obligation: "+name)
        checked.append(name)

    def valid(B,P,H,L,D,T):
        return [B,P,H,L,D,L-D,T,T-L,T-(B+P+H+L-D),top-T]
    facts = valid(b,p,h,l,d,t)
    head = valid(b,p,h,l,z,t)
    edge("zero-initialized published parent",[],valid(z,z,z,z,z,z))
    edge("append input, with pending publication",[*facts,n,top-t-n],
         valid(b,p,h,l+n,d,t+n))
    edge("configured total survives successful append",[t,n,c-one,c-t-n],[c-(t+n)])
    edge("configured input limit survives successful append",[l,n,c-one,c-l-n],[c-(l+n)])
    edge("failed reserve, terminal or empty append",facts,valid(b,p,h,l,d,t))
    edge("apply pending prefix at pull entry",facts,valid(b,p,h,l-d,z,t))
    edge("immediate prefix consumption",[*head,n,l-n],valid(b,p,h,l-n,z,t))
    edge("after-boundary opens HEADERS",[*head,l-lit(2)],valid(b,z,z,l-lit(2),z,t))
    # A configured positive part count gates HEADERS and the gate is preserved
    # across NEED_DATA/append/parse retries. Negative or zero uses the total cap.
    edge("positive signed part limit gates entry",[b,c-one,im-c,c-b-one],[im-b-one])
    edge("signed part gate survives increment",[b,c-b-one,c-one,im-c],[c-b-one,im-b-one])
    edge("one completed nonempty header earns one part",[*head,h-one],valid(b+one,p,z,l,z,t))
    edge("bounded total pays signed increment even with unlimited parts",[*head,h-one,im-t],[im-b-one])
    edge("bounded input by total",[*facts,pm-t],[pm-l])
    edge("bounded header by total",[*facts,pm-t],[pm-h])
    edge("bounded input by positive cap",[c-one,pm-c,l,c-l],[pm-l])
    edge("bounded header by effective cap",[c-one,pm-c,h,c-h],[pm-h])
    # Input append does not change existing free room in the header. Scanning
    # takes a positive subrange of min(l, configuredLimit-h).
    edge("available room after nonzero test",[c,h,top-c,c-h-one],[c-h-one,top-(c-h)])
    for branch,facts_minimum,w in [("live",[c-h-l],l),("available",[l-(c-h)],c-h)]:
        edge("minimum "+branch,[c-h-one,l-one,h,*facts_minimum],[w-one,l-w,c-h-w])
    for k in range(1,4):
        kterm=lit(k)
        rest=lit(4-k)
        edge(f"split scan k={k}: both comparison spans and decrement",
             [h-kterm,n-rest], [h-kterm,n-rest,lit(4)-kterm-rest,kterm-one,rest-one])
    edge("found CRLFCRLF occurrence in searched window",[i,n-i-lit(4),l-n,c-h-n],
         [i+lit(4)-one,n-i-lit(4),l-i-lit(4),c-h-i-lit(4)])
    edge("header copy and simultaneous uncharged consumption",[*head,n-one,l-n,c-h-n,top-c],
         [c-h-n,top-h-n,*valid(b,p,h+n,l-n,z,t)])
    # In PREAMBLE nlen=delimiter_len-2 with boundary_len in [1,70].
    edge("preamble needle and keep",[n-one,lit(boundary_limit)-n],
         [n+lit(4)-lit(2)-one,lit(delimiter_capacity)-(n+lit(4))])
    edge("found preamble skip",[i,n-one,l-i-n,top-l],[l-i-n,top-i-n])
    edge("preamble keep suffix",[n-one,l-(n-one)-one],[l-(n-one),n-one])
    edge("matched BODY publication",[*head,n-one,l-n,pm-l],
         [pm-n,top-p-n,*valid(b,p+n,h,l,n,t)])
    edge("unmatched BODY publication",[*head,c-one,l-(c-one)-one],
         [l-(c-one)-one,top-p-(l-(c-one)),*valid(b,p+(l-(c-one)),h,l,l-(c-one),t)])
    edge("consume delimiter at match offset zero",[*head,n-one,l-n],valid(b,p,h,l-n,z,t))
    return checked


def verify(tx, source, audit, limits=None):
    """Run every import on the same immutable translation snapshot."""
    from metadata12 import verify as check_metadata
    source = Path(source).resolve()
    selected=[*METHODS,"mp_grow_buf","mp_on_data","mp_apply_consume","mp_parse_headers",
              "mp_find", "mp_destroy", "kl_free","mp_free_str"]
    ast, deps = tx.parse(source,audit,selected,literal_array_bounds=True)
    audited_operands = tx.operand_coverage[str(source)]
    ops = Structure(ast).lower()
    expected = (HERE/"loop12.ir").read_text()
    if ops!=expected:
        left,right=ops.splitlines(),expected.splitlines()
        index=next((i for i,(l,r) in enumerate(zip(left,right)) if l!=r), min(len(left),len(right)))
        raise ValueError(f"uncovered parser operation or binding at structured instruction {index+1}: "
                         +(left[index] if index<len(left) else "<missing>"))
    # These imports establish helper postconditions. A receipt supplied by a
    # caller is never a substitute for rechecking the imported definition.
    input_proof=check_input(tx,source,audit)
    search_proof=check_search(tx,source,audit)
    metadata=check_metadata(tx,source,audit)
    count=check_results(ast,spec("keel-slice-export.json"),spec("keel-errors.json")["functions"])
    errors=check_failures(ast,spec("multipart.json"),spec("keel-errors.json"))
    require(all(r["status"]=="verified_with_trust" for r in (metadata,input_proof,search_proof,errors))
            and metadata["destructor_masks"]==32 and metadata["empty_string_lengths_zero"] is True
            and errors["preserved_presence_masks"]==32
            and input_proof["local_replays"]["destructor_masks"]==32 and count["data_handoffs"]==2,
            "incomplete parser dependency")
    require(search_proof["inline_delimiter_capacity"]==76,"unexpected initialized delimiter extent")
    width=tx.size_width()
    index_type,difference_width,ptrmax=signed_difference(tx)
    intmax=signed_int_max(tx)
    maximum=(1<<width)-1
    construction=check_construction(ast,spec("multipart.json"),spec("construction10.json"),width,
                                    spec("keel-window.json"))
    boundary_limit = construction["guarded_boundary_bytes"]
    edges=prove_loop_edges(maximum,ptrmax,intmax,boundary_limit,search_proof["inline_delimiter_capacity"])
    substitution=admit_limits(limits,maximum,ptrmax,intmax) if limits is not None else None
    return {
        "status":"verified_with_trust",
        "scope":"conditional whole multipart_next, header reserve, completion and error callbacks from the checked factory publication cut",
        "function":PULL,"functions":[PULL,"mp_hdr_reserve","mp_on_complete","mp_on_error"],
        "parser_states":["PREAMBLE","AFTER_BOUNDARY","HEADERS","BODY","DONE","ERROR"],
        "credit_effects":["initial","append","apply","consume","reset","publish_matched","publish_tail","frame"],
        "structured_ir_sha256":sha(ops.encode()),"widths":{"size_t":width,"ptrdiff_t":difference_width,
            "PTRDIFF_MAX":ptrmax,"INT_MAX":intmax,"SIZE_MAX":maximum,"difference_type":index_type},
        "configuration_obligations":[
            "Positive max_total_size <= PTRDIFF_MAX, or positive max_input_buffer <= PTRDIFF_MAX and effective max_headers_size <= PTRDIFF_MAX.",
            "Positive max_parts, or positive max_total_size <= INT_MAX. max_part_size may be zero.",
            "An absent or zero max_headers_size selects the factory's checked 8192-byte default."],
        "checked_configuration_substitution":substitution,
        "invariant":["exclusive live first-member package and unique allocator-bound owners of every present child",
            "current input and header byte windows initialized, disjoint, bounded by their live base extents; immutable initialized delimiter prefix",
            "at operation boundaries B + P + H + (L - D) <= T <= SIZE_MAX, 0 <= D <= L <= T",
            "HEADERS reached from a fresh-part guard, with B < max_parts whenever max_parts is positive",
            "closed metadata string owners valid for initialized stored length + 1; each absent string length is initialized zero; absorbing DONE and ERROR for successful data delivery",
            "no active consumer byte or metadata loan on a mutating call; discharging permits a fresh epoch"],
        "arithmetic_edges":edges,
        "source_dependencies":{"input_and_factory_cut":input_proof["scope"],"growth":input_proof["local_replays"]["growth_exits"],
            "search":search_proof["scope"],"metadata":metadata["scope"],"empty_string_lengths_zero":metadata["empty_string_lengths_zero"],
            "destructor_masks":32,"guarded_boundary_bytes":boundary_limit,
            "publication_sites":count["data_handoffs"]},
        "requires":["Published original matching parser or null receiver; external callers never forge or reuse an expired interface.",
            "Factory-cut and allocator assumptions of imported proofs; configuration remains stable during the resource lifetime.",
            "Every supplied output slot is live, writable and disjoint from all others, the package and reachable private storage.",
            "Input and metadata views are discharged before further advance, mutation, cancellation or destruction."],
        "ensures":["All normal loop edges preserve the resource invariant; header growth failure keeps the old owned slot.",
            "Data results borrow an initialized current prefix with representable native offset and count, also for zero max_part_size.",
            "PART_BEGIN can publish borrowed metadata pointers into their respective current string allocations. Neither the slots nor the strings transfer ownership.",
            "Other normal returns establish no data loan. Destruction requires previously published data and metadata loans to have ended."],
        "trusted":{"growth":input_proof["trusted"],"factory":input_proof["factory_cut_assumptions"],
                   "search":search_proof["trusted"],"metadata":metadata["trusted"],
                   "implementation":"Structured C admission, checked rule interpretation, Clang and native ABI; no external alias/signal mutation or unexpected nonlocal exit."},
        "unverified":["Unrestricted signed part-count increment and ptrdiff_t obligations for larger configured limits.",
            "Whole coroutine/request retirement, semantic MIME correctness, and full frontend refinement."],
        "dependencies":deps,"configuration":tx.profile,"validated_ast_operands":audited_operands}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("source","clang","audit"): parser.add_argument("--"+key,required=True,type=Path)
    parser.add_argument("-I",action="append",default=[])
    for key in ("headers","system"): parser.add_argument("--"+key,action="append",default=[])
    parser.add_argument("--limits",type=json.loads,help="substitute numeric config fields into the conditional contract")
    args=parser.parse_args()
    tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
    try:
        report=verify(tx,args.source,args.audit,args.limits)
    except (ValueError,TypeError,KeyError,IndexError,OSError,subprocess.SubprocessError) as err:
        print(json.dumps({"status":"unsupported","reason":str(err)}))
        return 1
    finally:
        tx.close()
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
