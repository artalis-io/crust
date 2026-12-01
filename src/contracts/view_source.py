"""Call-site verification for an acquired heap record with counted byte owners.

All control-flow and ownership effects go to the common CFG. Direct helper
definitions are expanded with actual argument bindings. Only exact scalar
inputs and the covered nonempty initialized prefix are admitted here.
"""
from pathlib import Path
import subprocess
from types import SimpleNamespace

from abi import ABI, check_function_declaration, body, kids, only, params, tree, typ
from lower import Lower, PathState, Value, binding, wrapper
from schema import ident, items, keys, need, obligation, Violation
from translation import Translation, sha
from witness import replay
from correspondence import check as check_calls, check_pruned_edges


class ByteABI(ABI):
    def __init__(self, ast, overlay, widths, selected):
        keys(overlay, "version profile record entry family fields views primitives")
        need(overlay["version"] == 3 and overlay["profile"] == "acquired_byte_views",
             "unsupported byte-view profile")
        spec = self.spec = SimpleNamespace(version=3, return_rooms=(), record=ident(overlay["record"]), family=ident(overlay["family"]),
            roles={"consume": ident(overlay["entry"])}, fields=dict(items(overlay["fields"])),
            primitives=dict(items(overlay["primitives"])), interface=None)
        self.views = dict(items(overlay["views"]))
        self.size = widths["size_type"]
        self.parent_type = "struct " + spec.record + " *"
        self.types = {d["name"]:d for d in kids(ast) if d["kind"] == "TypedefDecl"}
        self.by_id = {d["id"]:d for d in kids(ast) if d["kind"] == "FunctionDecl"}
        self.by_name = {}
        for d in self.by_id.values():
            self.by_name.setdefault(d["name"], []).append(d)
        records = [d for d in kids(ast) if d["kind"] == "RecordDecl" and d.get("completeDefinition")
                   and d.get("name") == spec.record and d.get("tagUsed") == "struct"]
        need(len(records) == 1, "expected one complete resource struct definition")
        self.record_id = records[0]["id"]
        fields = kids(records[0])
        need(all(c["kind"] == "FieldDecl" and not c.get("isBitfield") and not kids(c) for c in fields),
             "unsupported aggregate storage")
        self.fields = {c["id"]:c for c in fields}
        self.field_types = {c["name"]:self.canon(typ(c)) for c in fields}
        need(spec.fields.keys() == self.field_types.keys(), "incomplete resource field inventory")
        maximum = widths[self.size][1]
        for name, f in spec.fields.items():
            owned = f.get("kind") == "owned_bytes"
            keys(f, "kind count initialized_prefix" if owned else "kind entry")
            if owned:
                count = spec.fields.get(f["count"], {})
                need(count.get("kind") == "size" and type(count.get("entry")) is int and
                     type(f["initialized_prefix"]) is int and 0 <= f["initialized_prefix"] <= count["entry"],
                     "invalid initialized prefix or capacity relation")
            else:
                need(f["kind"] in ("size","scalar") and type(f["entry"]) is int and
                     0 <= f["entry"] <= maximum, "unsupported entry scalar")
            need(self.field_types[name] == ("char *" if owned else self.size), "field ABI mismatch")
        owners = [f for f in spec.fields.values() if f["kind"] == "owned_bytes"]
        need(owners and len({f["count"] for f in owners}) == len(owners), "non-distinct byte-count relation")
        need(not (spec.primitives.keys() & selected) and not (self.views.keys() & {spec.roles["consume"]}),
             "overlapping call classifications")
        for name, f in self.views.items():
            keys(f, "backing offset length permission")
            need(spec.fields.get(f["backing"],{}).get("kind") == "owned_bytes" and
                 type(f["offset"]) is int and f["offset"] == 0 and type(f["length"]) is int and
                 0 < f["length"] <= maximum and f["permission"] in ("shared","exclusive"), "invalid byte-view contract")
        self.signatures = {}
        for name in selected | spec.primitives.keys():
            declarations = self.by_name.get(name, [])
            need(declarations, "unknown callee "+name)
            sigs = set()
            chain = set()
            for decl in declarations:
                primitive = name in spec.primitives
                check_function_declaration(decl, name, primitive=primitive,
                                           internal=not primitive and name!=spec.roles["consume"])
                need(not chain or decl.get("previousDecl") in chain, "ambiguous declaration chain")
                chain.add(decl["id"])
                sigs.add((self.canon(typ(decl).split("(",1)[0].strip()),
                          tuple(self.canon(x["type"].get("desugaredQualType",typ(x))) for x in params(decl))))
            need(len(sigs) == 1, f"inconsistent signatures for {name}: {sigs}")
            sig = self.signatures[name] = next(iter(sigs))
            if name in spec.primitives:
                f = spec.primitives[name]
                keys(f, "effect family")
                need(f["family"] == spec.family and not any(body(d) for d in declarations), "unestablished allocator family")
                expected = {"replace_positive":("void *",("void *",self.size)), "release":("void",("void *",))}
                need(expected.get(f["effect"]) == sig, "primitive ABI mismatch")
            elif name == spec.roles["consume"]:
                need(sig == ("void",(self.parent_type,)), "expected one acquired owning parameter")
            else:
                need(self.definition(name).get("storageClass") == "static", "only visible internal helper definitions supported")
                if name in self.views:
                    need(sig == ("char *",(self.parent_type,)), "getter ABI mismatch")
                else:
                    need(sig[0] in ("int","void") and sig[1][0:1] == (self.parent_type,) and
                         all(t in (self.size,"int") for t in sig[1][1:]), "helper ABI unsupported")
        self.entry = self.definition(spec.roles["consume"])


class ByteLower(Lower):
    def __init__(self, abi, widths):
        super().__init__(abi, True, widths, "consume")
        self.children = {k:self.slot("owner") for k,v in self.s.fields.items() if v["kind"] == "owned_bytes"}
        self.metadata = {self.s.fields[k]["count"]:self.slot("extent") for k in self.children}
        self.descriptors = {}
        self.returns = []

    def expr(self,p,n):
        n = wrapper(n)
        op = n.get("opcode")
        if n["kind"] == "ConditionalOperator":
            cond, yes, no = kids(n)
            predicate = self.literal(p,cond)
            return self.expr(p,yes if predicate else no)
        if n["kind"] == "BinaryOperator" and op in (">>",">","<","==","!="):
            left,right = kids(n)
            a,b = self.arithmetic_operands(p,op,left,right)
            result = self.scalars.binary(p,op,a,b,self.abi.canon(typ(n)))
            return self.record_scalar(p,n,result)
        if n["kind"] == "UnaryOperator" and op == "*":
            value = self.expr(p,only(n))
            need(value.term[0] == "view" and self.abi.canon(typ(n)) == "char",
                 "dereference requires a bounded byte view")
            slot = value.term[1]
            self.emit(p,f"view_resume {slot} @{{loc}}",n)
            self.emit(p,f"read {slot} @{{loc}}",n)
            self.emit(p,f"view_park {slot} @{{loc}}",n)
            return Value(("byte",n["id"]), "char")
        if n["kind"] in ("ImplicitCastExpr","CStyleCastExpr") and n.get("castKind") == "LValueToRValue":
            operand = wrapper(only(n))
            if operand["kind"] == "DeclRefExpr":
                value = p.values.get(binding(operand))
                if value and value.term[0] == "view":
                    # Evaluating a stale C pointer value is already invalid.
                    slot = value.term[1]
                    self.emit(p,f"view_resume {slot} @{{loc}}",n)
                    self.emit(p,f"view_park {slot} @{{loc}}",n)
                    return value
        return super().expr(p,n)

    def literal(self,p,n):
        value = self.scalar(self.expr(p,n))
        need(value.term[0] == "constant","expression requires a proved call-site integer")
        return value.term[1]

    def assign(self,p,dst,src):
        self.check_assignment_binding(dst)
        if dst["kind"]=="UnaryOperator" and dst.get("opcode")=="*":
            view=self.expr(p,only(dst))
            need(view.term[0]=="view" and self.abi.canon(typ(dst))=="char","byte store outside a borrowed view")
            converted=wrapper(src)
            if converted["kind"]=="ImplicitCastExpr" and converted.get("castKind")=="IntegralCast" and typ(converted)=="char":
                value=self.expr(p,converted)
                need(value.term[0]=="constant" and 0<=value.term[1]<=127, "unproved plain-char conversion")
            else:
                value=self.expr(p,src)
                need(value.type=="char" and value.term[0]=="byte","unknown byte-store value")
            slot=view.term[1]
            self.emit(p,f"view_resume {slot} @{{loc}}",dst)
            self.emit(p,f"write {slot} @{{loc}}",dst)
            self.emit(p,f"view_park {slot} @{{loc}}",dst)
            return value
        key = dst["id"] if dst["kind"] == "VarDecl" else binding(dst) if dst["kind"] == "DeclRefExpr" else None
        call = self.alloc_call(src)
        if call is not None:
            callee,*args = kids(call)
            name = self.target(callee)
            primitive = self.s.primitives.get(name,{})
            need(primitive.get("effect") == "replace_positive" and key and key not in p.values and
                 self.abi.canon(typ(dst)) in ("void *","char *") and
                 self.abi.canon(typ(dst)) == self.abi.canon(typ(src)) and len(args)==2,
                 "invalid replacement result")
            old = self.place(p,self.expr(p,args[0]))
            value = self.expr(p,args[1])
            need(old in self.children.values() and value.type == self.abi.size and value.term[0]=="constant" and
                 0 < value.term[1] <= self.widths[value.type][1], "unproved positive byte extent")
            tmp = self.slot("owner")
            follow = self.block()
            self.emit(p,f"try_replace {old} {tmp} {self.families[primitive['family']]} {self.symbol(value)} @{{loc}} {follow} {follow}",call)
            p.block = follow
            p.results[tmp] = old
            p.outstanding_results.add(tmp)
            p.extents[tmp] = value
            p.prefix[tmp] = min(p.prefix[old],value.term[1])
            self.calls.add(name)
            p.values[key] = Value(("place",tmp),self.abi.canon(typ(dst)))
            return p.values[key]
        if dst["kind"] == "MemberExpr" and self.abi.canon(typ(dst)) == "char *":
            old = self.children[self.field(p,dst)]
            srcval = self.expr(p,src)
            if srcval.term == ("null",):
                # The matching checked release has made this field vacant.
                # Leaving the IR place uninitialized safely refuses subsequent
                # C reads even though this store establishes a null C value.
                obligation(old in p.disposed,"clearing field would lose its live allocation")
                self.record(p,dst,"null_store_after_release",owner=old)
                return srcval
            tmp = self.place(p,srcval)
            ref = wrapper(src)
            while ref["kind"] == "ImplicitCastExpr" and ref.get("castKind") == "LValueToRValue":
                ref = wrapper(only(ref))
            need(ref["kind"] == "DeclRefExpr" and srcval.type == "char *" and
                 p.results.get(tmp) == old and tmp not in p.outstanding_results,
                 "cannot establish field replacement transfer")
            self.emit(p,f"move {tmp} {old} @{{loc}}",dst)
            del p.values[binding(ref)]
            p.disposed.discard(old)
            p.extents[old],p.prefix[old] = p.extents[tmp],p.prefix[tmp]
            return Value(("place",old),"char *")
        need(self.abi.canon(typ(dst)) in self.widths and (key or dst["kind"] == "MemberExpr"),
             "unsupported pointer alias or assignment")
        nested=wrapper(src)
        if nested["kind"]=="BinaryOperator" and nested.get("opcode")=="=":
            # Restrict chained stores to distinct fields of the same simple
            # receiver. Calls and arithmetic operands never acquire assignment
            # effects, so no unspecified argument/operand order is selected.
            inner,rhs=kids(nested)
            need(dst["kind"]==inner["kind"]=="MemberExpr" and
                 dst.get("referencedMemberDecl")!=inner.get("referencedMemberDecl") and
                 self.abi.canon(typ(dst))==self.abi.canon(typ(inner))==self.abi.size and
                 wrapper(rhs)["kind"] in ("IntegerLiteral","ImplicitCastExpr"),
                 "unmodeled chained assignment")
            value=self.assign(p,inner,rhs)
            need(value.term[0]=="constant", "unresolved chained scalar")
            name=self.field(p,dst)
            self.emit(p,f"write {self.root} @{{loc}}",dst)
            if name in self.metadata:
                self.emit(p,f"extent_set {self.symbol(value)} {self.metadata[name]} @{{loc}}",dst)
            p.fields[name]=value
            return value
        return super().assign(p,dst,src)

    def apply_helper(self,p,call):
        callee,*args = kids(call)
        name = self.target(callee)
        need(name not in self.source_stack and len(self.source_stack)<8 and name not in self.s.primitives,
             "recursive or unresolved helper")
        function = self.abi.definition(name)
        sig = self.abi.signatures[name]
        values = self.arguments(p,args,sig[1])
        need(self.place(p,values[0]) == self.root,"helper receiver must be the acquired package")
        saved = p.values
        p.values = {k["id"]:v for k,v in zip(params(function),values)}
        returned = []
        self.returns.append(returned)
        self.source_stack.append(name)
        self.expanded.add(name)
        fallthrough = self.statement([p],body(function))
        self.returns.pop()
        self.source_stack.pop()
        if sig[0]=="void":
            returned.extend((q,None) for q in fallthrough)
        else:
            need(not fallthrough and returned, "missing helper result")
        for state,_ in returned:
            state.values = saved.copy()
        return returned

    def statement(self,states,n):
        k,cs = n["kind"],kids(n)
        if k=="ReturnStmt" and self.returns:
            name=self.source_stack[-1]
            if self.abi.signatures[name][0]=="void":
                need(not cs,"void helper returned a value")
                self.returns[-1].extend((q,None) for q in states)
                return []
            need(len(cs)==1,"missing helper return")
            for p in states:
                value=self.expr(p,cs[0])
                for field,child in self.children.items():
                    count=self.s.fields[field]["count"]
                    obligation(p.extents[child] == p.fields[count] and not p.outstanding_results,
                               "helper exits with incomplete extent invariant")
                    self.emit(p,f"read {child} @{{loc}}",n)
                if name in self.abi.views:
                    f=self.abi.views[name]
                    child=self.children[f["backing"]]
                    obligation(value.term == ("place",child) and value.type=="char *", "wrong view backing")
                    obligation(f["length"] <= p.prefix[child], "unproved initialized prefix")
                    slot=self.slot("view")
                    self.descriptors[slot]=f
                    self.emit(p,f"view_bind {child} {slot} @{{loc}}",n)
                    self.emit(p,f"view_park {slot} @{{loc}}",n)
                    value=Value(("view",slot),"char *")
                else:
                    need(value.type == "int" and value.term[0]=="constant","unresolved helper status")
                self.returns[-1].append((p,value))
            return []
        if k=="DeclStmt":
            out=states
            for var in cs:
                need(var["kind"]=="VarDecl" and not var.get("storageClass") and not var.get("tls") and
                     self.abi.canon(typ(var)) in ("char *","void *","int",self.abi.size),
                     "unsupported local declaration")
                init=kids(var)
                if init:
                    need(len(init)==1,"unsupported initializer")
                    src=wrapper(init[0])
                    results=[]
                    for p in out:
                        if src["kind"]=="CallExpr" and self.target(kids(src)[0]) not in self.s.primitives:
                            for q,v in self.apply_helper(p,src):
                                need(v.type==self.abi.canon(typ(var)),"incompatible helper result")
                                q.values[var["id"]]=v
                                results.append(q)
                        else:
                            self.assign(p,var,src)
                            results.append(p)
                    out=results
            return out
        if k=="CallExpr":
            name=self.target(cs[0])
            if name in self.s.primitives:
                need(self.s.primitives[name]["effect"]=="release" and len(cs)==2,"unmodeled statement call")
                for p in states:
                    slot=self.place(p,self.expr(p,cs[1]))
                    self.emit(p,f"destroy_with {slot} {self.families[self.s.family]} @{{loc}}",n)
                    p.disposed.add(slot)
                self.calls.add(name)
                return states
            need(self.abi.signatures[name][0]=="void","unused helper result")
            return [q for p in states for q,_ in self.apply_helper(p,n)]
        if k=="ReturnStmt" and not self.returns:
            need(not cs, "void consumer cannot return a resource")
            for p in states:
                self.emit(p,"return",n)
            return []
        if k=="CStyleCastExpr" and n.get("castKind")=="ToVoid":
            for p in states:
                self.expr(p,only(n))
            return states
        return super().statement(states,n)

    def graph(self):
        p=PathState(0)
        p.prefix={}
        p.disposed=set()
        p.values[params(self.abi.entry)[0]["id"]]=Value(("place",self.root),self.abi.parent_type)
        for key,f in self.s.fields.items():
            if f["kind"]!="owned_bytes":
                p.fields[key]=self.integer(f["entry"],self.abi.size)
        relations=[]
        for key,child in self.children.items():
            count=self.s.fields[key]["count"]
            p.extents[child]=p.fields[count]
            p.prefix[child]=self.s.fields[key]["initialized_prefix"]
            relations.append(f"extent_relation {child} {self.metadata[count]} {self.symbol(p.fields[count])}")
        for q in self.statement([p],body(self.abi.entry)):
            self.emit(q,"return",self.abi.entry)
        rows=["crust-ir 1", "aggregate_drop "+" ".join(map(str,[self.root,self.families[self.s.family],*self.children.values()])),
              *relations, f"size_bits {self.widths[self.abi.size][1].bit_length()}"]
        for value,symbol in self.symbols.items():
            need(value.term[0]=="constant" and value.type==self.abi.size,"unresolved byte count")
            rows.append(f"extent_literal {symbol} {value.term[1]}")
        for slot,f in self.descriptors.items():
            rows.append(f"view_range {slot} {f['offset']} {f['length']} {f['permission']}")
        rows.extend(f"slot {i} {kind}" for i,kind in enumerate(self.slots))
        for i,block in enumerate(self.blocks):
            rows.append(f"block {i}")
            rows.extend(block)
        return "\n".join(rows)+"\n"


def check(args,overlay):
    from check import implementation_hashes, machine
    sources_at_entry=implementation_hashes()
    source,client=args.source.resolve(strict=True),args.client.resolve(strict=True)
    need(args.audit is not None, "native operand/declarator audit required")
    tx=Translation(args.clang,[source,client],args.include,[],args.system, defines=getattr(args,"define",()), target=getattr(args,"target",None), flags=getattr(args,"cflag",()))
    try:
        # A header's private definitions have internal linkage in the client's
        # translation unit. Inspect that actual definition and preprocessing.
        preliminary,_=tx.parse(client)
        definitions={n["name"]:n for n in kids(preliminary) if n["kind"]=="FunctionDecl" and body(n)}
        selected=set()
        todo=[ident(overlay["entry"])]
        primitives=set(overlay["primitives"])
        while todo:
            name=todo.pop()
            if name in selected:
                continue
            need(name in definitions, "missing function definition or primitive contract: " + name)
            need(len(selected) < 64, "definition closure exceeds 64 functions")
            selected.add(name)
            for node in tree(body(definitions[name])):
                if node["kind"]=="DeclRefExpr" and node["referencedDecl"]["kind"]=="FunctionDecl":
                    target=node["referencedDecl"]["name"]
                    if target not in primitives:
                        todo.append(target)
        ast,deps=tx.parse(client,args.audit,selected,resource_operands=True)
        need(str(source) in deps and set(overlay["views"]) <= selected,"view provider outside checked TU")
        # Clang's JSON omits repeated filenames in primary locations. Track its
        # source-manager stream through top-level declarations; reject macros
        # and ambiguous ownership-bearing provider locations.
        current=None
        origins={}
        for node in kids(ast):
            loc=node.get("loc",{})
            if "file" in loc:
                current=Path(loc["file"]).resolve()
            if node["kind"]=="FunctionDecl" and node.get("name") in selected and body(node):
                need("spellingLoc" not in loc and "expansionLoc" not in loc and current is not None,
                     "unresolved function definition origin")
                origins[node["name"]]=current
        need(origins[overlay["entry"]] == client and all(origins[name]==source for name in overlay["views"]),
             "getter/client definition origin differs from submitted source")
        widths=machine(tx)
        abi=ByteABI(ast,overlay,widths,selected)
        lower=ByteLower(abi,widths)
        lower.newlines=[] # Clang emits source-local offsets recorded in evidence
        lower.native_constants=tx.scalar_constants[str(client)]
        lower.sizes=tx.size_operands[str(client)]
        lower.branches=tx.branch_operands[str(client)]
        graph=lower.graph()
        slots={key:lower.children[name] for key,decl in abi.fields.items()
               if (name:=decl["name"]) in lower.children}
        metadata={key:lower.metadata[name] for key,decl in abi.fields.items()
                  if (name:=decl["name"]) in lower.metadata}
        effects={name:(("try_replace",lower.families[f["family"]],slots,metadata)
                       if f["effect"]=="replace_positive" else ("destroy_with",lower.families[f["family"]]))
                 for name,f in abi.spec.primitives.items()}
        correspondence=check_calls(graph,lower.evidence,ast,selected,effects)
        correspondence["pruned_scalar_edges"] = check_pruned_edges(graph, lower.side_conditions, lower.affine_evidence)
        # Re-derive the concrete backing declaration for each pointer return
        # independently of the expression reducer and check its serialized slot.
        return_slots={}
        for name in abi.views:
            for node in tree(body(abi.definition(name))):
                if node["kind"]!="ReturnStmt":
                    continue
                operand=wrapper(only(node))
                while operand["kind"]=="ImplicitCastExpr" and operand.get("castKind") in ("LValueToRValue","NoOp"):
                    operand=wrapper(only(operand))
                field=operand.get("referencedMemberDecl")
                need(operand["kind"]=="MemberExpr" and field in slots,"unresolved source backing-place identity")
                loc=node["range"]["begin"]
                return_slots[name,loc.get("expansionLoc",loc)["offset"]]=slots[field]
        covered=set()
        for row in lower.evidence:
            words=row["effect"].split()
            if words[0]=="view_bind":
                site=row["function"],row["source_offset"]
                need(return_slots.get(site)==int(words[1]),"lowered view backing differs from source")
                covered.add(site)
        need(covered==set(return_slots),"missing source view return")
        correspondence["checked_view_return_sites"]=len(covered)
        res=subprocess.run([args.kernel],input=graph,text=True,capture_output=True,timeout=15)
        if res.returncode==1:
            raise Violation(res.stderr.strip())
        need(res.returncode==0 and res.stdout.strip()=="verified","CFG unsupported: "+res.stderr.strip())
        receipt={"ir":graph,"ir_sha256":sha(graph.encode()),"function":overlay["entry"],
                 "status":"verified_with_trust","integer_profile":lower.scalars.profile(),"arithmetic_evidence":lower.arithmetic_evidence,"affine_evidence":lower.affine_evidence,"interval_evidence":lower.interval_evidence,
                 "source_effects":lower.evidence,"source_correspondence":correspondence,"checked_side_conditions":lower.side_conditions}
        entries={"composed_client":receipt}
        proof=replay(args.lean.resolve(strict=True),args.kernel,entries) if args.lean else {"scope":"not requested"}
        need(implementation_hashes()==sources_at_entry,"source verifier changed during qualification")
        if args.dump_dir:
            args.dump_dir.mkdir(parents=True,exist_ok=False)
            (args.dump_dir/"composed_client.ir").write_text(graph)
        return {"status":"verified_with_trust","verification_engine":"shared CFG with directly elaborated C helper bodies",
                "verification_sources_sha256":sources_at_entry,"profile":tx.profile,"established":entries,
                "definitions":{name:str(path) for name,path in sorted(origins.items())},"dependencies":deps,
                "source_revision":{str(p):tx.files[str(p)] for p in (source,client)},
                "contracts_sha256":sha(args.contracts.read_bytes()),"kernel_sha256":sha(args.kernel.read_bytes()),
                "audit_sha256":sha(args.audit.read_bytes()),"trusted":{"entry":"exclusive fully initialized heap record, distinct compatible live child allocation for every field",
                "fields":abi.spec.fields,"applied_primitives":{k:abi.spec.primitives[k] for k in sorted(lower.calls)},
                "family":abi.spec.family,"environment":"no allocator reentry, escape, asynchronous access or concurrent interference; positive-size replacement failure preserves the original and success preserves the retained byte prefix"},
                "independent_witness_checking":proof,"native_operands":tx.operand_coverage[str(client)],
                "scope":"call-site specialization for the declared acquired inventory and named initialized prefixes",
                "correspondence":"native AST operands and if edges checked; full source-to-CFG refinement and correct entry assumptions remain open"}
    finally:
        tx.close()
