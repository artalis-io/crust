"""Ownership-only client lowering for a registry of verified nullable package producers.

The linking driver supplies authenticated public contracts from the same admission run.
A caller may pass its unchanged scalar/pointer parameters, test null, explicitly move,
create a shared local view, end the view, and consume via its public destructor.
"""
from dataclasses import dataclass, field
import re

from verify import Rejected, oblige, body, direct, kids, one, parameters, require, typ, unwrap


def local(n, kind="VarDecl"):
    n = unwrap(n)
    require(n["kind"] == "DeclRefExpr" and n["referencedDecl"]["kind"] == kind,
            "expected a plain binding with no intervening conversion")
    return n["referencedDecl"]["id"]


@dataclass
class State:
    # Piecewise-constant per-path ownership. Values are null/live/dead. Each
    # loan records its owner place; a live loan prevents reuse of that place.
    owners: dict = field(default_factory=dict)
    loans: dict = field(default_factory=dict)
    positive: set = field(default_factory=set)
    length_bounds: dict = field(default_factory=dict)
    returned: bool = False
    trace: list = field(default_factory=list)

    def clone(self):
        return State(self.owners.copy(), self.loans.copy(), self.positive.copy(), self.length_bounds.copy(), self.returned, self.trace.copy())


class Client:
    def __init__(self, ast, name, providers):
        require(not any(d.get("kind") == "FileScopeAsmDecl" for d in kids(ast)),
                "file-scope assembly invalidates client linkage assumptions")
        self.providers = providers
        self.used = set()
        self.types = {}
        self.loan_ids = {}
        self.factories = {}
        self.fields = {}
        self.methods = {}
        self.limit_inputs = {}
        self.count = 0
        candidates = [d for d in kids(ast) if d["kind"] == "FunctionDecl" and d.get("name") == name]
        require(len(candidates) == 1, "client requires a unique definition")
        self.function = candidates[0]
        params = parameters(self.function)
        self.params = {p["id"]:typ(p) for p in params}
        require(body(self.function) is not None and
                not self.function.get("variadic") and typ(self.function).startswith("void (") and
                all(k["kind"] in {"ParmVarDecl","CompoundStmt"} for k in kids(self.function)),
                "unsupported client signature")
        for p in params:
            require(not kids(p) and not p.get("storageClass") and
                    p["range"]["begin"].get("offset") is not None and
                    p["range"]["end"].get("offset") is not None and
                    p["range"]["end"]["offset"] == p["loc"].get("offset") and
                    re.fullmatch(r"(?:const )?[a-zA-Z_]\w* \*", typ(p)),
                    "client parameter must be a plain pointer declarator")
        for factory, contract in providers.items():
            matches = [d for d in kids(ast) if d["kind"] == "FunctionDecl" and d.get("name") == factory]
            if not matches:
                continue
            require(len(matches) == 1, "ambiguous producer declaration")
            fn = matches[0]
            require(not fn.get("variadic") and typ(fn) == contract["signature"] and
                    fn.get("storageClass") in {None, "extern"} and
                    all(k["kind"] == "ParmVarDecl" and not kids(k) for k in kids(fn)),
                    "producer prototype disagrees with linked definition or carries effects")
            self.factories[fn["id"]] = (factory, fn)
            iface = contract["interface"]
            records = [d for d in kids(ast) if d["kind"] == "RecordDecl" and
                       d.get("name") == iface and d.get("completeDefinition")]
            require(len(records) == 1 and records[0].get("tagUsed") == "struct",
                    "expected a complete named public interface struct")
            fields = [d for d in kids(records[0]) if d["kind"] == "FieldDecl" and
                      d.get("name") == contract["destructor_member"]]
            require(len(fields) == 1 and typ(fields[0]) == f"void (*)({iface} *)" and not kids(fields[0]),
                    "public destructor requires exact void(interface *) prototype")
            key = (iface, fields[0]["id"])
            require(iface not in self.fields or self.fields[iface] == key, "conflicting public interface")
            self.fields[iface] = key
            if "mutable_method" in contract:
                method = contract["mutable_method"]
                methods = [d for d in kids(records[0]) if d.get("name") == method["member"]]
                require(len(methods) == 1 and typ(methods[0]) == f"int (*)({iface} *, const char *, size_t)",
                        "incompatible public mutable method declaration")
                self.methods[factory] = methods[0]["id"]

    def lower(self, n):
        self.count += 1
        require(self.count <= 1024, "client syntax budget exceeded")
        kind = n["kind"]
        if kind == "CompoundStmt":
            return ("sequence", [self.lower(k) for k in kids(n)])
        if kind == "ReturnStmt":
            require(not kids(n), "client cannot return a capability")
            return ("return",)
        if kind == "IfStmt":
            parts = kids(n)
            require(len(parts) in {2,3}, "unsupported client condition")
            expr = unwrap(parts[0])
            invert = expr["kind"] == "UnaryOperator" and expr.get("opcode") == "!"
            if invert:
                test = one(expr)
                if test["kind"] == "CStyleCastExpr" and test.get("castKind") == "PointerToIntegral":
                    param = local(one(test),"ParmVarDecl")
                    require(typ(test) == "size_t" and self.params.get(param) == "void *" and
                            len(parts) == 2 and parts[1]["kind"] == "ReturnStmt" and not kids(parts[1]),
                            "limit guard must return when the decoded size is zero")
                    return ("positive_guard",param)
            slot = local(one(expr) if invert else expr)
            require(slot in self.types, "presence test needs a package owner")
            return ("if",slot,invert,self.lower(parts[1]),
                    self.lower(parts[2]) if len(parts) == 3 else ("sequence",[]))
        if kind == "DeclStmt":
            v = one(n)
            require(v["kind"] == "VarDecl" and "init" in v and not v.get("storageClass")
                    and not v.get("tls") and v["id"] not in self.types,
                    "client requires initialized automatic places")
            expr = unwrap(one(v))
            dst = v["id"]
            if expr["kind"] == "CallExpr":
                parts = kids(expr)
                target = direct(parts[0])["id"]
                require(target in self.factories, "client calls a producer without verified evidence")
                name, fn = self.factories[target]
                iface = self.providers[name]["interface"]
                require(typ(v) == f"{iface} *" and typ(expr) == typ(v), "incompatible owning destination")
                args = parts[1:]
                require(len(args) == len(parameters(fn)), "wrong factory arity")
                for arg,p in zip(args,parameters(fn)):
                    src = local(arg,"ParmVarDecl")
                    require(src in self.params and self.params[src] == typ(p), "factory argument mismatch")
                if name in self.methods:
                    index = self.providers[name]["mutable_method"]["limit_argument"]
                    self.limit_inputs[dst] = (name,local(args[index],"ParmVarDecl"))
                self.types[dst] = iface
                self.used.add(name)
                return ("acquire",dst,name)
            if expr["kind"] == "GenericSelectionExpr":
                items = kids(expr)
                require(len(items) == 3 and items[1]["kind"] == "PointerType" and
                        items[2].get("associationKind") == "default" and items[2].get("selected"),
                        "expected explicit same-binding default association move")
                src = local(items[0])
                require(len(kids(items[2])) == 1 and src == local(kids(items[2])[0]) and src in self.types and
                        typ(v) == self.types[src] + " *", "move requires the same abstract interface")
                self.types[dst] = self.types[src]
                if src in self.limit_inputs:
                    self.limit_inputs[dst] = self.limit_inputs[src]
                return ("move",src,dst)
            src = local(expr)
            require(src in self.types and typ(v) == "const " + self.types[src] + " *",
                    "plain pointer copy cannot create a second owning package")
            self.loan_ids[dst] = len(self.loan_ids)
            return ("borrow",src,dst)
        if kind == "CStyleCastExpr" and n.get("castKind") == "ToVoid":
            loan = local(one(n))
            require(loan in self.loan_ids, "explicit loan end requires local shared view")
            return ("end",loan)
        if kind == "CallExpr":
            parts = kids(n)
            if len(parts) == 4:
                member = unwrap(parts[0])
                require(member["kind"] == "MemberExpr" and member.get("isArrow"), "unverified mutable dispatch")
                owner = local(one(member))
                require(owner in self.limit_inputs and local(parts[1]) == owner, "mutable method receiver mismatch")
                factory,param = self.limit_inputs[owner]
                require(member["referencedMemberDecl"] == self.methods[factory], "mutable callback slot mismatch")
                # This initial client language proves input extent and nonaliasing for narrow
                # string literals. General spans require a separate checked permission.
                span = unwrap(parts[2],("NoOp","ArrayToPointerDecay"))
                count = unwrap(parts[3],("IntegralCast",))
                match = re.fullmatch(r"char *\[(\d+)\]",typ(span))
                require(span["kind"] == "StringLiteral" and match and count["kind"] == "IntegerLiteral" and
                        int(count["value"]) <= int(match[1]), "input must be a bounded static literal span")
                return ("mutate",owner,param,factory,int(count["value"]))
            require(len(parts) == 2, "unsupported package dispatch")
            member = unwrap(parts[0])
            require(member["kind"] == "MemberExpr" and member.get("isArrow"), "unverified callback")
            slot = local(one(member))
            require(slot in self.types and slot == local(parts[1]) and
                    self.fields[self.types[slot]][1] == member.get("referencedMemberDecl") and
                    typ(n) == "void", "dispatch must consume the receiver through its verified slot")
            return ("consume",slot)
        raise Rejected("unsupported client statement: " + kind)

    def record(self,s,opcode,*arguments):
        owners = "".join({"live":"L","null":"N"}.get(s.owners.get(place),"-") for place in self.types)
        loans = ",".join(str(self.owner_ids[s.loans[loan]]) if loan in s.loans else "-"
                         for loan in self.loan_ids)
        s.trace.append(" ".join(map(str,(opcode,*arguments,owners+"/"+loans))))

    def run(self, ins, paths):
        op = ins[0]
        if op == "sequence":
            for child in ins[1]:
                paths = self.run(child,paths)
            return paths
        result = []
        for s in paths:
            if s.returned:
                result.append(s)
                continue
            if op == "if":
                _,owner,invert,yes,no = ins
                value = s.owners.get(owner)
                require(value in {"null","live"}, "presence test through invalidated owner")
                self.record(s,"present" if value == "live" else "absent",self.owner_ids[owner])
                result += self.run(yes if (value == "live") != invert else no,[s])
                continue
            if op == "positive_guard":
                failure = s.clone()
                failure.returned = True
                result.append(failure)
                s.positive.add(ins[1])
            elif op == "mutate":
                _,src,param,factory,count = ins
                method = self.providers[factory]["mutable_method"]
                require(method["precondition"] != "positive-limit" or
                        param in s.positive, "mutable method requires a proven positive limit")
                oblige(s.owners.get(src) == "live" and src not in s.loans.values(),
                       "exclusive mutable access requires a live unborrowed owner")
                if method["precondition"] == "representable-append":
                    bound = s.length_bounds[src] + count
                    require(bound < 1 << method["size_bits"], "public append budget may exceed size_t")
                    s.length_bounds[src] = bound
                    self.record(s,"append",self.owner_ids[src],count,bound)
                else:
                    self.record(s,"exclusive",self.owner_ids[src])
            elif op == "return":
                s.returned = True
            elif op == "acquire":
                failure = s.clone()
                failure.owners[ins[1]] = "null"
                self.record(failure,"null",ins[2],self.owner_ids[ins[1]])
                result.append(failure)
                method = self.providers[ins[2]].get("mutable_method",{})
                if "initial_length_bound" in method:
                    s.length_bounds[ins[1]] = method["initial_length_bound"]
                s.owners[ins[1]] = "live"
                self.record(s,"live",ins[2],self.owner_ids[ins[1]])
            elif op in {"move","borrow","consume"}:
                src = ins[1]
                oblige(s.owners.get(src) == "live", "access requires live nonnull package")
                if op == "borrow":
                    s.loans[ins[2]] = src
                    self.record(s,"borrow",self.owner_ids[src],self.loan_ids[ins[2]])
                else:
                    oblige(src not in s.loans.values(), "consumption or movement conflicts with loan")
                    s.owners[src] = "dead"
                    if op == "move":
                        s.owners[ins[2]] = "live"
                        if src in s.length_bounds:
                            s.length_bounds[ins[2]] = s.length_bounds.pop(src)
                        self.record(s,"move",self.owner_ids[src],self.owner_ids[ins[2]])
                    else:
                        self.record(s,"consume",self.owner_ids[src])
            elif op == "end":
                require(ins[1] in s.loans, "loan has already ended")
                del s.loans[ins[1]]
                self.record(s,"end",self.loan_ids[ins[1]])
            result.append(s)
        require(len(result) <= 256, "client path budget exceeded")
        return result

    def check(self):
        ir = self.lower(body(self.function))
        self.owner_ids = {place:i for i,place in enumerate(self.types)}
        ifaces = {self.providers[f]["interface"] for f in self.used}
        require(len(ifaces)==1, "client requires one verified abstract interface")
        states = self.run(ir,[State()])
        oblige(all(not s.loans and "live" not in s.owners.values() for s in states),
                "client exit leaves package or loan obligations")
        instructions = [f"client {next(iter(ifaces))} {len(self.types)} {len(self.loan_ids)}"]
        widths = {self.providers[f]["mutable_method"]["size_bits"] for f in self.used
                  if self.providers[f].get("mutable_method",{}).get("precondition") == "representable-append"}
        if widths:
            require(len(widths) == 1, "client uses incompatible size widths")
            instructions[0] += " " + str(widths.pop())
        for state in states:
            instructions += ["path", *state.trace, "return"]
        instructions.append("complete")
        return {"client_ir":"\n".join(instructions)+"\n",
                "checked_transitions":sum(len(s.trace) for s in states), "function": self.function["name"], "status": "verified_with_trust",
                "producer_contracts": sorted(self.used), "normal_paths": len(states),
                "open_obligations_at_exit": 0}


def check_client(ast, entry, providers):
    return Client(ast,entry,providers).check()
