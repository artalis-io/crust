"""Bind a checked byte-returning getter and link its public client's nullable call.

The linker preserves the producer's two distinct exits. It uses exactly the
constructor and destructor graphs already checked by the kernel. A public
client uses only the getter's guaranteed prefix, even if a provider establishes
more bytes on a particular path.
"""
from arithmetic import Scalars
from abi import ABI, body, kids, only, params, typ
from lower import binding, wrapper
from schema import need, obligation
from translation import sha


def implicit(node, conversion):
    node = wrapper(node)
    need(node["kind"] == "ImplicitCastExpr" and node.get("castKind") == conversion,
         "unexpected expression conversion")
    return wrapper(only(node))


def direct(node):
    ref = implicit(node, "LValueToRValue")
    need(ref["kind"] == "DeclRefExpr", "expected a direct automatic binding")
    return binding(ref)


def called(abi, node, symbol):
    need(node["kind"] == "CallExpr", "expected direct contract call")
    callee, *args = kids(node)
    ref = implicit(callee, "FunctionToPointerDecay")
    need(ref["kind"] == "DeclRefExpr" and binding(ref) in abi.by_id and
         abi.by_id[binding(ref)]["name"] == symbol, "unexpected contract callee")
    return args


def automatic(node, ctype, abi):
    need(node["kind"] == "DeclStmt", "expected initialized local declaration")
    var = only(node)
    need(var["kind"] == "VarDecl" and not var.get("storageClass") and not var.get("tls")
         and abi.canon(typ(var)) == ctype, "unsupported local type or duration")
    return var, wrapper(only(var))


def get_contract(tx, source, spec, width, audit):
    name = spec.roles["borrow_bytes"]
    ast, deps = tx.parse(source, audit, [name], resource_operands=True)
    abi = ABI(ast, spec, True, width)
    fn = abi.definition(name)
    ret = only(body(fn))
    need(ret["kind"] == "ReturnStmt", "getter must directly return its declared borrowed field")
    member = implicit(implicit(only(ret), "NoOp"), "LValueToRValue")
    receiver, = params(fn)
    need(member["kind"] == "MemberExpr" and member.get("isArrow") and
         direct(only(member)) == receiver["id"], "getter uses a different owner or projection")
    field = spec.functions[name]["field"]
    field_decl = abi.fields.get(member.get("referencedMemberDecl"), {})
    obligation(field_decl.get("name") == field and abi.canon(typ(member)) == "unsigned char *",
               "getter result is not the contracted byte field")
    need(abi.signatures[name] == ("const unsigned char *", (abi.public_type,)), "unexpected getter ABI")
    return {"function": name, "status": "verified", "signature": abi.signatures[name],
            "effect": "shared_result_from_receiver", "bytes": spec.fields[field]["initialized_prefix"],
            "definition_checked": "direct declaration-bound field return", "dependencies": deps,
            "native_operands": tx.operand_coverage[str(source.resolve())]}


def split_graph(graph):
    header = []
    blocks = []
    for line in graph.splitlines():
        words = line.split()
        if words[0] == "block":
            need(int(words[1]) == len(blocks), "noncanonical CFG block numbering")
            blocks.append([])
        elif blocks:
            blocks[-1].append(words)
        else:
            header.append(words)
    return header, blocks


def shift_terminator(words, base):
    counts = {"present": 2, "try_alloc_with": 2, "try_alloc_sized": 2, "try_alloc": 2}
    count = len(words)-1 if words[0] == "edges" else counts.get(words[0])
    need(count is not None, "unsupported constructor or destructor control transfer")
    return words[:-count] + [str(base+int(i)) for i in words[-count:]]


class LinkedClient:
    def __init__(self, ctor, drop, backing, prefix):
        self.header, self.blocks = split_graph(ctor)
        self.header = [row for row in self.header if row[0] not in
                       ("aggregate_result","prefix_result","extent_relation")]
        self.slot_count = sum(row[0] == "slot" for row in self.header)
        dheader,self.drop = split_graph(drop)
        slots = [row for row in self.header if row[0]=="slot"]
        need(all(row in slots for row in dheader if row[0]=="slot"),
             "destructor requires additional temporaries; graph substitution unsupported")
        self.success = len(self.blocks)
        self.failure = self.success + 1
        for rows in self.blocks:
            if rows[-1] != ["return"]:
                continue
            need(len(rows) >= 2 and rows[-2][0] in ("export_aggregate","export_null"),
                 "unclassified constructor return")
            target = self.success if rows[-2][0]=="export_aggregate" else self.failure
            rows[-2:] = [["edges",str(target)]]
        self.blocks.extend([[],[]])
        self.backing = backing
        self.prefix = prefix

    def append_drop(self, current):
        base = len(self.blocks)
        self.blocks[current].append(["edges", str(base)])
        continuation = base + len(self.drop)
        for block in self.drop:
            end = (["edges", str(continuation)] if block[-1]==["return"] else
                   shift_terminator(block[-1], base))
            self.blocks.append([*block[:-1],end])
        self.blocks.append([])
        return continuation

    def add_view(self):
        slot = str(self.slot_count)
        self.slot_count += 1
        self.header.extend([["slot",slot,"view"],["view_range",slot,"0",str(self.prefix),"shared"]])
        return slot

    def serialize(self):
        header = [" ".join(words) for words in self.header if words[0]!="slot"]
        header.extend(" ".join(words) for words in self.header if words[0]=="slot")
        for i, block in enumerate(self.blocks):
            header.append(f"block {i}")
            header.extend(" ".join(row) for row in block)
        return "\n".join(header)+"\n"


class ClientPath:
    def __init__(self, abi, spec, owner, linked, present, branches, scalars):
        self.abi = abi
        self.scalars = scalars
        self.roles = spec.roles
        self.owner = owner
        self.linked = linked
        self.present = present
        self.consumed = False
        self.block = linked.success if present else linked.failure
        self.active = {}
        self.branches = branches
        self.events = []

    def op(self, *words):
        self.linked.blocks[self.block].append(list(words))

    def receiver(self, node):
        need(direct(node) == self.owner, "call receiver differs from constructor result")
        obligation(self.present and not self.consumed, "method requires live nonnull package")

    def statements(self, nodes):
        before = set(self.active)
        for n in nodes:
            if self.block is None:
                break
            self.statement(n)
        for key in list(self.active):
            if key not in before:
                if self.block is not None:
                    self.op("end",self.active[key],"@0")
                del self.active[key]

    def statement(self,n):
        children = kids(n)
        kind = n["kind"]
        if kind == "CompoundStmt":
            self.statements(children)
        elif kind == "IfStmt":
            need(len(children) in (2,3) and self.branches.get(n["id"]) ==
                 [children[0]["id"],children[1]["id"],children[2]["id"] if len(children)==3 else None],
                 "unconfirmed client branch targets")
            cond = wrapper(children[0])
            negate = cond["kind"] == "UnaryOperator" and cond.get("opcode")=="!"
            operand = only(cond) if negate else cond
            need(direct(operand) == self.owner, "only branching on the nullable result is admitted")
            obligation(not self.consumed, "condition evaluates consumed pointer")
            arm = 1 if self.present != negate else 2
            self.events.append(["nullable_branch",arm])
            if arm < len(children):
                self.statement(children[arm])
        elif kind == "ReturnStmt":
            need(not children, "unexpected client return value")
            for slot in self.active.values():
                self.op("end",slot,"@0")
            self.op("return")
            self.block = None
        elif kind == "DeclStmt":
            var,call = automatic(n,"const unsigned char *",self.abi)
            args = called(self.abi,call,self.roles["borrow_bytes"])
            need(len(args)==1,"invalid getter call")
            self.receiver(args[0])
            slot = self.linked.add_view()
            self.active[var["id"]] = slot
            self.op("view_bind",str(self.linked.backing),slot,"@0")
            self.events.append(["shared_view",self.linked.prefix])
        elif kind == "CStyleCastExpr" and n.get("castKind")=="ToVoid":
            read = implicit(only(n),"LValueToRValue")
            need(read["kind"]=="ArraySubscriptExpr" and typ(read)=="const unsigned char",
                 "expected a byte read through the borrowed result")
            ptr,index = kids(read)
            local = direct(ptr)
            need(local in self.active, "read requires an in-scope borrowed result")
            index = wrapper(index)
            need(index["kind"]=="IntegerLiteral" and typ(index) in
                 ("int","unsigned int","long","unsigned long","long long","unsigned long long"),
                 "only fixed nonnegative indices are supported")
            offset = self.scalars.index(int(index["value"]),self.abi.canon(typ(index)),self.abi.size).term[1]
            obligation(0 <= offset < self.linked.prefix,"read is outside the public initialized prefix")
            self.op("read",self.active[local],"@0")
            self.events.append(["read_byte",offset])
        elif kind == "CallExpr":
            args = called(self.abi,n,self.roles["consume"])
            need(len(args)==1,"invalid consuming call")
            self.receiver(args[0])
            self.block = self.linked.append_drop(self.block)
            self.consumed = True
            self.events.append(["consume"])
        else:
            need(kind == "NullStmt", "unsupported public client statement: "+kind)


def link_client(tx,source,spec,width,audit,p,d,getter):
    name = spec.roles["client"]
    ast,deps = tx.parse(source,audit,[name],resource_operands=True)
    abi = ABI(ast,spec,False,width)
    linkage={name:abi.signatures[name] for name in p["linkage"]}
    need(linkage==p["linkage"], "cross-unit constructor, getter or destructor ABI mismatch")
    decl,*rest = kids(body(abi.entry))
    owner,call = automatic(decl,abi.public_type,abi)
    need(not called(abi,call,spec.roles["construct"]), "unexpected constructor arguments")
    # Both graph units number root and fields by the same declarative schema.
    field = spec.functions[spec.roles["borrow_bytes"]]["field"]
    backing = p["field_slots"][field]
    graph = LinkedClient(p["ir"],d["ir"],backing,getter["bytes"])
    operations = {}
    for succeeds in (True,False):
        path = ClientPath(abi,spec,owner["id"],graph,succeeds,tx.branch_operands[str(source.resolve())][name],
                          Scalars(tx.integer_profile()))
        path.statements(rest)
        if path.block is not None:
            path.op("return")
        operations["nonnull" if succeeds else "null"] = path.events
    ir = graph.serialize()
    return abi, {"status":"verified_with_trust","function":name,"signature":abi.signatures[name],
                 "linkage":linkage, "dependencies":deps, "ir":ir,"ir_sha256":sha(ir.encode()),
                 "public_operations":operations, "initial_inventory":[],
                 "native_operands":tx.operand_coverage[str(source.resolve())],
                 "scope":"call-site graph substitution of checked producer exports and checked consuming definition"}
