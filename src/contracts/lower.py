"""Acyclic ownership CFG lowering with checked scalar side conditions.

Each path has its own block and scalar environment. Nullable allocation forks
inside the kernel and rejoins before subsequent C conditions refine the owner.
"""
from bisect import bisect_right
from copy import deepcopy
from dataclasses import dataclass, field

from abi import BYTE_POINTERS, CHARACTER_TYPES, body, kids, only, params, tree, typ
from schema import need, obligation
from arithmetic import COMPARE, Decision, INVERSE, SWAP, Scalars, Value, affine_certificate, contradiction, premises, rank, refine, refine_interval

@dataclass
class PathState:
    block: int
    values: dict = field(default_factory=dict)
    fields: dict = field(default_factory=dict)
    bounds: dict = field(default_factory=dict)
    extents: dict = field(default_factory=dict)
    allocated: set = field(default_factory=set)
    facts: list = field(default_factory=list)
    replaced: set = field(default_factory=set)
    results: dict = field(default_factory=dict)
    outstanding_results: set = field(default_factory=set)

def wrapper(n):
    while n["kind"] == "ParenExpr":
        n = only(n)
    return n

def binding(n):
    return n["referencedDecl"]["id"]

class Lower:
    def __init__(self, abi, provider, widths, role=None):
        self.abi, self.s, self.producer, self.widths = abi, abi.spec, provider, widths
        self.scalars = Scalars(widths)
        self.arithmetic_evidence = []
        self.affine_evidence = []
        self.interval_evidence = []
        self.role=role or ("construct" if provider else "client")
        self.typed_scalar = provider and self.s.version == 2
        self.scalar_terms = {}
        self.scalar_sites = {}
        self.result_fields = {f["count"] for f in self.s.fields.values() if f["kind"]=="owned_array"}
        self.result_fields.update(name for name, f in self.s.fields.items() if f["kind"]=="scalar")
        self.result_fields.update(offset for _,offset,_ in self.s.return_rooms)
        self.initialized_anchors = {name:f["initialized_through"] for name,f in self.s.fields.items()
                                    if self.s.version == 2 and "initialized_through" in f}
        self.open=self.role in ("mutate","consume")
        self.local_bindings = {}
        self.blocks = [[]]
        self.slots = []
        self.evidence = []
        self.side_conditions = []
        self.calls = set()
        self.expanded = set()
        families={p["family"] for p in self.s.primitives.values()} if provider else {self.s.family}
        self.families = {k:self.slot("allocator") for k in sorted(families)}
        self.root = self.slot("owner")
        self.children = {k:self.slot("owner") for k,v in self.s.fields.items() if provider and (v["kind"] == "owned_array" or (self.s.version == 4 and v["kind"] == "owned_bytes"))}
        self.element_widths = {name:(1 if self.s.fields[name].get("element") == "byte" else widths["pointer_bytes"])
                               for name in self.children}
        self.windows={}
        self.resize_sizes={}
        self.metadata={}
        self.symbols={}
        if self.open and self.s.version != 4:
            for field in self.children:
                name=self.s.fields[field]["count"]
                self.metadata[name]=self.slot("extent")
                self.symbol(Value(("entry",name),self.abi.size))
        if self.s.version == 4 and self.role == "construct":
            for desc in self.s.fields.values():
                if desc["kind"] == "owned_bytes":
                    count=desc["count"]
                    if count not in self.metadata:
                        self.metadata[count]=self.slot("extent")
        if self.s.version == 4 and self.role == "construct":
            for name, field in self.s.fields.items():
                if field["kind"] == "scalar":
                    need("equals" not in field or field["equals"] <= self.widths[self.abi.size][1],
                         "scalar equality exceeds target size_t")
                    self.metadata[name] = self.slot("extent")
        self.active_helpers = set()
        self.source_stack = [abi.entry["name"]]
        self.bindings = {}
        self.visits = 0

    def symbol(self,value):
        if value not in self.symbols:
            self.symbols[value]=self.slot("symbol")
        return self.symbols[value]

    def scalar_term(self,value):
        """Hash-cons target-typed definitions with their evaluated C conversions."""
        op,*args = value.derivation or value.term
        if op in ("implicit_cast","explicit_cast"):
            op = "cast"
        if op == "record_bytes":
            op,args = "lit",args
        elif op == "lit" or (op == "constant" and not value.derivation):
            op,args = "lit",[value.term[1]]
        elif op == "invariant":
            args = [args[0],value.term[1]]
        elif op == "parameter":
            op = "param"
        elif op == "entry":
            need(args[0] in self.metadata,"symbolic field lacks an extent contract")
            op,args = "field",[self.metadata[args[0]]]
        else:
            need(op in ("cast","neg","inv","add","sub","mul","div","rem","shl","shr"),
                 "unsupported symbolic scalar expression: "+op)
            args = [self.scalar_term(child) for child in args]
        key = (self.scalars.type_token(value.type),op,*args)
        if key not in self.scalar_terms:
            need(len(self.scalar_terms)<4096,"scalar term budget exceeded")
            self.scalar_terms[key] = len(self.scalar_terms)
        return self.scalar_terms[key]

    def scalar_headers(self):
        target = self.scalars.profile().split()[1:]
        width = self.widths["pointer_bytes"]
        rows = [" ".join(["scalar_target",*target,self.scalars.type_token(self.abi.size),
                         str(width),"twos_complement","checked"])]
        if self.role=="construct":
            order=list(self.abi.field_types)
            for name,field in self.s.fields.items():
                if field["kind"]=="owned_array":
                    rows.append(f"scalar_result {self.children[name]} {order.index(field['count'])} {self.element_widths[name]}")
                    if "initialized_through" in field:
                        rows.append(f"scalar_initialized {self.children[name]} {order.index(field['initialized_through'])}")
                if field["kind"]=="scalar" and "equals" in field:
                    ty=self.scalars.type_token(self.abi.field_types[name])
                    rows.append(f"scalar_value {order.index(name)} {ty} {field['equals']}")
            for owner, offset, minimum in self.s.return_rooms:
                rows.append(f"scalar_room {self.children[owner]} {order.index(offset)} {minimum}")
        captured = [(slot,self.scalar_term(value)) for value,slot in self.symbols.items()]
        rows.extend(f"scalar_field {self.metadata[self.s.fields[name]['count']]} {self.element_widths[name]}"
                    for name in self.children if self.open)
        rows.extend(" ".join(map(str,("scalar_term",idx,*op))) for op,idx in self.scalar_terms.items())
        rows.extend(f"scalar_extent {slot} {expr}" for slot,expr in captured)
        return rows

    def window(self,offset,length,permission,metadata=None):
        key=(offset,length,permission,metadata)
        if key not in self.windows:
            self.windows[key]=self.slot("view")
        return self.windows[key]

    def byte_index(self,p,n):
        n=wrapper(n)
        need(n["kind"] == "IntegerLiteral" and self.abi.canon(typ(n)) in self.widths,
             "expected direct nonnegative integer index")
        offset=int(n["value"])
        return self.scalars.index(offset,self.abi.canon(typ(n)),self.abi.size).term[1]

    def checked_byte_value(self,p,src,char_type):
        operand = wrapper(src)
        if operand["kind"] == "ImplicitCastExpr":
            need(operand.get("castKind") == "IntegralCast" and typ(operand) == char_type,
                 "unexpected character conversion")
            operand = wrapper(only(operand))
        if operand["kind"] == "UnaryOperator" and operand.get("opcode") == "-":
            literal = wrapper(only(operand))
            need(literal["kind"] == "IntegerLiteral", "character store requires a pure integer literal")
            value = self.record_scalar(p,operand,self.scalars.unary(p, "-", self.expr(p,literal), self.abi.canon(typ(operand))))
        else:
            need(operand["kind"] == "IntegerLiteral", "character store requires a pure integer literal")
            value = self.expr(p,operand)
        # Admission requires a value-preserving store. Use the actual target
        # range even for plain char, whose signedness depends on the ABI.
        converted = self.scalars.convert(p,value,char_type,preserve=True)
        if self.typed_scalar and wrapper(src)["kind"] == "ImplicitCastExpr":
            self.record_scalar(p,wrapper(src),converted)

    def symbolic_byte(self,p,subscript,rhs=None):
        need(self.typed_scalar and self.role == "construct", "symbolic byte access requires a typed constructor")
        char_type = self.abi.canon(typ(subscript))
        base,index = kids(subscript)
        loaded = wrapper(base)
        need(loaded["kind"] == "ImplicitCastExpr" and loaded.get("castKind") == "LValueToRValue",
             "byte access requires a direct owned field")
        member = wrapper(only(loaded))
        decl = self.abi.fields.get(member.get("referencedMemberDecl"),{})
        field = decl.get("name")
        need(member["kind"] == "MemberExpr" and field in self.children and
             self.s.fields[field].get("element") == "byte" and char_type in CHARACTER_TYPES and
             self.abi.canon(typ(base)) == char_type+" *","unestablished symbolic byte backing")
        owner = self.place(p,self.expr(p,base))
        need(owner == self.children[field], "symbolic byte operand is not the tracked owner")
        offset = self.expr(p,index)
        if offset.type != self.abi.size:
            need(wrapper(index)["kind"] == "IntegerLiteral", "symbolic byte index requires target size_t")
            # A C subscript keeps its integer type. Convert only for its proof
            # operand, after establishing the same numerical byte offset.
            offset = self.scalars.convert(p,offset,self.abi.size,preserve=True)
        # This is a proof-only endpoint. It gets no source scalar_eval event.
        end = self.scalars.binary(p,"+",offset,self.integer(1,self.abi.size),self.abi.size)
        if rhs is not None:
            self.checked_byte_value(p,rhs,char_type)
        op = "scalar_byte_read" if rhs is None else "scalar_byte_write"
        self.emit(p,f"{op} {owner} {self.scalar_term(offset)} {self.scalar_term(end)} @{{loc}}",subscript)

    def initialize_byte(self,p,dst,src):
        need(self.role == "construct" and self.s.version == 4 and typ(dst) in CHARACTER_TYPES,
             "unsupported indexed write")
        base,index=kids(dst)
        slot=self.place(p,self.expr(p,base))
        need(slot in self.children.values(), "write requires a tracked byte allocation")
        index = wrapper(index)
        increment = index["kind"] == "UnaryOperator" and index.get("opcode") == "++" and index.get("isPostfix")
        member = wrapper(only(index)) if increment else None
        if index["kind"] == "ImplicitCastExpr" and index.get("castKind") == "LValueToRValue":
            member = wrapper(only(index))
        if member is None:
            offset = self.byte_index(p,index)
        else:
            need(member["kind"] == "MemberExpr" and self.abi.canon(typ(member)) == self.abi.size,
                 "byte index must be a direct size_t metadata field")
            name = self.field(p, member)
            need(self.s.fields[name]["kind"] == "scalar" and name in p.fields,
                 "byte index requires initialized independent scalar metadata")
            old = p.fields[name]
            need(old.type == self.abi.size and old.term[0] == "constant",
                 "unresolved metadata index")
            offset = old.term[1]
        char_type = typ(dst)
        need(self.abi.canon(typ(base)) == char_type + " *", "byte store changes pointee type")
        self.checked_byte_value(p,src,char_type)
        view=self.window(offset,1,"exclusive",self.metadata[name] if member is not None else None)
        self.emit(p,f"view_bind {slot} {view} @{{loc}}",dst)
        self.emit(p,f"init_bytes {view} @{{loc}}",dst)
        self.emit(p,f"end {view} @{{loc}}",dst)
        if increment:
            # Independent parent scalar and child byte locations; RHS is a literal.
            # The full expression updates the child at the old index and the scalar
            # before the following statement. Neither store observes the other.
            need(offset < self.widths[self.abi.size][1], "metadata increment would wrap")
            updated = self.integer(offset + 1, self.abi.size)
            self.emit(p,f"write {self.root} @{{loc}}",member)
            self.emit(p,f"extent_set {self.symbol(updated)} {self.metadata[name]} @{{loc}}",member)
            p.fields[name] = updated

    def record_affine(self,p,n,role,rows,weights):
        loc = n["range"]["begin"]
        self.affine_evidence.append({"function": self.source_stack[-1], "block": p.block,
            "source_offset": loc.get("expansionLoc",loc).get("offset"), "obligation": role,
            **affine_certificate(rows, weights)})
        need(len(self.affine_evidence) <= 4096, "affine evidence budget exceeded")

    def box_evidence(self,p,n,role):
        def record(goal,*values):
            if all(v.term[0] == "constant" for v in values):
                return
            loc = n["range"]["begin"]
            self.interval_evidence.append({"function":self.source_stack[-1],"block":p.block,
                "source_offset":loc.get("expansionLoc",loc).get("offset"),"obligation":role,
                **self.scalars.box_witness(p,goal,*values)})
            need(len(self.interval_evidence)<=4096, "interval evidence budget exceeded")
        return record

    def record_scalar(self,p,n,v):
        # C evaluates the expression here even when a later guard strengthens
        # its operands or the resulting local is never used again.
        if self.typed_scalar and v.derivation and v.derivation[0] not in COMPARE.values():
            self.emit(p,f"scalar_eval {self.scalar_term(v)} @{{loc}}",n)
            fn=self.source_stack[-1]
            if fn not in self.scalar_sites:
                self.scalar_sites[fn]={item["id"]:i for i,item in enumerate(tree(body(self.abi.definition(fn))))
                                       if item.get("id")}
            self.evidence[-1]["source_preorder"]=self.scalar_sites[fn][n["id"]]
        native = getattr(self,"native_constants",{}).get(self.source_stack[-1],{}).get(n.get("id"))
        if native is not None and v.term[0] == "constant":
            need(native == v.term[1], "arithmetic result disagrees with native source expression")
        proof = self.scalars.witness(v)
        if proof and v.derivation[0] != "lit":
            loc = n["range"]["begin"]
            self.arithmetic_evidence.append({"function": self.source_stack[-1], "block": p.block,
                "source_offset": loc.get("expansionLoc",loc).get("offset"), "native_value_checked": native is not None, "postfix": proof})
            need(len(self.arithmetic_evidence) <= 4096, "arithmetic witness budget exceeded")
        return v

    def extent(self,p,count,width,attest=None,box=None):
        size = self.abi.size
        if width == 1:
            return count
        element = self.integer(width,size)
        return self.scalars.binary(p,"*",count,element,size,relational=self.open or bool(self.s.return_rooms),attest=attest,box=box)

    def arithmetic_operands(self,p,op,left,right):
        # The immediate implicit integral conversion belongs to this operator.
        # An explicit cast in the operand supplies its own source expression type.
        def before_conversion(n):
            n = wrapper(n)
            if n["kind"] == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast":
                n = only(n)
            return self.abi.canon(n["type"].get("desugaredQualType",typ(n)))
        expected = self.scalars.operand_types(op,before_conversion(left),before_conversion(right))
        a,b = self.scalar(self.expr(p,left)),self.scalar(self.expr(p,right))
        need((a.type,b.type) == expected, "source operand conversion differs from C integer conversion rules")
        return a,b

    def slot(self,kind):
        i=len(self.slots)
        self.slots.append(kind)
        need(len(self.slots)<=128,"slot budget exceeded")
        return i

    def block(self):
        i=len(self.blocks)
        need(i<4096,"path/CFG budget exceeded")
        self.blocks.append([])
        return i

    def fork(self,p):
        a,b = deepcopy(p),deepcopy(p)
        a.block,b.block = self.block(),self.block()
        return a,b

    def emit(self,p,s,n):
        loc=n.get("range",{}).get("begin",{})
        loc=loc.get("expansionLoc",loc)
        line=loc.get("line")
        if line is None and not loc.get("includedFrom") and "offset" in loc:
            line=1+bisect_right(self.newlines,loc["offset"])
        self.blocks[p.block].append(s.format(loc=line or 0))
        self.evidence.append({"function":self.source_stack[-1],"block":p.block,
                              "source_offset":loc.get("offset"),"kind":n["kind"],"effect":s})

    def record(self,p,n,check,**facts):
        loc=n.get("range",{}).get("begin",{})
        loc=loc.get("expansionLoc",loc)
        self.side_conditions.append({"function":self.source_stack[-1],"block":p.block,
                                     "source_offset":loc.get("offset"),"checked":check,**facts})

    def scalar(self,v):
        need(rank(v.type) and v.type in self.widths, "expected scalar integer")
        return v

    def integer(self,n,t):
        return self.scalars.integer(n,t)

    def place(self,p,v):
        need(v.term[0]=="place","operand requires a live tracked pointer binding")
        return v.term[1]

    def target(self,n):
        n = wrapper(n)
        need(n["kind"]=="ImplicitCastExpr" and n.get("castKind")=="FunctionToPointerDecay","indirect call")
        n=wrapper(only(n))
        need(n["kind"]=="DeclRefExpr" and binding(n) in self.abi.by_id,"unbound call")
        return self.abi.by_id[binding(n)]["name"]

    def field(self,p,n):
        need(self.producer and n.get("isArrow") and n.get("referencedMemberDecl") in self.abi.fields,
             "unmodeled or private field access")
        base=self.expr(p,only(n))
        need(self.place(p,base)==self.root,"projection of unrelated object")
        f=self.abi.fields[n["referencedMemberDecl"]]
        need(f["name"]==n.get("name") and self.abi.canon(typ(n))==self.abi.field_types[f["name"]],"field type mismatch")
        self.emit(p,f"read {self.root} @{{loc}}",n)
        return f["name"]

    def size(self,n):
        if "argType" in n:
            t=self.abi.canon(n["argType"]["qualType"])
        else:
            a=wrapper(only(n))
            need(a["kind"]=="DeclRefExpr" or (a["kind"]=="UnaryOperator" and a.get("opcode")=="*"),
                 "unsupported sizeof expression")
            t=self.abi.canon(typ(a))
        native=self.sizes[self.source_stack[-1]].get(n["id"])
        need(native and native["type"]==t and native["bytes"]>0, "missing or mismatched native sizeof type")
        if t=="struct "+self.s.record:
            need(native["definition"]==self.abi.record_id,"sizeof denotes a different record definition")
            return Value(("record_size",self.s.record),self.abi.size,("record_bytes",native["bytes"]))
        need(t in ("void *",self.abi.parent_type,"void **"),"unsupported sizeof operand")
        need(native["bytes"]==self.widths["pointer_bytes"],"native pointer size mismatch")
        return self.integer(native["bytes"],self.abi.size)

    def expr(self,p,n):
        n=wrapper(n)
        k=n["kind"]
        t=self.abi.canon(typ(n))
        if k=="IntegerLiteral":
            return self.scalars.integer(int(n["value"]),t,literal=True)
        if k=="DeclRefExpr":
            key=binding(n)
            need(key in p.values,"uninitialized, consumed, or foreign binding")
            return p.values[key]
        if k=="MemberExpr":
            name=self.field(p,n)
            if name in self.children:
                return Value(("place",self.children[name]),t)
            obligation(name in p.fields,"read before field initialization: "+name)
            if self.typed_scalar and self.role=="construct" and name in self.result_fields:
                ordinal=list(self.abi.field_types).index(name)
                self.emit(p,f"scalar_load {ordinal} {self.scalar_term(p.fields[name])} @{{loc}}",n)
            return p.fields[name]
        if k in ("CStyleCastExpr","ImplicitCastExpr"):
            kind=n.get("castKind")
            v=self.expr(p,only(n))
            if kind=="LValueToRValue" and v.term[0]=="place":
                # C evaluates the pointer value even if its new local is never
                # dereferenced. The kernel permits null and refuses a consumed
                # or uninitialized binding before the two paths rejoin.
                nxt=self.block()
                self.emit(p,f"present {self.place(p,v)} @{{loc}} {nxt} {nxt}",n)
                p.block=nxt
            if kind in ("LValueToRValue","NoOp"):
                need(t==v.type,"cast changes effective type")
                if k == "CStyleCastExpr" and rank(t):
                    return self.record_scalar(p,n,self.scalars.convert(p,v,t,explicit=True,box=self.box_evidence(p,n,"conversion")))
                return v
            if kind=="IntegralCast":
                value = self.scalars.convert(p,v,t,preserve=self.s.version==4,explicit=k=="CStyleCastExpr",box=self.box_evidence(p,n,"conversion"))
                return self.record_scalar(p,n,value)
            if kind=="NullToPointer":
                need(v.term in (("constant",0),("null",)),"invalid null conversion")
                return Value(("null",),t)
            if kind=="BitCast" and self.s.interface and v.type==self.abi.public_type:
                need(self.open and t==self.abi.parent_type and self.place(p,v)==self.root,
                     "only the verified receiver may recover its first-member origin")
                need(self.layouts[self.source_stack[-1]].get(n["id"]) ==
                     {"from":self.abi.interface_id, "to":self.abi.record_id}, "unrelated enclosing record")
                self.record(p,n,"recover_first_member_origin",record=self.s.record)
                return Value(v.term,t)
            if kind=="BitCast":
                need(v.term==("null",) or (v.term[0]=="place" and (t=="void *" or (v.type=="void *" and t=="void **" and self.place(p,v) in p.results))),"unsupported pointer reinterpretation")
                return Value(v.term,t)
            raise ValueError("unmodeled conversion: "+str(kind))
        if k=="UnaryExprOrTypeTraitExpr" and n["name"]=="sizeof":
            return self.size(n)
        if self.open and k=="UnaryOperator" and n["opcode"] in ("-","~"):
            a=self.scalar(self.expr(p,only(n)))
            return self.record_scalar(p,n,self.scalars.unary(p,n["opcode"],a,t))
        if k=="BinaryOperator" and n["opcode"] in (("+","-","*","/","<<") if self.open else ("+","*","/")):
            left,right=kids(n)
            a,b=self.arithmetic_operands(p,n["opcode"],left,right)
            def attest(rows, weights):
                self.record_affine(p,n,"representable_result",rows,weights)
            value = self.scalars.binary(p,n["opcode"],a,b,t,relational=self.open or bool(self.s.return_rooms),attest=attest,box=self.box_evidence(p,n,"representable_result"))
            if value.term[0] == "product":
                upper=self.scalars.interval(p,value)[1]
                hi=self.widths[t][1]
                self.record(p,n,"representable_product",upper_bound=min(upper,hi),
                            proof="interval" if upper<=hi else "affine_path_entailment",native_max=hi)
            return self.record_scalar(p,n,value)
        if k == "BinaryOperator" and n["opcode"] == "=":
            raise ValueError("assignment used as an expression is unsupported")
        raise ValueError("unmodeled expression: "+k)

    def isnull(self,n):
        n=wrapper(n)
        while n["kind"] in ("ImplicitCastExpr","CStyleCastExpr"):
            child=wrapper(only(n))
            if n.get("castKind")=="BitCast":
                if "*" not in typ(n) or typ(child)!="void *":
                    return False
            elif n.get("castKind")!="NullToPointer":
                return False
            n=child
        return n["kind"]=="IntegerLiteral" and n["value"]=="0"

    def condition(self,p,n):
        n=wrapper(n)
        cs=kids(n)
        if n["kind"]=="UnaryOperator" and n["opcode"]=="!":
            t,f=self.condition(p,cs[0])
            return f,t
        op=n.get("opcode")
        if op in ("&&","||"):
            yes,no=self.condition(p,cs[0])
            inputs=yes if op=="&&" else no
            ts,fs=[],[]
            for state in inputs:
                a,b=self.condition(state,cs[1])
                ts.extend(a)
                fs.extend(b)
            return (ts,no+fs) if op=="&&" else (yes+ts,fs)
        if op in ("==","!=") and ((self.isnull(cs[1]) and "*" in typ(cs[0])) or (self.isnull(cs[0]) and "*" in typ(cs[1]))):
            t,f=self.condition(p,cs[0] if self.isnull(cs[1]) else cs[1])
            return (f,t) if op=="==" else (t,f)
        if op in ("==","!=",">=","<=",">","<"):
            a,b=self.arithmetic_operands(p,op,*cs)
            self.scalars.operands(op,a,b,self.abi.canon(typ(n)))
            if a.term[0] == b.term[0] == "constant":
                self.record_scalar(p,n,self.scalars.binary(p,op,a,b,self.abi.canon(typ(n))))
            t,f=self.fork(p)
            if self.open or self.typed_scalar:
                if not self.open:
                    for x,y,rel in ((a,b,op),(b,a,SWAP[op])):
                        refine_interval(t,x,y,rel)
                        refine_interval(f,x,y,INVERSE[rel])
                refine(t,a,b,op,self.widths[a.type][0]==0)
                refine(f,a,b,INVERSE[op],self.widths[a.type][0]==0)
                def feasible(s):
                    rows = premises(s)
                    weights = contradiction(rows)
                    if weights is not None:
                        self.record_affine(s,n,"infeasible_successor",rows,weights)
                    return weights is None
                live=[s for s in (t,f) if feasible(s)]
                need(live,"inconsistent entry/branch constraints")
                for dead in (t,f):
                    if dead not in live:
                        end = "unreachable" if self.typed_scalar else "return"
                        self.blocks[dead.block]=[end]
                        self.evidence.append({"function":self.source_stack[-1],"block":dead.block,
                            "source_offset":None,"kind":"Unreachable","effect":end})
                if self.typed_scalar:
                    mask = "both" if len(live)==2 else "true" if t in live else "false"
                    self.emit(p,f"scalar_branch {COMPARE[op]} {self.scalar_term(a)} {self.scalar_term(b)} {t.block} {f.block} {mask}",n)
                else:
                    self.emit(p,"edges "+" ".join(str(s.block) for s in live),n)
                self.record(p,n,"affine_branch_feasibility",true_reachable=t in live,false_reachable=f in live,
                            true_block=t.block,false_block=f.block)
                return ([t] if t in live else []),([f] if f in live else [])
            self.emit(p,f"edges {t.block} {f.block}",n)
            for x,y,rel in ((a,b,op),(b,a,SWAP[op])):
                refine_interval(t,x,y,rel)
                refine_interval(f,x,y,INVERSE[rel])
            return [t],[f]
        if op=="=":
            dst,src=cs
            v=self.assign(p,dst,src)
        else:
            v=self.expr(p,n)
        t,f=self.fork(p)
        if v.term[0]=="place":
            slot=self.place(p,v)
            self.emit(p,f"present {slot} @{{loc}} {t.block} {f.block}",n)
            if slot in p.results:
                t.replaced.add(p.results[slot])
                t.outstanding_results.discard(slot)
                f.outstanding_results.discard(slot)
        else:
            self.scalar(v)
            need(not self.typed_scalar,"typed scalar branch requires an explicit comparison")
            self.emit(p,f"edges {t.block} {f.block}",n)
        return [t],[f]

    def alloc_call(self,n):
        n=wrapper(n)
        if n["kind"] in ("CStyleCastExpr","ImplicitCastExpr") and n.get("castKind")=="BitCast":
            inner=wrapper(only(n))
            if self.s.interface and self.open and self.abi.canon(typ(inner))==self.abi.public_type:
                return None  # The expression checker verifies the recovery conversion.
            need(typ(inner)=="void *","allocation cast must originate at a void base")
            n=inner
        return n if n["kind"]=="CallExpr" else None

    def resize_bytes(self,p,call,args,primitive,dst,key,t):
        need(self.role == "construct" and dst["kind"] == "VarDecl" and key not in p.values
             and t in BYTE_POINTERS and len(args) == 2,
             "conditional byte allocation requires a fresh local byte-pointer result")
        # Admit a pure base and a native constant size so the C argument
        # evaluations commute. The resource store decides null versus live.
        source = wrapper(args[0])
        while source["kind"] in ("ImplicitCastExpr","CStyleCastExpr") and source.get("castKind") in ("BitCast","LValueToRValue","NoOp"):
            source = wrapper(only(source))
        literal_null = self.isnull(args[0])
        need(literal_null or source["kind"] == "MemberExpr", "resize base must be null or a direct owned field")
        if literal_null:
            old = self.slot("owner")
            self.emit(p,f"set_null {old} @{{loc}}",call)
        else:
            old = self.place(p,self.expr(p,args[0]))
            need(old in self.children.values(), "resize requires a tracked allocation base")
        extent = self.expr(p,args[1])
        native = self.native_constants[self.source_stack[-1]].get(args[1]["id"])
        need(extent.type == self.abi.size and extent.term[0] == "constant" and
             0 < extent.term[1] <= self.widths[self.abi.size][1],
             "resize requires an established positive size_t request")
        if native is None:
            load = wrapper(args[1])
            need(load["kind"] == "ImplicitCastExpr" and load.get("castKind") == "LValueToRValue",
                 "unresolved resize size expression")
            member = wrapper(only(load))
            need(member["kind"] == "MemberExpr" and member["referencedMemberDecl"] in self.abi.fields
                 and self.abi.canon(typ(member)) == self.abi.size,
                 "resize size requires a direct size_t metadata field")
            name = self.abi.fields[member["referencedMemberDecl"]]["name"]
            need(name in self.metadata, "untracked resize size field")
            self.resize_sizes[p.block] = self.metadata[name]
        else:
            need(extent.term[1] == native, "resize differs from native constant request")

        result = self.slot("owner")
        follow = self.block()
        self.emit(p,f"try_resize {old} {result} {self.families[primitive['family']]} {self.symbol(extent)} "
                  f"{primitive['on_live_failure']} @{{loc}} {follow} {follow}",call)
        p.block = follow
        p.extents[result] = extent
        p.values[key] = Value(("place",result),t)
        return p.values[key]

    def replace_owned(self,p,n,args,primitive,dst,key,t,field):
        need(self.role=="mutate" and not field and t=="void *" and len(args)==2,
             "replacement requires a fresh local result in an opened mutable package")
        old=self.place(p,self.expr(p,args[0]))
        need(old in self.children.values(),"replacement base must be an owned field")
        need(old not in {self.children[name] for name in self.initialized_anchors},
             "mutable replacement needs initialized-prefix restoration")
        extent=self.expr(p,args[1])
        need(extent.type==self.abi.size,"replacement extent must be target size_t")
        element = self.element_widths[next(field for field,slot in self.children.items() if slot == old)]
        if element == 1:
            count = extent
        elif extent.term[0]=="constant":
            need(extent.term[1]%element==0,"replacement extent is a partial element")
            count=self.integer(extent.term[1]//element,self.abi.size)
            factor=self.integer(element,self.abi.size)
        else:
            need(extent.term[0]=="product","replacement needs element count times element width")
            _,count,factor=extent.term
            if factor.term!=("constant",element):
                count,factor=factor,count
            need(factor.term==("constant",element),"unexpected replacement element extent")
        def attest(rows,weights):
            self.record_affine(p,n,"positive_element_count",rows,weights)
        need(self.scalars.decide(p,self.integer(0,self.abi.size),count,True,attest=attest,box=self.box_evidence(p,n,"positive_element_count")) == Decision.ESTABLISHED,"unproved positive allocation size; zero-size replacement unsupported")
        need(key not in p.values or p.values[key].term==("null",),"replacement result might overwrite an owner")
        dest=self.slot("owner")
        nextblock=self.block()
        family=self.families[primitive["family"]]
        byte_operand = f" {self.scalar_term(extent)}" if self.typed_scalar else ""
        self.emit(p,f"try_replace {old} {dest} {family} {self.symbol(count)}{byte_operand} @{{loc}} {nextblock} {nextblock}",n)
        p.block=nextblock
        p.extents[dest]=extent
        p.results[dest]=old
        p.outstanding_results.add(dest)
        p.values[key]=Value(("place",dest),t)
        self.record(p,n,"positive_representable_replacement",element_bytes=factor.term[1])
        return p.values[key]

    def method_call(self,p,n,args):
        need(not self.producer and len(args)==2,"mutable contract requires a public exclusive receiver")
        values=self.arguments(p,args,[self.abi.public_type,self.abi.size])
        owner=self.place(p,values[0])
        loan=self.slot("loan")
        self.emit(p,f"exclusive {owner} {loan} @{{loc}}",n)
        self.emit(p,f"end {loan} @{{loc}}",n)
        self.calls.add(self.s.roles["mutate"])
        # The public status has no ownership effect on either branch.
        token=("parameter",("call",n["id"]))
        p.bounds[token]=(-1,0)
        return Value(token,"int")

    def check_assignment_binding(self,dst):
        if dst["kind"] != "DeclRefExpr":
            return
        name = self.source_stack[-1]
        if name not in self.local_bindings:
            function = self.abi.definition(name)
            self.local_bindings[name] = {node["id"] for node in tree(function)
                if node.get("kind") in ("ParmVarDecl", "VarDecl") and not node.get("storageClass")
                and not node.get("tls")}
        need(binding(dst) in self.local_bindings[name], "assignment outside automatic function bindings")

    def assign(self,p,dst,src):
        if dst["kind"] == "ArraySubscriptExpr":
            if self.typed_scalar:
                self.symbolic_byte(p,dst,src)
            else:
                self.initialize_byte(p,dst,src)
            return
        self.check_assignment_binding(dst)
        k=dst["kind"]
        need(k in ("VarDecl","DeclRefExpr","MemberExpr"),"unsupported assignment target")
        key=dst["id"] if k=="VarDecl" else binding(dst) if k=="DeclRefExpr" else self.field(p,dst)
        field=k=="MemberExpr"
        if self.role == "mutate" and field:
            need(key not in self.initialized_anchors and key not in self.initialized_anchors.values(),
                 "mutable field update needs initialized-prefix restoration")
        t=self.abi.canon(typ(dst))
        need(t==self.abi.canon(typ(src)),"unsupported assignment conversion")
        call=self.alloc_call(src)
        if call is not None:
            callee,*args=kids(call)
            name=self.target(callee)
            primitive=self.s.primitives.get(name)
            if primitive and primitive["effect"]=="resize_nullable_positive":
                self.calls.add(name)
                return self.resize_bytes(p,call,args,primitive,dst,key,t)
            if primitive and primitive["effect"]=="replace_positive":
                self.calls.add(name)
                return self.replace_owned(p,call,args,primitive,dst,key,t,field)
            if name==self.s.roles.get("mutate"):
                need(not field and t=="int","status requires integer destination")
                p.values[key]=self.method_call(p,call,args)
                return p.values[key]
            create=self.s.roles["construct"]
            if primitive is None:
                need(not self.producer and name==create and t==self.abi.public_type and not field,"unmodeled result call")
                self.arguments(p,args,[self.abi.signature_type(t) for t in self.s.functions[create]["parameters"]])
                family=self.s.family
                extent=None
            else:
                need(not self.open,"opening a new allocation is outside the positive-size replacement method")
                need(self.producer and primitive["effect"]=="allocate_nullable" and len(args)==1,"unknown allocation effect")
                family=primitive["family"]
                extent=self.expr(p,args[0])
                need(extent.type==self.abi.size,"allocation extent must have size_t type")
            if field:
                need(key in self.children,"allocation into a nonowning field")
                slot=self.children[key]
            elif t==(self.abi.parent_type if self.producer else self.abi.public_type):
                slot=self.root
                if self.producer:
                    need(extent.term==("record_size",self.s.record),"cannot establish the required enclosing allocation extent")
                    self.record(p,call,"allocation_has_complete_record_extent",record=self.s.record)
            else:
                need(self.producer and (t=="void **" or
                     (self.s.version==4 and t in BYTE_POINTERS)), "unrecognized allocation result")
                slot=self.bindings.setdefault(key,len(self.slots))
                if slot==len(self.slots):
                    self.slot("owner")
            if not field and key in p.values and p.values[key].term[0]=="place":
                need(p.values[key].term==("place",slot),"pointer rebind could lose a live allocation")
            # A permission slot cannot acquire a second allocation epoch on the
            # same C path while an older C spelling could still refer to it.
            need(slot not in p.allocated, "multiple allocation epochs for one place unsupported")
            p.allocated.add(slot)
            if slot == self.root and self.s.version == 4:
                p.fields.clear()
            nextblock=self.block()
            if self.typed_scalar:
                policy=primitive.get("size_policy","zero_allowed")
                if policy == "positive":
                    need(extent.term[0]=="record_size" or self.scalars.decide(
                        p,self.integer(0,self.abi.size),extent,True)==Decision.ESTABLISHED,
                        "positive creation size is unestablished")
                self.emit(p,f"try_alloc_with {slot} {self.families[family]} {self.scalar_term(extent)} {policy} @{{loc}} {nextblock} {nextblock}",call)
            elif self.s.version == 4 and slot != self.root:
                need(extent.term[0] == "constant" and 0 < extent.term[1] <= self.widths[self.abi.size][1],
                     "sized allocation requires a positive representable constant")
                self.emit(p,f"try_alloc_sized {slot} {self.families[family]} {self.symbol(extent)} @{{loc}} {nextblock} {nextblock}",call)
            else:
                self.emit(p,f"try_alloc_with {slot} {self.families[family]} @{{loc}} {nextblock} {nextblock}",call)
            p.block=nextblock
            v=Value(("place",slot),t)
            if extent is not None:
                p.extents[slot]=extent
            self.calls.add(name)
        else:
            v=self.expr(p,src)
            if v.term[0]=="place":
                srcslot=self.place(p,v)
                if field:
                    need(key in self.children and srcslot!=self.root,"incompatible projected owner")
                    dstslot=self.children[key]
                    self.emit(p,f"move {srcslot} {dstslot} @{{loc}}",dst)
                    p.extents[dstslot]=p.extents[srcslot]
                    v=Value(("place",dstslot),t)
                else:
                    # A second local spelling points to the same tracked place.
                    # No operation can use the earlier name as a permission.
                    need(key not in p.values,"unsupported pointer overwrite")
                r=wrapper(src)
                while r["kind"] in ("CStyleCastExpr","ImplicitCastExpr") and r.get("castKind") in ("LValueToRValue","BitCast"):
                    r=wrapper(only(r))
                need(r["kind"]=="DeclRefExpr","pointer transfer requires a named local")
                p.values.pop(binding(r),None)
            elif self.s.version == 4 and field and key in self.children and v.term == ("null",):
                need(self.isnull(src), "only a constant null initializes an empty byte field")
                self.emit(p,f"set_null {self.children[key]} @{{loc}}",dst)
            elif t in (self.abi.parent_type,"void **"):
                raise ValueError("unmodeled pointer assignment")
        if field:
            if key not in self.children:
                self.emit(p,f"write {self.root} @{{loc}}",dst)
            if self.typed_scalar and self.role=="construct" and key in self.result_fields:
                ordinal=list(self.abi.field_types).index(key)
                self.emit(p,f"scalar_store {ordinal} {self.scalar_term(v)} @{{loc}}",dst)
            if key in self.metadata:
                self.emit(p,f"extent_set {self.symbol(v)} {self.metadata[key]} @{{loc}}",dst)
            p.fields[key]=v
        else:
            p.values[key]=v
        return v

    def arguments(self,p,args,signature):
        need(len(args)==len(signature),"wrong number of arguments")
        values=[self.expr(p,arg) for arg in args]
        need([v.type for v in values]==list(signature),"argument types disagree with contract")
        return values

    def statement_call(self,p,n):
        callee,*args=kids(n)
        name=self.target(callee)
        primitive=self.s.primitives.get(name)
        if name==self.s.roles.get("mutate"):
            self.method_call(p,n,args)
            return [p]
        if primitive or name==self.s.roles["consume"]:
            if primitive:
                need(self.producer and primitive["effect"]=="release","primitive cannot discharge sealed client package")
                family=primitive["family"]
                need(self.role!="mutate","separate raw release in a replacement-only method")
            else:
                need(not self.producer,"consumer cannot discharge an open package")
                family=self.s.family
            need(len(args)==1,"invalid discharge arguments")
            slot=self.place(p,self.expr(p,args[0]))
            self.emit(p,f"destroy_with {slot} {self.families[family]} @{{loc}}",n)
            if self.s.version == 4 and slot == self.root:
                p.fields.clear()
            self.calls.add(name)
            return [p]
        # Defined static void helpers are elaborated with actual bindings. No
        # summary is imported from an unverified declaration or call spelling.
        f=self.abi.definition(name)
        need(self.producer and f.get("storageClass")=="static" and typ(f).startswith("void (")
             and name not in self.active_helpers and len(self.active_helpers)<8,"unmodeled helper call")
        need(all(c["kind"] in ("ParmVarDecl","CompoundStmt") for c in kids(f)),"unmodeled helper declaration")
        ps=params(f)
        vs=self.arguments(p,args,[self.abi.canon(typ(x)) for x in ps])
        self.expanded.add(name)
        self.active_helpers.add(name)
        self.source_stack.append(name)
        saved=p.values.copy()
        p.values={x["id"]:v for x,v in zip(ps,vs)}
        states=self.statement([p],body(f))
        for st in states:
            st.values=saved.copy()
        self.source_stack.pop()
        self.active_helpers.remove(name)
        return states

    def exported(self,p,n):
        for name,f in self.s.fields.items():
            if f["kind"]=="first_member":
                continue  # Opaque integer storage carries no owning permission.
            obligation(name in p.fields,"export with uninitialized field "+name)
            value=p.fields[name]
            if f["kind"]=="scalar" and "equals" in f:
                need(value.term[0] == "constant", "unsupported symbolic scalar postcondition: "+name)
                obligation(value.term==("constant",f["equals"]),"scalar field postcondition: "+name)
            elif f["kind"]=="callback":
                obligation(value.term==("callback",f["from_parameter"]),"callback source mismatch: "+name)
            elif f["kind"]=="owned_bytes":
                count=p.fields.get(f["count"])
                obligation(count is not None and count.term == ("constant", f["extent"]),
                           "stored capacity differs from promised byte extent")
            elif f["kind"]=="owned_array":
                slot=self.children[name]
                obligation(slot in p.extents and f["count"] in p.fields,"missing owned field extent")
                count=p.fields[f["count"]]
                def attest(rows,weights):
                    self.record_affine(p,n,"allocation_extent_matches_field",rows,weights)
                box = self.box_evidence(p,n,"allocation_extent_matches_field")
                expected = self.extent(p,count,self.element_widths[name],attest=attest,box=box)
                extent = p.extents[slot]
                need(self.scalars.equal(p,extent,expected,attest=attest,box=box) == Decision.ESTABLISHED,
                     "cannot establish allocation byte extent equals stored element count times element size: "+name)
            self.record(p,n,"export_field_obligation",member=name,required=f)
        self.emit(p,f"export_aggregate {self.root} @{{loc}}",n)

    def statement(self,states,n):
        if not states:
            return []
        k=n["kind"]
        cs=kids(n)
        self.visits+=1
        need(self.visits<=8192, "statement budget exceeded")
        if k=="CompoundStmt":
            for child in cs:
                need(states,"unsupported unreachable statement after termination")
                states=self.statement(states,child)
            return states
        out=[]
        for p in states:
            if k=="ForStmt":
                need(self.role=="consume" and len(cs)==5 and not cs[1] and cs[0] and cs[2] and cs[3],
                     "only a proved zero-iteration resource loop is admitted")
                native=self.branches[self.source_stack[-1]].get(n["id"])
                need(native==[cs[i]["id"] for i in (0,2,3,4)],"native loop control differs from AST")
                initialized=self.statement([p],cs[0])
                need(len(initialized)==1,"unsupported loop initializer")
                yes,no=self.condition(initialized[0],cs[2])
                need(not yes and no,"loop body reachable; element callback/discharge invariant unestablished")
                self.record(no[0],n,"loop_condition_false_at_entry",omitted=["increment","body"])
                out+=no
                continue
            if k=="IfStmt":
                need(len(cs) in (2,3) and not n.get("hasInit"),"unsupported condition or branch")
                native=self.branches[self.source_stack[-1]].get(n["id"])
                need(native==[cs[0]["id"],cs[1]["id"],cs[2]["id"] if len(cs)==3 else None],
                     "native conditional edges disagree with serialized AST")
                t,f=self.condition(p,cs[0])
                out+=self.statement(t,cs[1])
                out+=self.statement(f,cs[2]) if len(cs)==3 else f
                continue
            if k=="ReturnStmt":
                need(not self.active_helpers,"early void helper return unsupported")
                if self.role=="mutate":
                    need(len(cs)==1,"method must return an explicit status")
                    value=wrapper(cs[0])
                    if value["kind"]=="CallExpr":
                        callee,*args=kids(value)
                        name=self.target(callee)
                        f=self.abi.definition(name)
                        need(f.get("storageClass")=="static" and typ(f).startswith("int (")
                             and not f.get("variadic") and name not in self.source_stack
                             and len(self.source_stack)<8,"unknown tail-call effects")
                        ps=params(f)
                        vs=self.arguments(p,args,[self.abi.canon(typ(x)) for x in ps])
                        self.expanded.add(name)
                        self.source_stack.append(name)
                        p.values={x["id"]:v for x,v in zip(ps,vs)}
                        need(not self.statement([p],body(f)),"helper can fall through without established status")
                        self.source_stack.pop()
                    else:
                        ret=self.expr(p,value)
                        need(ret.type=="int" and ret.term in (("constant",0),("constant",-1)),"unsupported exit status")
                        if ret.term==("constant",-1):
                            need(not p.outstanding_results,"failure leaves replacement lifetime outcome unknown")
                            obligation(not p.replaced,"failure invalidates the original backing lifetime")
                            self.record(p,n,"error_preserves_entry_lifetimes_and_extents")
                            for name in self.metadata:
                                need(p.fields[name].term==("entry",name),"failure modified previous storage extent")
                        self.exported(p,n)
                        self.emit(p,"return",n)
                    continue
                if self.role=="consume":
                    need(not cs,"unexpected destructor return value")
                elif self.producer:
                    need(len(cs)==1,"missing aggregate result")
                    if self.isnull(cs[0]):
                        self.emit(p,"export_null @{loc}",n)
                    else:
                        value=wrapper(cs[0])
                        if self.s.interface:
                            need(value["kind"]=="UnaryOperator" and value.get("opcode")=="&" and
                                 self.abi.canon(typ(value))==self.abi.public_type, "expected address of declared interface")
                            member=wrapper(only(value))
                            need(member["kind"]=="MemberExpr" and
                                 self.s.fields[self.field(p,member)]["kind"]=="first_member",
                                 "wrong public interface projection")
                            need(self.layouts[self.source_stack[-1]].get(member["id"]) ==
                                 {"parent":self.abi.record_id, "field":member["referencedMemberDecl"],
                                  "embedded":self.abi.interface_id, "bit_offset":0}, "unestablished interface layout")
                            self.record(p,value,"transfer_first_member_with_package",record=self.s.record)
                            v=Value(("place",self.root),self.abi.parent_type)
                        else:
                            v=self.expr(p,cs[0])
                        obligation(v.type==self.abi.parent_type and self.place(p,v)==self.root,"export of unrelated resource")
                        self.exported(p,n)
                else:
                    need(not cs,"unexpected client return value")
                self.emit(p,"return",n)
                continue
            if k=="CallExpr":
                out+=self.statement_call(p,n)
                continue
            if k=="DeclStmt":
                for var in cs:
                    need(var["kind"]=="VarDecl" and not var.get("storageClass") and not var.get("tls")
                         and (self.abi.canon(typ(var)) in (self.abi.parent_type,self.abi.public_type,"void **",self.abi.size,"int","callback","void *")
                              or (self.s.version==4 and self.abi.canon(typ(var)) in BYTE_POINTERS)),
                         "unsupported local declaration")
                    vs=kids(var)
                    if vs:
                        need(len(vs)==1,"unsupported initializer")
                        self.assign(p,var,vs[0])
            elif k=="BinaryOperator" and n["opcode"]=="=":
                self.assign(p,*cs)
            elif k=="CStyleCastExpr" and n.get("castKind")=="ToVoid":
                operand = wrapper(only(n))
                if self.typed_scalar and operand.get("castKind") == "LValueToRValue" and wrapper(only(operand))["kind"] == "ArraySubscriptExpr":
                    self.symbolic_byte(p,wrapper(only(operand)))
                    out.append(p)
                    continue
                v=self.expr(p,operand)
                if v.term[0]=="place":
                    self.emit(p,f"read {self.place(p,v)} @{{loc}}",n)
            elif k!="NullStmt":
                raise ValueError("unmodeled statement: "+k)
            out.append(p)
        return out

    def lower(self):
        p=PathState(0)
        for i,arg in enumerate(params(self.abi.entry)):
            t=self.abi.canon(typ(arg))
            if t==self.abi.public_type and self.open:
                v=Value(("place",self.root),t)
            elif t=="callback":
                v=Value(("callback",i),t)
            else:
                v=Value(("parameter",i),t)
                p.bounds[v.term]=self.widths[t]
            p.values[arg["id"]]=v
        if self.open:
            for name,f in self.s.fields.items():
                k=f["kind"]
                if k=="first_member":
                    continue
                if k in ("owned_array","owned_bytes"):
                    v=Value(("place",self.children[name]),self.abi.field_types[name])
                elif k=="size" and self.s.version == 4:
                    v=Value(("entry",name),self.abi.size)
                    p.bounds[v.term]=self.widths[self.abi.size]
                elif k=="size":
                    v=Value(("entry",name),self.abi.size)
                    high=self.widths[self.abi.size][1]
                    if name in self.metadata:
                        high//=next(self.element_widths[owner] for owner in self.children if self.s.fields[owner]["count"] == name)
                    p.bounds[v.term]=(0,high)
                elif k=="scalar" and "equals" not in f:
                    if self.typed_scalar and name in self.initialized_anchors.values():
                        v = Value(("opaque_metadata",name),self.abi.size)
                    else:
                        continue
                elif k=="callback":
                    v=Value(("callback",f["from_parameter"]),"callback")
                else:
                    v=self.integer(f["equals"],self.abi.size)
                    if self.typed_scalar:
                        ordinal = list(self.abi.field_types).index(name)
                        v=Value(v.term,v.type,("invariant",ordinal))
                        self.scalar_term(v)
                p.fields[name]=v
            for name,slot in self.children.items():
                if self.s.version != 4:
                    p.extents[slot]=self.extent(p,p.fields[self.s.fields[name]["count"]],self.element_widths[name],
                        box=self.box_evidence(p,self.abi.entry,"entry_resource_extent"))
        states=self.statement([p],body(self.abi.entry))
        for st in states:
            need(not self.producer or self.role=="consume","missing return on resource method path")
            self.emit(st,"return",self.abi.entry)
        rows=["crust-ir 1"]
        if self.producer:
            header={"construct":"aggregate_result","mutate":"aggregate_mut","consume":"aggregate_drop"}[self.role]
            rows.append(header+" "+" ".join(map(str,[self.root,self.families[self.s.family],*self.children.values()])))
            if self.s.interface:
                field = next(name for name,desc in self.s.fields.items() if desc["kind"]=="first_member")
                rows.append(f"first_member {self.s.record} {field} {self.s.interface} 0")
            for name,child in self.children.items():
                count=self.s.fields[name]["count"]
                if self.s.version == 4 and not self.open:
                    f=self.s.fields[name]
                    token=self.symbol(self.integer(f["extent"],self.abi.size))
                    rows.append(f"prefix_result {child} {token} {f['initialized_prefix']}")
                    if "initialized_through" in f:
                        rows.append(f"initialized_through {child} {self.metadata[f['initialized_through']]}")
                    rows.append(f"extent_relation {child} {self.metadata[count]} {token}")
                elif self.open and self.s.version != 4:
                    token=self.symbol(Value(("entry",count),self.abi.size))
                    rows.append(f"extent_relation {child} {self.metadata[count]} {token}")
        if self.s.version == 4:
            if self.role == "construct":
                for name, desc in self.s.fields.items():
                    if desc["kind"] == "scalar" and "equals" in desc:
                        key = self.symbol(self.integer(desc["equals"], self.abi.size))
                        rows.append(f"metadata_result {self.metadata[name]} {key}")
            rows.append(f"size_bits {self.widths[self.abi.size][1].bit_length()}")
            rows.extend(f"extent_literal {slot} {v.term[1]}" for v,slot in self.symbols.items())
            rows.extend(f"resize_size {pc} {slot}" for pc,slot in self.resize_sizes.items())
            for (off,n,mode,index),slot in self.windows.items():
                rows.append(f"view_range {slot} {off} {n} {mode}")
                if index is not None:
                    rows.append(f"view_index {slot} {index}")
        if self.typed_scalar:
            rows.extend(self.scalar_headers())
        rows.extend(f"slot {i} {k}" for i,k in enumerate(self.slots))
        for i,block in enumerate(self.blocks):
            rows.append(f"block {i}")
            rows.extend(block)
        return "\n".join(rows)+"\n"
