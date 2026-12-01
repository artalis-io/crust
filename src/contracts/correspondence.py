"""Cross-check source call sites and the serialized graph after lowering."""
import re
from collections import Counter, defaultdict

from abi import CHARACTER_TYPES
from schema import need
from continuation import mandatory_calls
from reaching import constructor_origins
from evaluation import check_schedule


def check(graph, rows, ast, selected, call_effects, constructor_metadata=None, *, plain_char_unsigned=False):
    expected = {}
    observed = {}
    comparisons = defaultdict(list)
    byte_operands = {}
    byte_accesses = {}
    observed_accesses = set()
    child_places = {}
    create_policies = {}
    bound_defs = {}
    checked_field_writes = set()
    required_field_writes = set()
    alloc_targets = {}
    alloc_places = {}
    private_temps = {}
    aggregate_rows=[r.split() for r in graph.splitlines() if r.startswith("aggregate_result ")]
    aggregate=aggregate_rows[0] if aggregate_rows else []
    result_stores={}
    observed_result_stores=set()
    result_loads={}
    observed_result_loads=set()
    result_fields={int(w[2]) if w[0] in ("scalar_result","scalar_room","scalar_initialized") else int(w[1])
                   for line in graph.splitlines() if (w:=line.split())[0] in ("scalar_result","scalar_value","scalar_room","scalar_initialized")}
    creation_graph = any(line.startswith("aggregate_result ") for line in graph.splitlines())
    native_sizes = {}
    for desc in call_effects.values():
        if desc[0]=="try_alloc_with" and len(desc)==6:
            native_sizes=desc[2]
            child_places.update(desc[4])
    numeric_nodes = {}
    observed_evals = set()
    observed_comparisons = set()
    helper_calls = set()
    parameter_ordinals = {}
    assigned_parameters = set()
    entry_extent = {int(w[2]):int(w[3]) for line in graph.splitlines() if (w:=line.split())[0]=="extent_relation"}
    extent_terms = {int(w[1]):int(w[2]) for line in graph.splitlines() if (w:=line.split())[0]=="scalar_extent"}
    terms = {int(w[1]):w[2:] for line in graph.splitlines() if (w:=line.split())[0]=="scalar_term"}
    profile = next((w for line in graph.splitlines() if (w:=line.split())[0]=="scalar_target"),None)
    invariant_ordinals={int(t[2]) for t in terms.values() if t[1]=="invariant"}
    assigned_fields=set()
    field_ordinals = {}
    if profile:
        for record in ast["inner"]:
            if record["kind"]=="RecordDecl":
                fields=(f for f in record.get("inner",[]) if f["kind"]=="FieldDecl")
                field_ordinals.update((f["id"],i) for i,f in enumerate(fields))
    typedefs={n["id"]:n["type"] for n in ast["inner"] if n.get("kind")=="TypedefDecl"}
    def scalar_type(node):
        desc=node["type"]
        alias=typedefs.get(desc.get("typeAliasDeclId"),{})
        name=desc.get("desugaredQualType",alias.get("desugaredQualType",alias.get("qualType",desc["qualType"])))
        parts=name.split()
        name=" ".join(v for v in parts if v not in ("const","volatile","restrict","signed","unsigned"))
        ranks={"char":1,"short":2,"int":3,"long":4,"long long":5}
        rank=ranks.get(name)
        return ("u" if "unsigned" in parts or name == "char" and "signed" not in parts and plain_char_unsigned else "s")+profile[rank]+"r"+str(rank) if rank else None
    checked = Counter()
    extent_writes = {}
    observed_extent_writes = set()
    metadata = dict(constructor_metadata or {})
    for effect in call_effects.values():
        if len(effect)==4 and effect[0]=="try_replace":
            metadata.update(effect[3])

    def site(fn,node):
        loc=node["range"]["begin"]
        return fn,loc.get("expansionLoc",loc)["offset"]

    resize_fields = {}
    for desc in call_effects.values():
        if desc[0] == "try_resize":
            resize_fields.update(desc[2])
    null_writes = {}
    observed_null_writes = set()

    def literal_null(node):
        while node["kind"] in ("ParenExpr","ImplicitCastExpr","CStyleCastExpr"):
            if node["kind"] != "ParenExpr" and node.get("castKind") not in ("NullToPointer","BitCast"):
                return False
            node, = node["inner"]
        return node["kind"] == "IntegerLiteral" and node.get("value") == "0"

    def pointer_operand(node):
        while node.get("kind") in ("ImplicitCastExpr","CStyleCastExpr","ParenExpr"):
            if node["kind"]!="ParenExpr":
                need(node.get("castKind") in ("BitCast","LValueToRValue","NoOp"), "unknown backing pointer conversion")
            children=node.get("inner",[])
            need(len(children)==1,"ambiguous backing pointer")
            node=children[0]
        return node
    # A direct read of package count metadata denotes its entry value only
    # until a reachable predecessor can have written that metadata cell.
    writes_before = {}
    if profile:
        instructions = defaultdict(list)
        for row in rows:
            instructions[row["block"]].append(row["effect"].split())
        work = [0]
        writes_before[0] = set()
        while work:
            block = work.pop()
            ins = instructions[block]
            changed = writes_before[block] | {int(w[2]) for w in ins if w[0]=="extent_set"}
            last=ins[-1]
            if last[0]=="scalar_branch":
                yes,no=map(int,last[4:6])
                successors={"both":[yes,no],"true":[yes],"false":[no]}[last[6]]
            elif last[0] in ("present","try_replace","try_alloc_sized","try_alloc_with","try_alloc"):
                successors=map(int,last[-2:])
            elif last[0]=="edges":
                successors=map(int,last[1:])
            else:
                need(last[0]=="return","unmodeled scalar dataflow terminator")
                successors=[]
            for successor in successors:
                if successor not in writes_before or not changed.issubset(writes_before[successor]):
                    writes_before.setdefault(successor,set()).update(changed)
                    work.append(successor)
    pending_terms=set()
    def source_term(fn,node,ident,changed):
        key=(fn,node.get("id"),ident)
        need(key not in pending_terms and len(pending_terms)<128,"cyclic or excessive source value substitution")
        pending_terms.add(key)
        try:
            compare_term(fn,node,ident,changed)
        finally:
            pending_terms.remove(key)

    def compare_term(fn,node,ident,changed):
        # Locals/helper parameters require path-sensitive substitution. Leave
        # that case in the correspondence boundary, even if the spelling fits.
        need(ident in terms,"missing typed scalar operand")
        ty,op,*args=terms[ident]
        need(scalar_type(node)==ty,"source integer type differs from scalar operand")
        checked["typed_operand_uses"]+=1
        k=node["kind"]
        children=node.get("inner",[])
        if k=="ParenExpr" or k=="ImplicitCastExpr" and node.get("castKind") in ("LValueToRValue","NoOp"):
            source_term(fn,children[0],ident,changed)
        elif k in ("CStyleCastExpr","ImplicitCastExpr"):
            need(op=="cast" and len(args)==1,"source integer conversion differs from scalar term")
            checked["conversions"]+=1
            source_term(fn,children[0],int(args[0]),changed)
        elif k=="IntegerLiteral":
            need(op=="lit" and args==[str(int(node["value"]))],"source literal differs from scalar term")
            checked["literals"]+=1
        elif k in ("BinaryOperator","UnaryOperator"):
            source_op={"+":"add","-":"sub" if len(children)==2 else "neg","*":"mul","/":"div","%":"rem",
                       "<<":"shl",">>":"shr","~":"inv"}.get(node.get("opcode"))
            need(op==source_op and len(args)==len(children),"source operator differs from scalar term")
            checked["operators"]+=1
            for child,arg in zip(children,args):
                source_term(fn,child,int(arg),changed)
        elif k=="UnaryExprOrTypeTraitExpr":
            captured=native_sizes.get(fn,{}).get(node.get("id"),{})
            byte_count=str(captured["bytes"]) if captured else profile[7]
            need(node.get("name")=="sizeof" and op=="lit" and args==[byte_count],
                 "source sizeof differs from scalar term")
            checked["native_sizes"]+=1
        elif (fn,node.get("id")) in bound_defs:
            origin,rhs=bound_defs[(fn,node["id"])]
            source_term(origin,rhs,ident,changed)
            checked["reaching_definitions"]+=1
        elif k=="DeclRefExpr" and fn not in helper_calls and node["referencedDecl"]["id"] in parameter_ordinals and node["referencedDecl"]["id"] not in assigned_parameters:
            need(op=="param" and args==[str(parameter_ordinals[node["referencedDecl"]["id"]])],
                 "source parameter differs from scalar term")
            checked["entry_parameters"]+=1
        elif k=="MemberExpr" and node.get("referencedMemberDecl") in metadata:
            slot=metadata[node["referencedMemberDecl"]]
            # Do not infer the original field value after an update. This
            # profile refuses subsequent scalar reads requiring a new SSA value.
            need(slot not in changed,"scalar field may have changed since package entry")
            need(ident==extent_terms.get(entry_extent.get(slot)) and op=="field",
                 "source extent metadata differs from scalar field term")
            checked["metadata_bindings"]+=1
        elif k=="MemberExpr" and field_ordinals.get(node.get("referencedMemberDecl")) in invariant_ordinals:
            member=node["referencedMemberDecl"]
            need(member not in assigned_fields,"read of possibly updated scalar invariant field")
            need(op=="invariant" and field_ordinals[member]==int(args[0]),
                 "source field differs from scalar invariant")
            checked["invariant_fields"]+=1
        elif k=="MemberExpr" and op=="field":
            need(metadata.get(node.get("referencedMemberDecl"))==int(args[0]),
                 "source field differs from scalar term")
            checked["field_slots"]+=1
        else:
            need(k in ("MemberExpr","DeclRefExpr"),"unsupported scalar source operand")
            need(not creation_graph, "unresolved scalar value in typed constructor")
            checked["substituted_leaves_outside_check"]+=1

    for fn in ast["inner"]:
        name = fn.get("name")
        if fn["kind"] != "FunctionDecl" or name not in selected:
            continue
        if profile:
            roots=[n for n in fn.get("inner",[]) if n.get("kind")=="CompoundStmt"]
            todo=[(n,True) for n in roots]
            ordinal=0
            while todo:
                node,evaluated=todo.pop()
                kind=node.get("kind")
                cast=node.get("castKind")
                type_info=node.get("type",{})
                spelling=type_info.get("desugaredQualType",type_info.get("qualType",""))
                if evaluated and creation_graph and kind=="ImplicitCastExpr" and cast=="LValueToRValue":
                    child=node["inner"][0]
                    while child.get("kind")=="ParenExpr":
                        child=child["inner"][0]
                    field_ordinal=field_ordinals.get(child.get("referencedMemberDecl"))
                    if child.get("kind")=="MemberExpr" and field_ordinal in result_fields and scalar_type(child):
                        key=site(name,child)
                        need(key not in result_loads,"colliding result field read sites")
                        result_loads[key]=(field_ordinal,child)
                if evaluated and ((kind=="CStyleCastExpr" and cast=="NoOp" and "*" not in spelling) or
                    (kind in ("CStyleCastExpr","ImplicitCastExpr") and cast=="IntegralCast") or
                    (kind=="BinaryOperator" and node.get("opcode") in ("+","-","*","/","%","<<",">>")) or
                    (kind=="UnaryOperator" and node.get("opcode") in ("-","~"))):
                    numeric_nodes[(name,ordinal)]=node
                children=[n for n in node.get("inner",[]) if n.get("kind")!="FullComment"]
                # This source profile admits only independently denied loop
                # entries. sizeof operands are unevaluated and VLA is refused.
                todo.extend((child,evaluated and kind!="UnaryExprOrTypeTraitExpr" and
                             not(kind=="ForStmt" and i>2)) for i,child in reversed(list(enumerate(children))))
                ordinal+=1
        parameter_ordinals.update((p["id"],i) for i,p in enumerate(
            child for child in fn.get("inner",[]) if child.get("kind")=="ParmVarDecl"))
        stack = [n for n in fn.get("inner", []) if n.get("kind") == "CompoundStmt"]
        while stack:
            node = stack.pop()
            children = node.get("inner", [])
            stack.extend(children)
            if profile and creation_graph and children:
                lhs,rhs=(node,children[0]) if node["kind"]=="VarDecl" else (
                    children if node["kind"]=="BinaryOperator" and node.get("opcode")=="=" else (None,None))
                if lhs is not None:
                    while rhs["kind"] in ("ParenExpr","ImplicitCastExpr","CStyleCastExpr") and len(rhs.get("inner",[]))==1:
                        rhs=rhs["inner"][0]
                    if rhs["kind"]=="CallExpr":
                        alloc_targets[(name,rhs["id"])]=lhs
            if profile and creation_graph and children:
                lhs = children[0]
                is_write = node["kind"] == "BinaryOperator" and node.get("opcode") == "="
                is_read = node["kind"] == "ImplicitCastExpr" and node.get("castKind") == "LValueToRValue"
                if (is_read or is_write) and lhs["kind"] == "ArraySubscriptExpr":
                    base,index = lhs["inner"]
                    member = pointer_operand(base)
                    owner = child_places.get(member.get("referencedMemberDecl"))
                    need(member["kind"] == "MemberExpr" and owner is not None and
                         lhs["type"]["qualType"] in CHARACTER_TYPES and
                         base["type"]["qualType"] == lhs["type"]["qualType"]+" *",
                         "symbolic byte source lacks direct character owner")
                    key = site(name,lhs)
                    need(key not in byte_accesses, "ambiguous symbolic byte access site")
                    op = "scalar_byte_write" if is_write else "scalar_byte_read"
                    byte_accesses[key] = (op,owner,index,children[1:] if is_write else [])
            cmp = {"<":"lt","<=":"le",">":"gt",">=":"ge","==":"eq","!=":"ne"}.get(node.get("opcode"))
            scalar_operands = all("*" not in child.get("type",{}).get("desugaredQualType",
                                  child.get("type",{}).get("qualType","")) for child in children)
            if profile and creation_graph and node.get("kind")=="BinaryOperator" and node.get("opcode")=="=":
                lhs=children[0]
                if lhs["kind"]=="MemberExpr" and scalar_type(lhs) is not None:
                    key=site(name,lhs)
                    required_field_writes.add(key)
                    ordinal=field_ordinals[lhs["referencedMemberDecl"]]
                    if ordinal in result_fields:
                        need(key not in result_stores,"colliding result field write sites")
                        result_stores[key]=(ordinal,children[1])
            if profile and node.get("kind")=="BinaryOperator" and cmp and scalar_operands:
                comparisons[site(name,node)].append((cmp,children))
            if node.get("kind")=="BinaryOperator" and node.get("opcode")=="=":
                left=children[0]
                written=left.get("referencedDecl",{})
                if written.get("kind")=="ParmVarDecl":
                    assigned_parameters.add(written["id"])
                field=left.get("referencedMemberDecl")
                if field:
                    assigned_fields.add(field)
                if field in resize_fields and literal_null(children[1]):
                    null_writes[site(name,left)] = resize_fields[field]
                if field in metadata:
                    key=site(name,left)
                    need(key not in extent_writes,"ambiguous metadata write")
                    extent_writes[key]=metadata[field]
            if node.get("kind") == "UnaryOperator" and node.get("opcode") == "++" and node.get("isPostfix"):
                left, = children
                while left["kind"] == "ParenExpr":
                    left, = left["inner"]
                field = left.get("referencedMemberDecl")
                if field in metadata:
                    key = site(name,left)
                    need(key not in extent_writes,"ambiguous metadata increment")
                    extent_writes[key] = metadata[field]
            if node.get("kind") != "CallExpr":
                continue
            target = children[0]
            while target.get("kind") in {"ImplicitCastExpr", "ParenExpr"}:
                nested = target.get("inner", [])
                need(len(nested) == 1, "ambiguous source call binding")
                target = nested[0]
            declaration = target.get("referencedDecl", {})
            if declaration.get("kind")=="FunctionDecl" and declaration.get("name") in selected:
                helper_calls.add(declaration["name"])
            if declaration.get("kind") != "FunctionDecl" or declaration.get("name") not in call_effects:
                continue
            key=site(name,node)
            need(key not in expected, "colliding source call sites")
            effect=call_effects[declaration["name"]]
            if effect[0]=="try_resize":
                need(len(children)==3, "conditional allocation ABI mismatch")
                base = None if literal_null(children[1]) else pointer_operand(children[1]).get("referencedMemberDecl")
                if base is None:
                    need(literal_null(children[1]), "unbound conditional allocation input")
                else:
                    need(base in effect[2], "resize input differs from declared ownership field")
                effect = ("try_resize",effect[1],effect[2].get(base),effect[3])
            if effect[0]=="try_replace":
                need(len(effect)==4 and len(children)==3,"replacement outside a checked open aggregate")
                byte_operands[key]=children[2]
                base=pointer_operand(children[1])
                field=base.get("referencedMemberDecl")
                need(base.get("kind")=="MemberExpr" and field in effect[2],"replacement base lacks a direct field binding")
                effect=(effect[0],effect[1],effect[2][field])
            if profile and effect[0]=="try_alloc_with":
                need(len(effect)==6 and len(children)==2,"missing typed allocation declaration")
                target=alloc_targets.get((name,node["id"]))
                need(aggregate and target,"unresolved creation destination")
                k=target["kind"]
                if k=="MemberExpr":
                    decl=target.get("referencedMemberDecl")
                    need(decl in effect[4],"creation into unrelated field")
                    alloc_places[key]=("field",effect[4][decl])
                elif k in ("DeclRefExpr","VarDecl"):
                    t=target["type"]
                    ty=t.get("desugaredQualType",t["qualType"])
                    if ty==effect[5]:
                        alloc_places[key]=("root",int(aggregate[1]))
                    else:
                        decl=target["id"] if k=="VarDecl" else target["referencedDecl"]["id"]
                        alloc_places[key]=("local",decl)
                else:
                    need(False,"unsupported creation destination")
                byte_operands[key]=children[1]
                create_policies[key]=effect[3]
                effect=effect[:2]
            expected[key]=effect
    if profile and creation_graph:
        functions={}
        for decl in ast["inner"]:
            if decl.get("kind")!="FunctionDecl" or decl.get("name") not in selected:
                continue
            body=next((x for x in decl.get("inner",[]) if x["kind"]=="CompoundStmt"),None)
            if body:
                functions[decl["name"]]=([x for x in decl["inner"] if x["kind"]=="ParmVarDecl"],body)
        roots=functions.keys()-helper_calls
        need(len(roots)==1,"ambiguous constructor call graph")
        bound_defs=constructor_origins(functions,next(iter(roots)),call_effects,child_places)
    local_writes=defaultdict(set)
    blocks = defaultdict(list)
    previous_sites = {}
    for row in rows:
        words = row["effect"].split()
        block=row["block"]
        previous_site=previous_sites.get(block)
        previous_sites[block]=(row["function"],row["source_offset"])
        blocks[block].append(["@" if w == "@{loc}" else w for w in words])
        key=(row["function"],row["source_offset"])
        changed=writes_before.get(row["block"],set()) | local_writes[row["block"]]
        if profile and words[0]=="scalar_eval":
            ident=(row["function"],row.get("source_preorder"))
            node=numeric_nodes.get(ident)
            need(node is not None and site(ident[0],node)==key,"scalar evaluation source site mismatch")
            source_term(key[0],node,int(words[1]),changed)
            observed_evals.add(ident)
            checked["evaluations"]+=1
        if profile and words[0]=="scalar_branch":
            candidates=[cs for cmp,cs in comparisons[key] if cmp==words[1]]
            need(len(candidates)==1,"source comparison differs from scalar branch")
            observed_comparisons.add(key)
            for child,term in zip(candidates[0],words[2:4]):
                source_term(key[0],child,int(term),changed)
            checked["branches"]+=1
        if profile and words[0]=="try_alloc_with":
            need(key in byte_operands and len(words)==8 and words[4]==create_policies[key],
                 "missing creation extent or incorrect allocation policy")
            kind,place=alloc_places[key]
            slot=int(words[1])
            if kind=="local":
                need(slot not in set(map(int,aggregate[3:])) | {int(aggregate[1])} and
                     (place in private_temps or slot not in private_temps.values()) and
                     private_temps.setdefault(place,slot)==slot,"temporary allocation binding changed")
            else:
                need(place==slot,"creation destination differs from source binding")
            source_term(key[0],byte_operands[key],int(words[3]),changed)
            checked["creation_requests"]+=1
        if profile and words[0]=="try_replace":
            need(key in byte_operands and len(words)==9,"missing replacement byte operand")
            source_term(key[0],byte_operands[key],int(words[5]),changed)
            checked["replacement_requests"]+=1
        if words[0] in ("scalar_byte_read","scalar_byte_write"):
            need(key in byte_accesses and len(words)==5 and row["kind"] == "ArraySubscriptExpr",
                 "symbolic byte effect lacks corresponding source access")
            op,owner,index,_ = byte_accesses[key]
            offset,end = map(int,words[2:4])
            need(op == words[0] and owner == int(words[1]), "symbolic byte owner or access differs from source")
            index_id = offset
            if scalar_type(index) != profile[6]:
                cast = terms.get(offset, [])
                need(index["kind"] == "IntegerLiteral" and len(cast) == 3 and
                     cast[:2] == [profile[6], "cast"] and
                     0 <= int(index["value"]) < 1 << int(profile[6].split("r")[0][1:]),
                     "incorrect value-preserving byte index conversion")
                index_id = int(cast[2])
            source_term(key[0],index,index_id,changed)
            endpoint = terms.get(end,[])
            need(len(endpoint) == 4 and endpoint[:3] == [profile[6],"add",str(offset)] and
                 terms.get(int(endpoint[3])) == [profile[6],"lit","1"],
                 "symbolic byte endpoint differs from one-byte source access")
            observed_accesses.add(key)
            checked["bound_symbolic_byte_accesses"] += 1
        if words[0] in ("scalar_store","scalar_load"):
            store=words[0]=="scalar_store"
            access="write" if store else "read"
            required,observed_sites=(result_stores,observed_result_stores) if store else (result_loads,observed_result_loads)
            sequence=blocks[row["block"]]
            need(len(sequence)>=2 and sequence[-2][:2]==[access,aggregate[1]] and previous_site==key,
                 "scalar field operation must immediately follow its backing "+access)
            need(key in required and row["kind"]=="MemberExpr" and len(words)==4 and
                 required[key][0]==int(words[1]), "source field differs from scalar access")
            source_term(key[0],required[key][1],int(words[2]),changed)
            observed_sites.add(key)
        if key in required_field_writes and words[0]=="write" and row["kind"]=="MemberExpr":
            checked_field_writes.add(key)
        if words[0]=="extent_set":
            local_writes[row["block"]].add(int(words[2]))
            need(row["kind"]=="MemberExpr" and extent_writes.get(key)==int(words[2]),
                 "source metadata write differs from CFG place")
            observed_extent_writes.add(key)
        if words[0] == "set_null":
            slot = int(words[1])
            if row["kind"] == "MemberExpr":
                need(null_writes.get(key) == slot, "null assignment differs from owned field")
                observed_null_writes.add(key)
            else:
                descriptor = expected.get(key)
                need(row["kind"] == "CallExpr" and descriptor and descriptor[0] == "try_resize" and
                     descriptor[2] is None and slot not in resize_fields.values() and
                     aggregate and slot != int(aggregate[1]), "unjustified synthetic null input")
        if words[0] == "try_resize":
            descriptor = expected.get(key)
            need(row["kind"] == "CallExpr" and descriptor and descriptor[0] == "try_resize",
                 "conditional allocation has no corresponding source call")
            _,family,base,policy = descriptor
            old = int(words[1])
            if base is None:
                sequence = blocks[block]
                need(len(sequence) >= 2 and sequence[-2][:2] == ["set_null",str(old)] and
                     previous_site == key, "missing explicit null allocation input")
            else:
                need(old == base, "conditional allocation input substitution")
            need(int(words[3]) == family and words[5] == policy,
                 "conditional allocation differs from allocator or failure contract")
            observed[key] = descriptor
        if words[0] in {"try_alloc_sized","try_alloc_with", "destroy_with","try_replace","exclusive"}:
            operand = {"try_replace":3,"exclusive":1}.get(words[0],2)
            effect = ("try_alloc_with" if words[0]=="try_alloc_sized" else words[0], int(words[operand]))
            if words[0]=="try_replace":
                effect+=(int(words[1]),)
            need(row["kind"] == "CallExpr" and expected.get(key) == effect,
                 "source call differs from lowered operation or allocator")
            observed[key] = effect
    need(observed_null_writes == set(null_writes), "omitted owned-field null initialization")
    need(observed_accesses == byte_accesses.keys(), "omitted symbolic byte access")
    need(observed_result_loads==result_loads.keys(),"missing result field load")
    need(observed_result_stores==result_stores.keys(),"missing result field value store")
    need(checked_field_writes==required_field_writes,"missing scalar constructor field write")
    if profile and creation_graph:
        checked["scalar_field_write_sites"]=len(checked_field_writes)
    need(set(numeric_nodes)==observed_evals,"missing evaluated source arithmetic operation")
    need(set(comparisons)==observed_comparisons,"missing scalar comparison from typed graph")
    need(expected == observed, "missing ownership-relevant source call")
    need(set(extent_writes)==observed_extent_writes, "missing metadata write in source projection")
    serialized = {}
    block = None
    for line in graph.splitlines():
        words = line.split()
        if words[0] == "block":
            block = int(words[1])
            need(block not in serialized, "duplicate lowered block")
            serialized[block] = []
        elif block is not None:
            serialized[block].append(["@" if re.fullmatch(r"@\d+", w) else w for w in words])
    need(dict(blocks) == serialized, "serialized CFG differs from source effect trace")
    if profile:
        checked.update(mandatory_calls(ast,selected,call_effects,graph,rows))
        checked.update(check_schedule(rows, numeric_nodes, comparisons, byte_operands, byte_accesses))
    return {"typed_source_operands":dict(checked),"checked_replacement_bases":sum(effect[0]=="try_replace" for effect in observed.values()),
            "checked_metadata_destinations":len(observed_extent_writes),"checked_distinct_call_sites":len(expected), "checked_block_sequences":len(blocks),
            "scope":"syntactic call-site coverage, operation, allocator family, replacement base and metadata destination, trace-to-CFG sequences"}


def check_literal_extents(graph, rows, ast, function, constants):
    """Compare literal-valued CFG operands with independent native C evaluations.

    For a field argument we only use a value when all direct assignments to the
    declaration in this checked body have the same native constant. Existing
    place initialization and no-escape obligations still apply.
    """
    header = {int(w[1]): int(w[2]) for line in graph.splitlines()
              if (w := line.split())[0] == "extent_literal"}
    fn, = [f for f in ast["inner"] if f.get("name") == function and
           any(n.get("kind") == "CompoundStmt" for n in f.get("inner", []))]
    def offset(n):
        pos = n["range"]["begin"]
        return pos.get("expansionLoc", pos)["offset"]
    stores, calls, field_values = {}, {}, defaultdict(set)
    stack = list(fn["inner"])
    while stack:
        node = stack.pop()
        children = node.get("inner", [])
        stack.extend(children)
        if node.get("kind") == "BinaryOperator" and node.get("opcode") == "=":
            lhs, rhs = children
            field = lhs.get("referencedMemberDecl")
            if field:
                value = constants.get(rhs["id"])
                field_values[field].add(value)
                stores[offset(lhs)] = value
        elif node.get("kind") == "CallExpr" and len(children) in (2,3):
            calls[offset(node)] = children[-1]
    request_slots = {int(w[1]) for line in graph.splitlines() if (w := line.split())[0] == "resize_size"}
    matched, other = 0, 0
    for row in rows:
        words = row["effect"].split()
        if words[0] not in ("extent_set", "try_alloc_sized", "try_resize"):
            continue
        if words[0] == "try_resize" and row["block"] in request_slots:
            continue  # The independent metadata-flow pass checks the reaching request operand.
        value = None
        site = row["source_offset"]
        if row["function"] == function and words[0] == "extent_set":
            value = stores.get(site)
        elif row["function"] == function and site in calls:
            arg = calls[site]
            value = constants.get(arg["id"])
            while arg.get("kind") == "ParenExpr" or (arg.get("kind") == "ImplicitCastExpr"
                    and arg.get("castKind") in ("LValueToRValue", "NoOp")):
                arg, = arg["inner"]
            candidates = field_values.get(arg.get("referencedMemberDecl"), set())
            if value is None and len(candidates) == 1:
                value, = candidates
        if value is None:
            need(words[0] != "try_resize", "unvalidated resize extent operand")
            other += 1
            continue
        token = int(words[{"extent_set":1, "try_alloc_sized":3, "try_resize":4}[words[0]]])
        need(header.get(token) == value, "extent token differs from native integer value")
        matched += 1
    return {"checked": matched, "outside_native_constant_check": other}

def check_pruned_edges(graph, conditions, proofs):
    """Every one-way scalar branch in a source-derived graph needs a contradiction."""
    single = {}
    blocks = {}
    incoming = {0}  # Entry is reachable even without a predecessor.
    guarded = {"present", "try_alloc", "try_alloc_with", "try_alloc_sized", "try_replace", "try_resize"}
    for line in graph.splitlines():
        words = line.split()
        if words[0] == "block":
            block = int(words[1])
            blocks[block] = []
        elif blocks:
            blocks[block].append(words)
            if words[0] == "edges":
                incoming.update(map(int, words[1:]))
                if len(words) == 2:
                    single[block] = int(words[1])
            elif words[0] == "scalar_branch":
                need(len(words)==7 and words[6] in ("both","true","false"),"malformed scalar branch")
                yes,no = map(int,words[4:6])
                kept = [yes,no] if words[6]=="both" else [yes if words[6]=="true" else no]
                incoming.update(kept)
                if len(kept)==1:
                    single[block]=kept[0]
            elif words[0] in guarded:
                incoming.update(map(int, words[-2:]))

    expected = []
    for row in conditions:
        if row["checked"] != "affine_branch_feasibility":
            continue
        choices = [(row[side + "_block"], row[side + "_reachable"]) for side in ("true", "false")]
        kept = [dest for dest, live in choices if live]
        if len(kept) == 2:
            continue
        need(len(kept) == 1 and single.pop(row["block"], None) == kept[0],
             "scalar branch evidence differs from retained CFG edge")
        dead, = [dest for dest, live in choices if not live]
        need(dead != kept[0], "scalar branch evidence aliases both successors")
        terminal = "unreachable" if any(line.startswith("scalar_target ") for line in graph.splitlines()) else "return"
        need(dead not in incoming and blocks.get(dead) == [[terminal]],
             "excluded scalar successor must be an unreferenced terminal block")
        expected.append((row["function"], row["source_offset"], dead))
    supplied = [(row["function"], row["source_offset"], row["block"]) for row in proofs
                if row["obligation"] == "infeasible_successor"]
    need(not single and Counter(expected) == Counter(supplied),
         "missing or misbound proof for pruned scalar CFG edge")
    return len(expected)
