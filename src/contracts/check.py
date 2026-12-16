"""Verify a native C11 producer and an independent client through one resource contract."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"admission"))
from translation import Translation, checked_store_ranges, sha
from abi import ABI, body, tree
from lower import Lower
from schema import Schema, Violation, need
from witness import replay
from correspondence import check as check_correspondence, check_literal_extents, check_pruned_edges
from lean_model import ModelIdentityError

def object_fields(pairs):
    result={}
    for k,v in pairs:
        need(k not in result, "duplicate JSON key: "+k)
        result[k]=v
    return result

def machine(tx):
    return tx.integer_profile()

def emit_checked(tx,source,spec,provider,audit,kernel,widths,role=None):
    # First pass determines only the closure of potential static helpers.
    # The complete proof uses a second parse of the same frozen namespace.
    preliminary,_=tx.parse(source)
    role=role or ("construct" if provider else "client")
    entry=spec.roles[role]
    funcs={n["name"]:n for n in preliminary["inner"] if n["kind"]=="FunctionDecl" and body(n)}
    selected=set()
    work=[entry]
    while work:
        name=work.pop()
        if name in selected:
            continue
        need(name in funcs and len(selected)<64,"entry or helper outside checked closure")
        selected.add(name)
        for n in tree(body(funcs[name])):
            ref=n.get("referencedDecl",{})
            target=ref.get("name")
            if ref.get("kind")=="FunctionDecl" and target in funcs and target not in spec.functions and target not in spec.primitives:
                work.append(target)
    ast,deps=tx.parse(source,audit,selected,resource_operands=True,layout_operands=bool(spec.interface and provider))
    abi=ABI(ast,spec,provider,widths["size_type"])
    need(abi.size in widths and widths[abi.size][1]==(1<<tx.size_width())-1,"size_t does not match the target")
    abi.entry=abi.definition(entry)
    lower=Lower(abi,provider,widths,role)
    k=str(source.resolve())
    source_bytes=(tx.work / tx.files[k]).read_bytes()
    lower.newlines=[i for i,b in enumerate(source_bytes) if b==10]
    lower.layouts=tx.layouts.get(k,{})
    lower.native_constants=tx.scalar_constants[k]
    lower.sizes=tx.size_operands[k]
    lower.branches=tx.branch_operands[k]
    ir=lower.lower()
    typed = provider and spec.version == 2
    targets = [row.split() for row in ir.splitlines() if row.startswith("scalar_target ")]
    if typed:
        profile = tx.integer_profile()
        ranks = ["unsigned char","unsigned short","unsigned int","unsigned long","unsigned long long"]
        bits = [str(profile[t][1].bit_length()) for t in ranks]
        rank = ranks.index(profile["size_type"]) + 1
        size = f"u{bits[rank-1]}r{rank}"
        obligations = [(i, f["equals"]) for i,(name,_) in enumerate(abi.layout)
                       if (f:=spec.fields[name])["kind"]=="scalar" and "equals" in f]
        expected = [(size,i,n) for i,n in obligations] if lower.open else []
        declared = [(w[2],int(w[4]),int(w[5])) for line in ir.splitlines()
                    if (w:=line.split())[0]=="scalar_term" and w[3]=="invariant" and len(w)==6]
        need(sorted(declared)==sorted(expected),"typed entry scalar invariant differs from resource contract")
        # In this contract version each owned_array stores pointers. Its entry
        # count bound comes from the resource contract and native element width.
        fields = [line.split()[1:] for line in ir.splitlines() if line.startswith("scalar_field ")]
        relations = [line.split()[2] for line in ir.splitlines() if line.startswith("extent_relation ")]
        field_widths = {lower.metadata[f["count"]]:1 if f.get("element")=="byte" else profile["pointer_bytes"]
                        for f in spec.fields.values() if lower.open and f["kind"]=="owned_array"}
        need(sorted(fields) == sorted([slot, str(field_widths.get(int(slot)))] for slot in relations)
             and len(fields) == (sum(f["kind"] == "owned_array" for f in spec.fields.values()) if lower.open else 0),
             "typed entry count bound differs from native element extent")
        # The external postcondition is fixed before proof discovery. Compare every
        # declaration, including absent/extra ones, against the ABI/ownership schema.
        results=[row.split() for row in ir.splitlines() if row.startswith(("scalar_result ","scalar_value ","scalar_room ","scalar_initialized "))]
        expected_results=[]
        if role=="construct":
            order=[name for name,_ in abi.layout]
            # Slots are allocated as family parameters, one root, then owned fields
            # in declaration-overlay order. Match their identities independently.
            owners=[name for name,f in spec.fields.items() if f["kind"]=="owned_array"]
            first_child=len({p["family"] for p in spec.primitives.values()})+1
            owned_ids={name:first_child+i for i,name in enumerate(owners)}
            for name in owners:
                count=spec.fields[name]["count"]
                expected_results.append(["scalar_result",str(owned_ids[name]),str(order.index(count)),str(1 if spec.fields[name].get("element")=="byte" else profile["pointer_bytes"])])
            expected_results.extend(["scalar_initialized", str(owned_ids[name]), str(order.index(f["initialized_through"]))]
                                    for name,f in spec.fields.items() if f.get("element")=="byte" and "initialized_through" in f)
            expected_results.extend(["scalar_room",str(owned_ids[owner]),str(order.index(offset)),str(minimum)]
                                    for owner,offset,minimum in spec.return_rooms)
            expected_results.extend(["scalar_value",str(i),size,str(f["equals"])] for i,(name,_) in enumerate(abi.layout)
                                    if (f:=spec.fields[name])["kind"]=="scalar" and "equals" in f)
        need(sorted(results)==sorted(expected_results),"typed result declarations differ from public resource contract")
        need(targets == [["scalar_target", *bits, size, str(profile["pointer_bytes"]),
                          "twos_complement", "checked"]], "CFG target differs from native compilation profile")
    else:
        need(not targets, "unexpected scalar target for this graph")
    if spec.interface and provider:
        # Derive the graph tuple again from record declarations in the audited TU.
        # The return-site audit separately checks the actual byte offset.
        declarations={node["id"]:node for node in ast["inner"] if node.get("kind")=="RecordDecl"}
        origin=declarations[abi.record_id]
        public=declarations[abi.interface_id]
        field=origin["inner"][0]
        expected=["first_member",origin["name"],field["name"],public["name"],"0"]
        projected=[line.split() for line in ir.splitlines() if line.startswith("first_member ")]
        need(projected==[expected],"serialized projection disagrees with source layout")
    need(lower.expanded <= selected,"source helper escaped audited closure")
    effects = {}
    if provider:
        for name, effect in spec.primitives.items():
            operation = {"resize_nullable_positive":"try_resize","allocate_nullable":"try_alloc_with","release":"destroy_with","replace_positive":"try_replace"}[effect["effect"]]
            effects[name] = (operation, lower.families[effect["family"]])
            if operation == "try_resize":
                fields = {i:lower.children[f["name"]] for i,f in abi.fields.items() if f["name"] in lower.children}
                effects[name] += (fields,effect["on_live_failure"])
            if operation=="try_alloc_with" and typed:
                field_places={ident:owned_ids[f["name"]] for ident,f in abi.fields.items() if f["name"] in owned_ids} if role=="construct" else {}
                effects[name] += (tx.size_operands[k],effect.get("size_policy","zero_allowed"),field_places,abi.parent_type)
            if operation=="try_replace" and lower.open:
                fields={ident:lower.children[f["name"]] for ident,f in abi.fields.items() if f["name"] in lower.children}
                metadata={ident:lower.metadata[f["name"]] for ident,f in abi.fields.items() if f["name"] in lower.metadata}
                effects[name] += (fields,metadata,)
    else:
        effects[spec.roles["construct"]] = ("try_alloc_with", lower.families[spec.family])
        effects[spec.roles["consume"]] = ("destroy_with", lower.families[spec.family])
        if "mutate" in spec.roles:
            effects[spec.roles["mutate"]] = ("exclusive",lower.root)
    metadata = {ident:lower.metadata[field["name"]] for ident,field in abi.fields.items()
                if spec.version == 4 and role == "construct" and field["name"] in lower.metadata}
    check_options = {"plain_char_unsigned": True} if typed and widths["char"][0] == 0 else {}
    coverage = (check_correspondence(ir, lower.evidence, ast, selected, effects, metadata, **check_options)
                if metadata else check_correspondence(ir, lower.evidence, ast, selected, effects, **check_options))
    coverage["pruned_scalar_edges"] = check_pruned_edges(ir, lower.side_conditions, lower.affine_evidence)
    if spec.version == 4 and role == "construct":
        from init_correspondence import validate_byte_stores
        fields={ident:lower.children[field["name"]] for ident,field in abi.fields.items() if field["name"] in lower.children}
        coverage["extent_values"]=check_literal_extents(ir,lower.evidence,ast,entry,tx.scalar_constants[k][entry])
        claims = {lower.metadata[f]:v["equals"] for f,v in spec.fields.items() if v["kind"]=="scalar" and "equals" in v}
        literals = {int(w[1]):int(w[2]) for line in ir.splitlines() if (w:=line.split())[0]=="extent_literal"}
        exports = [(int(w[1]),literals.get(int(w[2]))) for line in ir.splitlines()
                   if (w:=line.split())[0]=="metadata_result"]
        need(sorted(exports)==sorted(claims.items()),"scalar export differs from public contract")
        through = [(lower.children[name],lower.metadata[f["initialized_through"]])
                   for name,f in spec.fields.items() if "initialized_through" in f]
        exported_through = [tuple(map(int,w[1:])) for line in ir.splitlines()
                            if (w:=line.split())[0]=="initialized_through"]
        need(sorted(through)==sorted(exported_through),
             "initialized-through result differs from public contract")
        scalars = {i:slot for i,slot in metadata.items() if spec.fields[abi.fields[i]["name"]]["kind"] == "scalar"}
        coverage["byte_stores"]=validate_byte_stores(ast,entry,ir,lower.evidence,fields,scalars,
                                                     tx.scalar_constants[k][entry],metadata)
    run=subprocess.run([kernel, "--ownership"] if typed else [kernel],input=ir,capture_output=True,text=True,timeout=15)
    if run.returncode==1:
        raise Violation(run.stderr.strip())
    need(run.returncode==0 and run.stdout.strip()==("ownership-conditional-on-arithmetic" if typed else "verified"),"kernel refused CFG: "+run.stderr.strip())
    receipt={"status":"verified_with_trust","function":entry,"signature":abi.signatures[entry],
             "source_call_correspondence":coverage,"dependencies":deps,"ir_sha256":sha(ir.encode()),"ir":ir,"source_effects":lower.evidence,
             "integer_profile":lower.scalars.profile(),"arithmetic_evidence":lower.arithmetic_evidence,"affine_evidence":lower.affine_evidence,"interval_evidence":lower.interval_evidence,
             "audited_functions":sorted(selected),"checked_helpers":sorted(lower.expanded),
             "checked_side_conditions":lower.side_conditions,"applied_contracts":sorted(lower.calls),"native_operands":tx.operand_coverage[k],
             "linkage":{name:abi.signatures[name] for name in (spec.roles[key] for key in ("construct","consume","mutate","borrow_bytes") if key in spec.roles)}}
    if spec.version == 4:
        receipt["field_slots"] = lower.children
        receipt["character_storage"] = {
            "field_types": {name: abi.field_types[name] for name in lower.children},
            "plain_char_range": widths["char"],
            "conversion_policy": "value-preserving integer literal stores on the target",
        }
    return abi,receipt

def implementation_hashes():
    sources = [*HERE.glob("*.py"), HERE.parent/"admission/translation.py"]
    return {str(p.relative_to(HERE.parent)): sha(p.read_bytes()) for p in sorted(sources)}

def check(args):
    need(args.contracts.is_file(), "expected a regular contract file")
    with args.contracts.open("rb") as stream:
        raw=stream.read(65537)
    need(len(raw)<=65536,"contract size budget exceeded")
    tools_at_entry = implementation_hashes()
    data=json.loads(raw,object_pairs_hook=object_fields)
    if isinstance(data,dict) and data.get("version")==3:
        from view_source import check as check_views
        receipt=check_views(args,data)
        need(implementation_hashes()==tools_at_entry, "source verifier changed during qualification")
        receipt["verification_sources_sha256"]=tools_at_entry
        receipt["contracts_sha256"]=sha(raw)
        return receipt
    spec=Schema(data)
    need(not spec.return_rooms or args.lean, "constructor remaining-byte postconditions require independent arithmetic replay")
    typed_bytes = spec.version == 2 and any(f.get("element") == "byte" for f in spec.fields.values())
    need(not typed_bytes or args.lean, "symbolic byte operations require independent arithmetic replay")
    kernel=args.kernel.resolve(strict=True)
    audit=args.audit
    if audit is None:
        candidates=list((kernel.parent.parent/"admission").glob("libcrust-admission-audit.*"))
        need(len(candidates)==1,"supply the qualified audit binary using --audit")
        audit=candidates[0]
    sources=[args.source.resolve(strict=True),args.client.resolve(strict=True)]
    need(all(p.is_file() for p in sources), "expected regular C source files")
    need(sources[0]!=sources[1],"expected separate client and producer translation units")
    tx=Translation(args.clang,sources,args.include,[],args.system, defines=getattr(args,"define",()), target=getattr(args,"target",None), flags=getattr(args,"cflag",()))
    try:
        widths=machine(tx)
        pa,p=emit_checked(tx,sources[0],spec,True,audit,kernel,widths)
        additions={}
        consume=spec.roles["consume"]
        verified_drop=spec.functions[consume]["evidence"]=="definition"
        visible_drop = any(body(f) is not None for f in pa.by_name[consume])
        if spec.version == 2 and not verified_drop:
            need(not visible_drop, "assumed external consumer hides a definition")
        if "mutate" in spec.roles:
            _, additions["mutate"] = emit_checked(tx,sources[0],spec,True,audit,kernel,widths,"mutate")
        if verified_drop:
            _, additions["consume"] = emit_checked(tx,sources[0],spec,True,audit,kernel,widths,"consume")
        getter=None
        if spec.version == 4:
            from initialized_client import get_contract, link_client
            getter=get_contract(tx,sources[0],spec,widths["size_type"],audit)
            ca,c=link_client(tx,sources[1],spec,widths["size_type"],audit,p,additions["consume"],getter)
            linked=subprocess.run([kernel],input=c["ir"],capture_output=True,text=True,timeout=15)
            if linked.returncode==1:
                raise Violation(linked.stderr.strip())
            need(linked.returncode==0 and linked.stdout.strip()=="verified","kernel refused linked initialized CFG: "+linked.stderr)
        else:
            ca,c=emit_checked(tx,sources[1],spec,False,audit,kernel,widths)
        need((not ca.record_id or pa.layout==ca.layout) and p["linkage"]==c["linkage"],
             "incompatible cross-unit ABI or resource definition")
        used=set(p["applied_contracts"])
        for entry in additions.values():
            used.update(entry["applied_contracts"])
        used_primitives = {name: desc for name, desc in spec.primitives.items() if name in used}
        if spec.version==2:
            used_primitives={name:({**desc,"size_policy":desc.get("size_policy","zero_allowed")}
                                   if desc["effect"]=="allocate_nullable" else desc)
                             for name,desc in used_primitives.items()}
        assumes_replacement = any(desc["effect"] == "replace_positive" for desc in used_primitives.values())
        conditional = any(desc["effect"] == "resize_nullable_positive" for desc in used_primitives.values())
        semantic_model = "crust-ir 1 with allocator-tagged aggregate results"
        if "mutate" in additions:
            semantic_model = "crust-ir 1 with opened aggregates, positive-size replacement and extent relations"
        elif verified_drop:
            semantic_model += " and checked aggregate discharge"
        if getter:
            semantic_model = "crust-ir 1 with sized nullable creation, initialized-byte writes, checked prefix export and call-site composition"
        if conditional:
            semantic_model += " and positive literal-size null/live allocation transitions"
        entries = {"constructor": p, **additions,"client": c}
        proof = replay(args.lean.resolve(strict=True), kernel, entries) if args.lean else {"scope": "not requested"}
        if typed_bytes or spec.return_rooms:
            need(proof["functions"]["constructor"]["graph_arithmetic"]["all_cfg_arithmetic_obligations"] == "checked",
                 "constructor remaining-byte postconditions were not independently established")
            if typed_bytes:
                p["established_byte_prefix_fields"] = {name:f["initialized_through"] for name,f in spec.fields.items()
                                                       if f.get("element")=="byte" and "initialized_through" in f}
            if spec.return_rooms:
                p["established_remaining_bytes"] = spec.functions[spec.roles["construct"]]["remaining_bytes"]
        need(implementation_hashes() == tools_at_entry, "source verifier changed during qualification")
        if args.dump_dir:
            args.dump_dir.parent.mkdir(parents=True,exist_ok=True)
            with tempfile.TemporaryDirectory(dir=args.dump_dir.parent) as stage:
                payload=Path(stage)/"ir"
                payload.mkdir()
                for name,r in {"construct":p,**additions,"client":c}.items():
                    (payload/(name+".ir")).write_text(r["ir"])
                payload.rename(args.dump_dir)
        return {"verification_engine":"declarative contracts and typed ownership CFG",
                "source_revision":{str(source):tx.files[str(source)] for source in sources},
                "verification_sources_sha256": tools_at_entry,
                "semantic_model":semantic_model,
                "public_contract":{"resource":spec.name,"handle":pa.public_type,
                                   **({"borrowed_result":getter} if getter else {}),
                                   "constructor":{"name":spec.roles["construct"],"post":"null_or_one_sealed_owner",
                                                  **({"initialized_prefix_on_success":p["established_byte_prefix_fields"]} if typed_bytes else {}),
                                                  **({"remaining_bytes_on_success":p["established_remaining_bytes"]} if spec.return_rooms else {}),
                                                  **({"initialized_bytes_at_getter":getter["bytes"]} if getter else {}),
                                                  "evidence":"verified_definition","cfg_sha256":p["ir_sha256"]},
                                   "consumer":{"name":consume,"effect":"discharge_sealed_owner","definition_visible":visible_drop,"evidence":"verified_definition" if verified_drop else "assumed"},
                                   "exclusive_methods":([{"name":spec.roles["mutate"],"evidence":"verified_definition",
                                        "success":"restores_closed_invariant","failure":"preserves_allocation_and_extent",
                                        **({"constructor_remaining_bytes_after_call":"unestablished"} if spec.return_rooms else {}),
                                        **({"constructor_initialized_prefix_after_call":"unestablished"} if typed_bytes else {})}] if "mutate" in additions else [])},

                "independent_witness_checking":proof,
                "status":"verified_with_trust","profile":tx.profile,"contracts_sha256":sha(raw),
                "target":spec.record,"established":entries,
                "trusted":{"primitives":used_primitives,
                           "destructor":{} if verified_drop else {consume:{**spec.functions[consume],"definition_visible":visible_drop}},
                           "environment":["synchronous no-escape normal returns, no concurrent interference",
                               "linked implementations match checked external declarations",
                               ("fresh aligned allocation of requested extent under each primitive's declared size policy"
                                if spec.version==2 else "fresh aligned allocation of requested extent, including allowed zero-size outcome"),
                               "same-family release discharges exactly one live allocation",
                               *(["positive-size replacement failure preserves the old allocation, success ends the old lifetime and produces a fresh same-family base preserving the prefix"] if assumes_replacement else []),
                               *(["for each resize_nullable_positive primitive: a null input and nonnull result create a fresh uninitialized allocation of the requested byte extent; a null result creates no allocation",
                                  "live-input success retires the old lifetime, returns a fresh aligned same-family base and preserves initialized bytes up to the smaller extent, including when addresses coincide",
                                  "on live-input failure the primitive preserves or consumes the old allocation exactly as its on_live_failure contract specifies"] if conditional else []),
                               *([] if verified_drop else ["assumed package consumer discharges all required owners without escape"])]},
                "kernel_sha256":hashlib.sha256(kernel.read_bytes()).hexdigest(),"audit_sha256":sha(audit.read_bytes()),
                "correspondence":"native declarator, operand and branch checks; C-to-CFG refinement remains trusted"}
    finally:
        tx.close()

BINDINGS = []  # derived-alignment bindings of this invocation, for every receipt
EFFECTIVE = []  # L3 review: this run's effective (unit-scoped) contract digest


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("source","clang","kernel"):
        parser.add_argument("--"+name,required=True,type=Path)
    for name in ("client", "contracts"):
        parser.add_argument("--"+name, type=Path)
    parser.add_argument("--admit-function", help="audit a selected definition without issuing an ownership verdict")
    parser.add_argument("-D", dest="define", action="append", default=[])
    parser.add_argument("--shared-return-from", type=int, help="verify a direct borrowed result tied to this parameter position")
    parser.add_argument("--expect-return",type=int,help="require a scalar result on all modular caller paths")
    parser.add_argument("--target")
    parser.add_argument("--provider", action="append", default=[],
                        help="L3c: ID=PATH, the translation unit that defines dispatch provider ID")
    parser.add_argument("--cflag", action="append", default=[])
    parser.add_argument("--lean",type=Path,help="independently replay both CFG witnesses with Lean 4.19.0")
    parser.add_argument("--audit",type=Path)
    parser.add_argument("--dump-dir",type=Path)
    parser.add_argument("-I",dest="include",action="append",default=[])
    parser.add_argument("--system",action="append",default=[])
    args=parser.parse_args()
    try:
        if args.admit_function is not None:
            configured = args.contracts is not None
            need(not configured or (args.lean and args.shared_return_from is None), "configured lowering requires Lean replay")
            need(args.audit and not any((args.client, args.dump_dir)) and (configured or not args.lean),
                 "admission requires an audit plugin and does not issue contract or witness judgments")
            source = args.source.resolve(strict=True)
            tx = Translation(args.clang, [source], args.include, [], args.system,
                             defines=args.define, target=args.target, flags=args.cflag, scoped_admission=True)
            try:
                contract_bytes = None
                bindings = []
                import derived_alignment
                if configured:
                    token_digest = tx.check_production_tokens(source)
                    with args.contracts.open("rb") as stream:
                        contract_bytes = stream.read(65537)
                    need(len(contract_bytes) <= 65536, "contract exceeds size budget")
                    from function_effects import normalize
                    supplied_contract = contract_bytes
                    rows = json.loads(contract_bytes, object_pairs_hook=object_fields)
                    need(isinstance(rows,list), "expected standalone declarations")
                    normalized_rows = [normalize(row) for row in rows]
                    all_normalized_rows = normalized_rows  # M1: the direct callees' rows (before unit scoping)
                    import dispatch_binding
                    normalized_rows = dispatch_binding.in_unit_of(normalized_rows, args.admit_function)
                    # Alignment derived from a public configuration constant: bound from this
                    # unit's configured snapshot before lowering, which receives the value.
                    derived_rows = [r for r in normalized_rows if derived_alignment.derived(r) is not None]
                    if derived_rows:
                        unit_dependencies = tx.unit_dependencies(source)
                        unit_macros = derived_alignment.parse_macros(tx.unit_macros(source))
                        identity = derived_alignment.configuration_identity(
                            tx.profile, str(source), unit_dependencies, tx.files,
                            hashlib.sha256(tx.unit_preprocessed(source)).hexdigest())
                        bindings = [derived_alignment.bind(r, target=tx.profile["target"], profile=tx.profile,
                                                           dependencies=unit_dependencies, digests=tx.files,
                                                           macros=unit_macros,
                                                           constant_expression=tx.constant_layout,
                                                           identity=identity)
                                    for r in derived_rows]
                        normalized_rows = derived_alignment.bound_rows(normalized_rows, bindings)
                        BINDINGS[:] = bindings
                    contract_bytes = json.dumps(normalized_rows).encode()
                    # L3 review: the effective contract of this run (its unit-scoped normalized rows), canonically
                    # serialized (compact, keys sorted) and digested; a dispatch provider's pin names it.
                    EFFECTIVE[:] = [hashlib.sha256(json.dumps(normalized_rows, sort_keys=True,
                                                              separators=(",", ":")).encode()).hexdigest()]
                ast, dependencies = tx.parse(source, args.audit, [args.admit_function],
                                           function_contracts=contract_bytes,
                                           literal_array_bounds=True, layout_operands=True, resource_operands=True)
                need(args.admit_function in tx.audit_events[str(source)], "missing selected definition")
                result = {"status": "source_audited", "ownership": "not_run", "arithmetic": "not_run",
                          "witness": "not_run", "function": args.admit_function, "source": str(source),
                          "dependencies": dependencies, "profile": tx.profile,
                          "audit_sha256": sha(args.audit.read_bytes()),
                          "operands": tx.operand_coverage[str(source)][args.admit_function]}
                if bindings:
                    result["alignment_binding"] = bindings
                stores = [(site, fact) for site, fact in tx.layouts[str(source)][args.admit_function].items()
                          if fact.get("kind") == "member_assignment"]
                if stores:
                    try:
                        tx.checked_store_layouts(source, ast, [args.admit_function])
                    except ValueError as error:
                        result["typed_store_layout"] = {"status": "unsupported", "reason": str(error)}
                    else:
                        result["typed_store_layout"] = {"status": "source_layout_checked", "sites": len(stores)}
                        try:
                            ranges = checked_store_ranges(stores)
                        except ValueError as error:
                            result["typed_store_ranges"] = {"status": "unsupported", "reason": str(error)}
                        else:
                            result["typed_store_ranges"] = {"status": "subobject_ranges_checked",
                                "assignments": ranges, "allocation_extent": "not_established",
                                "allocation_alignment": "not_established", "typed_initialization": "not_established"}
                if configured and args.admit_function in tx.bound_inspections:
                    from standalone_correspondence import check_inspection
                    inspection = tx.bound_inspections[args.admit_function]
                    declaration, = [row for row in json.loads(contract_bytes) if row["function"] == args.admit_function]
                    correspondence = check_inspection(ast, args.admit_function, declaration, inspection,
                                                      tx.layouts[str(source)][args.admit_function],
                                                      tx.integer_profile())
                    from witness import replay_function
                    proof = replay_function(args.lean.resolve(), inspection)
                    result.update(status="verified_provider", contract_binding="bound",
                                  requires=["nullable argument; when present, a live shared loan of the declared record",
                                            "the selected integer subobject is initialized and valid in that lifetime",
                                            "no unmodeled interfering writer during the call"],
                                  ensures=["null returns the constant without storage access",
                                           "non-null returns the executed load of the declared field",
                                           "incoming ownership, lifetime history and permissions are preserved"],
                                  ownership="parametric_provider_checked", witness=proof,
                                  caller_discharge="not_established", arithmetic="no_whole_cfg_arithmetic_claim",
                                  bound_inspection={k:v for k,v in inspection.items() if not k.endswith("_decl")},
                                  lowering="cfg_constructed", source_correspondence=correspondence,
                                  production_analysis_tokens_sha256=token_digest, contracts_sha256=sha(supplied_contract))
                elif configured and any(r["function"] == args.admit_function and (r["effect"] in ("consumed_record", "borrowed_record", "exported_record") or (
                                        r["effect"] == "scalar_function" and
                                        isinstance(r["parameter"],list) and r["parameter"]))
                                        for r in json.loads(contract_bytes)):
                    # Closed caller over declaration-bound allocator descriptors.
                    from allocator_correspondence import check as compare_allocators, macro_table
                    from witness import replay_invocation
                    need(args.expect_return is None, "descriptor callers carry no uniform result predicate")
                    lowered = tx.lowered[args.admit_function]
                    from functools import cache
                    from record_members import record_layout, container_layout
                    provider_row = next(r for r in json.loads(contract_bytes) if r["function"] == args.admit_function)
                    correspondence = compare_allocators(ast, source, source.read_bytes(), args.admit_function,
                                                        lowered["ir"], json.loads(contract_bytes), tx.files[str(source)],
                                                        sizes=lambda t: tx.type_sizes(source, [t])[t],
                                                        records=cache(lambda tag, descriptors=(): record_layout(
                                                            tx, source, ast, tag, descriptors)),
                                                        binding=bindings or None,
                                                        macros=lambda: macro_table(tx.unit_macros(source)),
                                                        dependencies={p: tx.files[p] for p in dependencies if p in tx.files},
                                                        containers=lambda record, name, descriptors, owned, ast_=None:
                                                            container_layout(tx, source, record, name, descriptors,
                                                                             owned, ast_),
                                                        offsets=lambda t, paths: tx.member_offsets(source, t, paths))
                    # L3c: the receiver's interface facts, and the bounded cross-TU binding of each dispatch provider.
                    import dispatch_binding
                    interface_facts = None
                    if isinstance(provider_row.get("parameter"), dict) and provider_row["parameter"].get("interface"):
                        interface_facts = dispatch_binding.facts(tx, source, provider_row, args.admit_function)
                    kernel_ir, dispatch_providers = lowered["ir"], []
                    inherited_premises = []  # M1: the direct callees' propagated premises, instantiated
                    dispatched = sorted({int(line.split()[3]) for line in lowered["ir"].splitlines()
                                         if line.split()[:1] == ["dispatch"]} |
                                        # M1: `call RECV PROVIDER …`: the direct callees
                                        {int(line.split()[2]) for line in lowered["ir"].splitlines()
                                         if line.split()[:1] == ["call"]})
                    supplied = {}
                    for item in args.provider:
                        key, _, path = item.partition("=")
                        need(re.fullmatch(r"0|[1-9][0-9]{0,8}", key) and path and int(key) not in supplied,
                             "malformed or repeated --provider binding: " + item)
                        supplied[int(key)] = Path(path)
                    # M1 (native_route): the dependency structure, from the supplied contracts, before any
                    # verification; each node a definition identity (unit content digest, function,
                    # linkage). Refused: a cycle, an id naming two functions, a missing unit, more than depth 3 or 16
                    # embedded graph occurrences (expanded into a tree, a repeated dependency counted per occurrence).
                    contract_rows = json.loads(supplied_contract)  # all supplied rows (the bytes read), unscoped

                    def deps_of(fn):
                        r = next((x for x in contract_rows if x.get("function") == fn), None)
                        prm = (r or {}).get("entry")  # the supplied row (normalized: its "parameter")
                        prm = prm if isinstance(prm, dict) else {}
                        out = [(q["id"], q["function"], q.get("linkage", "")) for q in
                               ((prm.get("interface") or {}).get("providers") or [])
                               if isinstance(q, dict) and "id" in q and "function" in q]
                        out += [(q["id"], q["function"], q.get("linkage", "")) for q in prm.get("calls") or []
                                if isinstance(q, dict) and "id" in q and "function" in q]
                        return out

                    def identity_of(unit, fn, linkage):
                        try:
                            digest = hashlib.sha256(Path(unit).read_bytes()).hexdigest()
                        except OSError:
                            digest = "unreadable"
                        # the unit by content (a copy at another path is the same unit), function, linkage
                        return "%s|%s|%s" % (digest if digest != "unreadable" else "unreadable:" + unit, fn, linkage)

                    id_function, tree_ids, occurrences = {}, set(), [0]

                    def pins_of(fn, did):
                        r = next((x for x in contract_rows if x.get("function") == fn), None) or {}
                        prm = r.get("entry") if isinstance(r.get("entry"), dict) else {}
                        for q in list((prm.get("interface") or {}).get("providers") or []) + list(prm.get("calls") or []):
                            if isinstance(q, dict) and q.get("id") == did:
                                return {k: q[k] for k in ("source_sha256", "graph_sha256", "contract_sha256") if k in q}
                        return {}

                    def unit_digest(unit):
                        try:
                            return hashlib.sha256(Path(unit).read_bytes()).hexdigest()
                        except OSError:
                            return ""
                    dependency_tree = [{"depth": 0, "function": args.admit_function,
                                        "linkage": provider_row.get("linkage", ""), "unit": str(source.resolve()),
                                        "unit_sha256": unit_digest(source.resolve())}]

                    def walk(fn, depth, ancestors):
                        for did, dep, linkage in deps_of(fn):
                            need(id_function.setdefault(did, dep) == dep, "dependency id %d names two functions" % did)
                            tree_ids.add(did)
                            occurrences[0] += 1
                            need(depth + 1 <= 3 and occurrences[0] <= 16,
                                 "dependency limit: depth 3 and 16 embedded graphs (no dependency verified)")
                            need(did in supplied, "no translation unit supplied for dispatch provider %d" % did)
                            node = identity_of(str(supplied[did].resolve()), dep, linkage)
                            need(node not in ancestors,
                                 "dependency cycle: %s is its own dependency (by definition identity)" % dep)
                            dependency_tree.append({"depth": depth + 1, "id": did, "function": dep, "linkage": linkage,
                                                    "unit": str(supplied[did].resolve()),
                                                    "unit_sha256": unit_digest(supplied[did].resolve()),
                                                    "pinned_by": fn, "pins": pins_of(fn, did)})
                            walk(dep, depth + 1, ancestors + [node])
                    walk(args.admit_function, 0, [identity_of(str(source.resolve()), args.admit_function,
                                                              provider_row.get("linkage", ""))])
                    extra = sorted(set(supplied) - set(dispatched) - tree_ids)
                    need(not extra, "--provider %d is not dispatched by the caller" % (extra or [0])[0])
                    pins = {p["id"]: p for p in ((provider_row.get("parameter") or {}).get("interface") or {})
                            .get("providers", [])} if isinstance(provider_row.get("parameter"), dict) else {}
                    slot_of = {v: k for k, v in (((provider_row.get("parameter") or {}).get("interface") or {})
                                                 .get("slots") or {}).items()} if pins else {}
                    # M1: the direct callees' pins
                    call_pins = {c["id"]: c for c in ((provider_row.get("parameter") or {}).get("calls") or [])} \
                        if isinstance(provider_row.get("parameter"), dict) else {}
                    pins = {**pins, **call_pins}
                    embedded = ""
                    for pid in dispatched:
                        need(pid in pins, "dispatch provider %d is not pinned by the caller's contract" % pid)
                        need(pid in supplied, "no translation unit supplied for dispatch provider %d" % pid)
                        pin, where = pins[pid], supplied[pid].resolve(strict=True)
                        sub = set()

                        def collect(fn):
                            for cid, dep, _ in deps_of(fn):
                                if cid not in sub:
                                    sub.add(cid)
                                    collect(dep)
                        collect(pin["function"])
                        command = dispatch_binding.provider_command(args, where, pin["function"])
                        for cid in sorted(sub):  # M1: the callee's own dependencies' units (its subtree)
                            if cid in supplied:
                                command += ["--provider", "%d=%s" % (cid, supplied[cid])]
                        run = subprocess.run(command,
                                             capture_output=True, text=True, timeout=7200)
                        try:
                            provider_receipt = json.loads(run.stdout.strip().splitlines()[-1])
                        except (ValueError, IndexError):
                            need(False, "dispatch provider %d produced no receipt" % pid)
                        need(run.returncode == 0 and provider_receipt.get("status") == "verified_with_trust",
                             "dispatch provider %d is not verified in its own translation unit: %s %s" % (
                                 pid, provider_receipt.get("status"), provider_receipt.get("reason", "")))
                        try:
                            checks = dispatch_binding.bind(pin, provider_receipt, interface_facts or {}, lowered["ir"],
                                                           source, where, tx.profile, slot_of.get(pid),
                                                           direct=pid in call_pins)
                        except dispatch_binding.Refused as refusal:
                            need(False, str(refusal))
                        premise_record = []
                        if pid in call_pins:
                            # M1 (native_route): the direct callee's contract composed with the caller's, then every
                            # premise of its receipt discharged (with its reason) or propagated.
                            prefix = "cross-TU binding of provider %d: " % pid
                            caller_param = provider_row["parameter"]
                            callee_param = next((r["parameter"] for r in all_normalized_rows
                                                 if r.get("function") == pin["function"] and
                                                 r.get("effect") in ("borrowed_record", "consumed_record")), None)
                            level = pin["argument"]
                            need(callee_param is not None and
                                 callee_param.get("container") == caller_param.get("container") and
                                 callee_param.get("first_member") == caller_param.get("first_member"),
                                 prefix + "the callee's record is the caller's (container and first member)")
                            checks.append("the callee's record is the caller's (container and first member)")
                            need(((callee_param.get("path") or {}).get("steps") or []) ==
                                 ((caller_param.get("path") or {}).get("steps") or [])[level:],
                                 prefix + "the callee's access path is the caller's path from the call's level")
                            checks.append("the callee's access path is the caller's path from the call's level")
                            need(all(dict(a, level=a["level"] + level) in (caller_param.get("accesses") or [])
                                     for a in callee_param.get("accesses") or [] if a.get("access") == "write"),
                                 prefix + "every member write of the callee is declared by the caller at the composed "
                                          "level")
                            checks.append("every member write of the callee is declared by the caller at the composed "
                                          "level")
                            caller_rows = set(lowered["trust"]) | {"no external interference with tracked allocations"}
                            for row in provider_receipt.get("requires") or []:
                                at = row.find("=crust.entry.")
                                disposition, reason = "discharged", None
                                if at < 0:
                                    if row in caller_rows:
                                        reason = "subsumed: identical caller premise"
                                    elif "=crust.provider.byte_source." in row or "=crust.provider.size:" in row:
                                        # a callee input premise (its formal's region or size), for the call's
                                        # argument: propagated, not discharged
                                        disposition = "propagated"
                                        reason = ("%s [inherited via the direct call of %s (target %d) at access-path "
                                                  "level %d; a callee input premise, for the call's argument]" % (
                                                      row, pin["function"], pid, level))
                                    else:
                                        need(False, "an unaccounted-for premise of direct callee %s: %s" % (
                                            pin["function"], row[:120]))
                                else:
                                    key = row[at + len("=crust.entry."):].split(" ")[0]
                                    cls, num = key[:1], key[1:]
                                    if cls == "E" and num.isdigit():
                                        reason = ("admission: interfaceClosure" if int(num) in (11, 12) else
                                                  "admission: closureAt" if int(num) in (8, 9) else
                                                  "admission: entryMatchesEntry, closureAt, permissionOk")
                                    elif cls == "P" and num.isdigit():
                                        reason = "composition: P%d" % (int(num) + level)
                                    elif key == "I1":
                                        reason = "identity: caller I1"
                                    elif key == "N1":
                                        reason = "subsumed: caller N1"
                                    elif key == "T1":
                                        reason = "subsumed: caller T1"
                                    elif cls in ("W", "C") and num.isdigit():
                                        disposition = "propagated"
                                        reason = ("%s [inherited via the direct call of %s (target %d) at access-path "
                                                  "level %d; instantiated key %s%d]" % (row, pin["function"], pid, level,
                                                                                        cls, int(num) + level))
                                    else:
                                        need(False, "an unaccounted-for premise of direct callee %s: %s" % (
                                            pin["function"], key))
                                if disposition == "propagated":
                                    inherited_premises.append(reason)
                                premise_record.append({"premise": row, "disposition": disposition,
                                                       "reason": "propagated" if disposition == "propagated" else reason})
                        provider_ir = provider_receipt["lowering"]["ir"]
                        if provider_receipt.get("kernel_ir") is not None:
                            # M1: a callee with dependencies of its own, embedded with them (its kernel graph:
                            # reported by digest and, its embedded blocks removed, its pinned verified graph)
                            k, flat, depth_ = provider_receipt["kernel_ir"], [], 0
                            for t in k.splitlines():
                                if t.startswith("provider "):
                                    depth_ += 1
                                elif t == "end_provider" and depth_:
                                    depth_ -= 1
                                elif not depth_:
                                    flat.append(t)
                            need(hashlib.sha256(k.encode()).hexdigest() == provider_receipt.get("kernel_graph_sha256")
                                 and "".join(x + "\n" for x in flat) == provider_ir + (
                                     "" if provider_ir.endswith("\n") or not provider_ir else "\n"),
                                 "provider %d's embedded graph is not its verified graph with its dependencies" % pid)
                            provider_ir = k
                        embedded += "provider %d%s\n%s%send_provider\n" % (pid, " direct" if pid in call_pins else "",
                                                                          provider_ir,
                                                                          "" if provider_ir.endswith("\n") else "\n")
                        dispatch_providers.append({
                            "id": pid, "slot": slot_of.get(pid), "function": pin["function"], "linkage": pin["linkage"],
                            "source": str(where), "source_sha256": provider_receipt["source_correspondence"]["source_sha256"],
                            "graph_sha256": provider_receipt["source_correspondence"]["graph_sha256"],
                            "contracts_sha256": provider_receipt.get("contracts_sha256"),
                            "effective_contracts_sha256": provider_receipt.get("effective_contracts_sha256"),
                            "status": provider_receipt["status"], "binding": checks,
                            "kind": "direct" if pid in call_pins else "interface", "premises": premise_record,
                            "provenance": ("a direct call of the pinned definition (its identity bound by the nine "
                                           "checks); the callee's own verification is mechanically established in its "
                                           "unit") if pid in call_pins else
                                          ("the slot's binding to this provider is the E11 entry premise (imported), "
                                           "not established here; the provider's own verification is mechanically "
                                           "established in its unit")})
                    if embedded:
                        at = kernel_ir.find("\nblock 0\n")
                        need(at >= 0, "caller graph has no first block")
                        kernel_ir = kernel_ir[:at + 1] + embedded + kernel_ir[at + 1:]
                    checked = subprocess.run([args.kernel],input=kernel_ir,text=True,capture_output=True,timeout=30)
                    if checked.returncode == 1:
                        raise Violation(checked.stderr[:500])
                    need(checked.returncode == 0 and checked.stdout == "native-invocation-checked\n",
                         "native invocation refused: " + checked.stderr[:500])
                    trust_lines = sorted(lowered["trust"])
                    inherited_lines = inherited_premises  # M1: appended after the caller's own premises
                    if provider_row["effect"] in ("consumed_record", "borrowed_record"):
                        # The entry premises are derived from the contract's entry object; lowering
                        # must report exactly the premises that object determines (no omission).
                        import entry_premises
                        formals = [p.get("name") for d in ast.get("inner", []) if d.get("kind") == "FunctionDecl"
                                   and d.get("name") == args.admit_function and any(
                                       i.get("kind") == "CompoundStmt" for i in d.get("inner", []))
                                   for p in d.get("inner", []) if p.get("kind") == "ParmVarDecl"]
                        need(len(formals) == 1 + len(provider_row["parameter"].get("inputs", [])) +
                             len(provider_row["parameter"].get("values", [])),  # E2: value formals
                             "consumed-record provider needs exactly one named formal")
                        record_bytes = (correspondence.get("consumed_record") or correspondence["borrowed_record"])["record_bytes"]
                        entry = {k: v for k, v in provider_row["parameter"].items() if k != "receiver"}
                        try:
                            trust_lines = entry_premises.validate(trust_lines, args.admit_function, formals[0], entry,
                                                                  record_bytes)
                        except entry_premises.Incomplete as gap:
                            need(False, str(gap))
                    proof = replay_invocation(args.lean.resolve(),kernel_ir)
                    result.update(status="verified_with_trust",ownership="native-invocation-checked",witness=proof,
                                  contract_binding="bound",source_correspondence=correspondence,lowering=lowered,
                                  requires=trust_lines + [derived_alignment.premise(b) for b in bindings] +
                                           ["no external interference with tracked allocations"] + inherited_lines,
                                  ensures=(["every path returns NULL with nothing live, or the address of the constructed "
                                            "record's first member, carrying the ownership of the record and its owned child",
                                            "a successful exit satisfies every exit premise: the record is the whole "
                                            "allocation from the premised instance with its premised alignment; its descriptor "
                                            "member references the instance's storage; its owned child is installed, captured "
                                            "from the instance with a positive extent, and related to the extent member, which "
                                            "holds exactly that extent",
                                            "these exit premises are E1-E7 of the consumed-record provider entry contract "
                                            "except that alignment holds only through the declared allocator guarantee; "
                                            "no production call sequence or lifecycle is established"]
                                           if provider_row["effect"] == "exported_record" else
                                           ["every entry resource (the consumed record and any child it owns) is released "
                                            "on every feasible exit, under the stated entry premises",
                                            "each release names the live base, the instance designated by the record's "
                                            "descriptor member and the captured extent (for the child, the premised extent member)",
                                            "no member of the record is read after the record is released",
                                            "the entry premises are not established here; callers must establish them"]
                                           if provider_row["effect"] == "consumed_record" else
                                           ["at every normal return the lent record is given back in its entry "
                                            "lifetime, with its entry evidence, its descriptor member designating "
                                            "the instance and its owned child installed and related (or, where the "
                                            "entry admits it, null): checked on the actual exit state",
                                            "nothing else is live and no loan is outstanding at return",
                                            *(["every cell of the record is unchanged (shared receiver)"]
                                              if provider_row["parameter"].get("mode") == "shared" else []),
                                            "the entry premises are not established here; callers must establish them",
                                            *__import__("entry_premises").exit_ensures(provider_row["parameter"])]
                                           if provider_row["effect"] == "borrowed_record" else
                                           ["every acquired allocation is released on every feasible exit",
                                            "each release names the live base, the captured extent and the acquiring instance"]),
                                  **({"evidence_class": "production-function provider under explicit entry premises; "
                                                        "not lifecycle evidence"}
                                     if provider_row["effect"] == "consumed_record" else
                                     {"evidence_class": "production-function provider of a borrowed receiver under "
                                                        "explicit entry premises; not a call sequence, dispatch or "
                                                        "lifecycle"}
                                     if provider_row["effect"] == "borrowed_record" else
                                     {"evidence_class": "production-function factory under explicit formal premises; "
                                                        "successful exit established, not lifecycle evidence"}
                                     if provider_row["effect"] == "exported_record" else {}),
                                  arithmetic="no_whole_cfg_arithmetic_claim",
                                  production_analysis_tokens_sha256=token_digest,contracts_sha256=sha(supplied_contract))
                    if interface_facts is not None:
                        result["interface_binding"] = interface_facts
                    if dispatch_providers:
                        result["ensures"] = list(result["ensures"]) + [
                            "each dispatch is applied through its bound provider's summary, derived from the provider's verified normal returns in its own unit: every normal-return outcome is covered; no termination of the provider, no abnormal exit, and no equality between invocations is claimed or assumed"]
                        result.update(dispatch_providers=dispatch_providers, kernel_ir=kernel_ir,
                                      dependency_tree=dependency_tree,
                                      kernel_graph_sha256=hashlib.sha256(kernel_ir.encode()).hexdigest())
                elif configured and any(r["function"] == args.admit_function and r["effect"] == "scalar_function"
                                        for r in json.loads(contract_bytes)):
                    from typed_memory_correspondence import check as compare_memory
                    from witness import replay_invocation
                    lowered = tx.lowered[args.admit_function]
                    entry_decl, = [r for r in json.loads(contract_bytes) if r["function"] == args.admit_function]
                    local_bindings = {}
                    correspondence = compare_memory(tx, ast, source, args.admit_function, lowered["ir"],
                                                     declarations=json.loads(contract_bytes),local_bindings=local_bindings)
                    if isinstance(entry_decl["parameter"],dict):
                        need(args.expect_return is None, "caller result predicate requires a caller")
                        child = "consume_member" in entry_decl["parameter"]
                        if child:
                            from witness import replay_child_provider
                            proof = replay_child_provider(args.lean.resolve(),lowered["ir"],correspondence)
                        else:
                            from witness import replay_write_provider
                            proof = replay_write_provider(args.lean.resolve(),lowered["ir"])
                        result.update(status="verified_provider",ownership="parametric_provider_checked",witness=proof,
                                      caller_discharge="not_established",
                                      requires=["live exclusive receiver, compatible typed record with a cell vector and coherent lifetime history",
                                                "captured extent and allocator guarantee satisfy configured record layout",
                                                "valid scalar argument and no external interference"],
                                      ensures=["executed store of scalar argument to selected member",
                                               "void return" if entry_decl["parameter"].get("return") == "void" else "returns the scalar argument",
                                               "ownership, receiver lifetime, sibling cells and unrelated allocations preserved"],
                                      contract_binding="bound",source_correspondence=correspondence,lowering=lowered,
                                      production_analysis_tokens_sha256=token_digest,contracts_sha256=sha(supplied_contract))
                        if child:
                            result.update(requires=["compatible receiver storage with sufficient captured extent and guaranteed alignment, exclusive loan and source-installed designated child",
                                                    "live child base in the linked ISO C release family, captured allocation evidence",
                                                    "explicit child consumption authority, no conflicting permissions or descendant owners",
                                                    "coherent allocation history and no external interference"],
                                          ensures=["void return and retirement of the designated child",
                                                   "dependent dormant descriptors invalidated, receiver and sibling ownership preserved"])
                        print(json.dumps(result))
                        return 0
                    kernel_cmd = [args.kernel] if args.expect_return is None else [args.kernel,"--expect-return",str(args.expect_return)]
                    checked = subprocess.run(kernel_cmd,input=lowered["ir"],text=True,capture_output=True,timeout=30)
                    if checked.returncode == 1:
                        raise Violation(checked.stderr[:500])
                    need(checked.returncode == 0 and checked.stdout == "native-invocation-checked\n",
                         "native invocation refused: " + checked.stderr[:500])
                    relational = any(r["function"] in local_bindings and isinstance(r["parameter"],dict)
                                     and "consume_member" in r["parameter"] for r in json.loads(contract_bytes))
                    proof = None if relational else replay_invocation(args.lean.resolve(),lowered["ir"])
                    result.update(status="verified_with_trust",ownership="native-invocation-checked",witness=proof,
                                  contract_binding="bound",source_correspondence=correspondence,lowering=lowered,
                                  requires=(["linked allocator and release implement the ISO C allocation contract",
                                             "no external interference"] if lowered["trust"] else []),arithmetic="no_whole_cfg_arithmetic_claim",
                                  production_analysis_tokens_sha256=token_digest,contracts_sha256=sha(supplied_contract))
                    methods = [r for r in json.loads(contract_bytes) if r["effect"] == "scalar_function" and
                               isinstance(r["parameter"],dict) and r["function"] in local_bindings]
                    if methods:
                        need(len(methods) == len(local_bindings) == 1, "unsupported provider composition")
                        method, = methods
                        name = method["function"]
                        provider_ast,provider_dependencies = tx.parse(source,args.audit,[name],
                            function_contracts=json.dumps([method]).encode(),literal_array_bounds=True,
                            layout_operands=True,resource_operands=True)
                        need(provider_dependencies == dependencies, "provider dependency inventory differs from caller")
                        provider = tx.lowered[name]["ir"]
                        provider_correspondence = compare_memory(tx,provider_ast,source,name,provider,declarations=[method])
                        options = dict(caller_graph=lowered["ir"],entry=local_bindings[name],expected_return=args.expect_return)
                        if relational:
                            from witness import replay_child_provider
                            need(provider_correspondence["record_offset"] == correspondence["record_offset"] and
                                 provider_correspondence["field_offset"] == correspondence["field_offset"],
                                 "caller and provider select different declarations in the source snapshot")
                            modular = replay_child_provider(args.lean.resolve(),provider,
                                provider_correspondence,**options)
                            result["witness"] = modular
                        else:
                            from witness import replay_write_provider
                            modular = replay_write_provider(args.lean.resolve(),provider,**options)
                        result.update(caller_discharge="checked_at_every_reachable_call",
                                      modular_application=modular,provider_function=name,
                                      provider_correspondence=provider_correspondence)
                elif configured:
                    lowered = tx.lowered[args.admit_function]
                    graph = lowered["ir"].encode()
                    from standalone_correspondence import check as compare_body, external_consumptions
                    correspondence = compare_body(ast, args.admit_function, json.loads(contract_bytes), lowered["ir"])
                    if any("permissions" in row for row in rows):
                        need(correspondence.startswith("straight-line"), "incomplete standalone effect correspondence")
                    assumptions = external_consumptions(ast, args.admit_function, json.loads(contract_bytes), lowered["trust"])
                    checked = subprocess.run([args.kernel], input=graph, capture_output=True)
                    if checked.returncode == 1:
                        raise Violation(checked.stderr.decode()[:500])
                    need(checked.returncode == 0, "ownership check refused: " + checked.stderr.decode()[:500])
                    proof = replay(args.lean.resolve(), args.kernel.resolve(), {args.admit_function:
                                   {"ir": lowered["ir"], "ir_sha256": sha(graph)}})
                    result.update(status="verified_with_trust" if assumptions else "verified",
                                  external_assumptions=assumptions,
                                  ownership="checked", witness=proof, arithmetic="no_source_arithmetic_claim",
                                  contracts_sha256=sha(supplied_contract), production_analysis_tokens_sha256=token_digest, lowering=lowered, source_correspondence=correspondence,
                                  requires=["distinct live unborrowed default-family allocation bases without children",
                                            "each named shared argument supplies a distinct live readable shared permission for the entire call",
                                            "other pointer inputs are valid and independent of consumed allocations"],
                                  external_effects="contracted callees consume only designated owners, no retention or other effects")
                if args.expect_return is not None:
                    need(result.get("modular_application",{}).get("all_returns") == args.expect_return,
                         "requested return predicate requires a composed caller")
                if args.shared_return_from is not None:
                    need(args.shared_return_from == 0 and tx.direct_returns[str(source)].get(args.admit_function) == 0,
                         "declared borrowed return was not established by the whole provider body")
                    result["borrowed_return"] = {"source_parameter": 0, "permission": "shared",
                                                 "evidence": "direct_return_of_bound_parameter",
                                                 "requires": ["live_shared_permission_for_argument_0"],
                                                 "ensures": ["result_is_argument_0",
                                                             "result_lifetime_bounded_by_input_loan"]}
                    result["status"] = "verified_borrowed_return"
            finally:
                tx.close()
        else:
            need(args.shared_return_from is None, "borrowed-return overlay requires a selected function")
            need(args.expect_return is None, "caller result predicate requires a selected caller")
            need(args.client and args.contracts, "verification requires --client and --contracts")
            result = check(args)
    except (ValueError,TypeError,IndexError,KeyError,OSError,subprocess.SubprocessError,RecursionError) as error:
        status="rejected" if isinstance(error,Violation) else "unsupported"
        refusal = {"status":status,"reason":str(error)}
        if BINDINGS:
            refusal["alignment_binding"] = BINDINGS  # the alignment bound before the refusal
        print(json.dumps(refusal))
        return 1 if status=="rejected" else 2
    except ModelIdentityError as error:
        # The Lean model or toolchain identity could not be established: no
        # verification judgment was reached, so this is never a rejection.
        print(json.dumps({"status":"unsupported","failure":"infrastructure","reason":str(error)}))
        return 2
    except Exception as error:
        # Any other unexpected failure is likewise not a verdict. Exit status 1 is
        # reserved for a semantic rejection (a Violation).
        print(json.dumps({"status":"unsupported","failure":"internal",
                          "reason":f"{type(error).__name__}: {error}"}))
        return 2
    if EFFECTIVE and isinstance(result, dict):
        result["effective_contracts_sha256"] = EFFECTIVE[0]
    print(json.dumps(result,sort_keys=True))
    return 0

if __name__=="__main__":
    raise SystemExit(main())
