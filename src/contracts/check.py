"""Verify a native C11 producer and an independent client through one resource contract."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"admission"))
from translation import Translation, sha
from abi import ABI, body, tree
from lower import Lower
from schema import Schema, Violation, need
from witness import replay
from correspondence import check as check_correspondence, check_literal_extents, check_pruned_edges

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
                       if (f:=spec.fields[name])["kind"]=="scalar"]
        expected = [(size,i,n) for i,n in obligations] if lower.open else []
        declared = [(w[2],int(w[4]),int(w[5])) for line in ir.splitlines()
                    if (w:=line.split())[0]=="scalar_term" and w[3]=="invariant" and len(w)==6]
        need(sorted(declared)==sorted(expected),"typed entry scalar invariant differs from resource contract")
        # In this contract version each owned_array stores pointers. Its entry
        # count bound comes from the resource contract and native element width.
        fields = [line.split()[1:] for line in ir.splitlines() if line.startswith("scalar_field ")]
        relations = [line.split()[2] for line in ir.splitlines() if line.startswith("extent_relation ")]
        need(sorted(fields) == sorted([slot, str(profile["pointer_bytes"])] for slot in relations)
             and len(fields) == (sum(f["kind"] == "owned_array" for f in spec.fields.values()) if lower.open else 0),
             "typed entry count bound differs from native element extent")
        # The external postcondition is fixed before proof discovery. Compare every
        # declaration, including absent/extra ones, against the ABI/ownership schema.
        results=[row.split() for row in ir.splitlines() if row.startswith(("scalar_result ","scalar_value "))]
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
                expected_results.append(["scalar_result",str(owned_ids[name]),str(order.index(count)),str(profile["pointer_bytes"])])
            expected_results.extend(["scalar_value",str(i),size,str(f["equals"])] for i,(name,_) in enumerate(abi.layout)
                                    if (f:=spec.fields[name])["kind"]=="scalar")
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
            operation = {"allocate_nullable":"try_alloc_with","release":"destroy_with","replace_positive":"try_replace"}[effect["effect"]]
            effects[name] = (operation, lower.families[effect["family"]])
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
    coverage = (check_correspondence(ir, lower.evidence, ast, selected, effects, metadata)
                if metadata else check_correspondence(ir, lower.evidence, ast, selected, effects))
    coverage["pruned_scalar_edges"] = check_pruned_edges(ir, lower.side_conditions, lower.affine_evidence)
    if spec.version == 4 and role == "construct":
        from init_correspondence import validate_byte_stores
        fields={ident:lower.children[field["name"]] for ident,field in abi.fields.items() if field["name"] in lower.children}
        coverage["extent_values"]=check_literal_extents(ir,lower.evidence,ast,entry,tx.scalar_constants[k][entry])
        coverage["byte_stores"]=validate_byte_stores(ast,entry,ir,lower.evidence,fields)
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
    kernel=args.kernel.resolve(strict=True)
    audit=args.audit
    if audit is None:
        candidates=list((kernel.parent.parent/"admission").glob("libcrust-admission-audit.*"))
        need(len(candidates)==1,"supply the qualified audit binary using --audit")
        audit=candidates[0]
    sources=[args.source.resolve(strict=True),args.client.resolve(strict=True)]
    need(all(p.is_file() for p in sources), "expected regular C source files")
    need(sources[0]!=sources[1],"expected separate client and producer translation units")
    tx=Translation(args.clang,sources,args.include,[],args.system)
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
        semantic_model = "crust-ir 1 with allocator-tagged aggregate results"
        if "mutate" in additions:
            semantic_model = "crust-ir 1 with opened aggregates, positive-size replacement and extent relations"
        elif verified_drop:
            semantic_model += " and checked aggregate discharge"
        if getter:
            semantic_model = "crust-ir 1 with sized nullable creation, initialized-byte writes, checked prefix export and call-site composition"
        entries = {"constructor": p, **additions,"client": c}
        proof = replay(args.lean.resolve(strict=True), kernel, entries) if args.lean else {"scope": "not requested"}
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
                                                  **({"initialized_bytes_at_getter":getter["bytes"]} if getter else {}),
                                                  "evidence":"verified_definition","cfg_sha256":p["ir_sha256"]},
                                   "consumer":{"name":consume,"effect":"discharge_sealed_owner","definition_visible":visible_drop,"evidence":"verified_definition" if verified_drop else "assumed"},
                                   "exclusive_methods":([{"name":spec.roles["mutate"],"evidence":"verified_definition",
                                        "success":"restores_closed_invariant","failure":"preserves_allocation_and_extent"}] if "mutate" in additions else [])},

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
                               *([] if verified_drop else ["assumed package consumer discharges all required owners without escape"])]},
                "kernel_sha256":hashlib.sha256(kernel.read_bytes()).hexdigest(),"audit_sha256":sha(audit.read_bytes()),
                "correspondence":"native declarator, operand and branch checks; C-to-CFG refinement remains trusted"}
    finally:
        tx.close()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("source","client","contracts","clang","kernel"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--lean",type=Path,help="independently replay both CFG witnesses with Lean 4.19.0")
    parser.add_argument("--audit",type=Path)
    parser.add_argument("--dump-dir",type=Path)
    parser.add_argument("-I",dest="include",action="append",default=[])
    parser.add_argument("--system",action="append",default=[])
    args=parser.parse_args()
    try:
        result=check(args)
    except (ValueError,TypeError,IndexError,KeyError,OSError,subprocess.SubprocessError,RecursionError) as error:
        status="rejected" if isinstance(error,Violation) else "unsupported"
        print(json.dumps({"status":status,"reason":str(error)}))
        return 1 if status=="rejected" else 2
    print(json.dumps(result,sort_keys=True))
    return 0

if __name__=="__main__":
    raise SystemExit(main())
