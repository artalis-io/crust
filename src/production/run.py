"""Link checked ownership summaries from frozen production translation units."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import sys

from abi import public_abi
from translation import Translation, sha
from verify import verify, ObligationFailure


def unique(items):
    result = {}
    for key,value in items:
        if key in result:
            raise ValueError("duplicate overlay key")
        result[key] = value
    return result


def analyze(config, clang, kernel, audit):
    from client import check_client
    sources = [path for path,_ in config.provider] + [config.client[0]] + ([config.allocator_source] if config.allocator_source else [])
    tx = Translation(clang,sources,config.include,config.headers,config.system)
    try:
        overlays = []
        for _,overlay_file in config.provider:
            raw = Path(overlay_file).read_bytes()
            if len(raw)>16384: raise ValueError("oversized overlay")
            overlays.append((raw,json.loads(raw,object_pairs_hook=unique)))
        if config.parser_entry and not config.forwarder:
            raise ValueError("parser entry requires a verified forwarding callback")
        client_ast, client_deps = tx.parse(config.client[0],audit,
            [config.client[1],*([config.parser_entry] if config.parser_entry else []),*[spec["factory"] for _,spec in overlays]])
        method = None
        if config.method:
            if len(overlays) != 1 or not config.allocator_source:
                raise ValueError("mutable admission currently requires one provider and a checked allocator TU")
            data = Path(config.method[0]).read_bytes()
            if len(data) > 8192:
                raise ValueError("oversized method overlay")
            method = json.loads(data,object_pairs_hook=unique)
            if (not isinstance(method,dict) or set(method) != {"target","member","used","limit","resize"}
                or not all(isinstance(v,str) and re.fullmatch(r"[A-Za-z_]\w*",v) for v in method.values())
                or config.method[1] not in {"unrestricted","positive-limit","representable-append"}):
                raise ValueError("invalid mutable method specification or precondition")
        contracts, reports = {}, []
        wrappers = {}
        linked_evidence = []
        for (path,_),(overlay_bytes,overlay) in zip(config.provider,overlays):
            roles = ["factory","destructor","allocator_validation","allocate","release"]
            ast,deps = tx.parse(path,audit,[overlay[k] for k in roles] + ([method["target"], method["resize"]] if method else []))
            factory = overlay["factory"]
            if factory in contracts:
                raise ValueError("duplicate linked factory")
            abi = public_abi(ast,factory)
            # Compare the effective AST, including field order and nested typedefs.
            required_abi = public_abi(ast,factory,result_only=True) if config.forwarder else abi
            if public_abi(client_ast,factory,result_only=bool(config.forwarder)) != required_abi:
                raise ValueError("incompatible public ABI across translation units: " + factory)
            if config.allocator_source:
                from allocator import verify_allocator
                primitives = [overlay["allocate"],overlay["release"]]
                if method:
                    primitives.append(method["resize"])
                wrapper_ast, wrapper_deps = tx.parse(config.allocator_source,audit,primitives)
                for primitive in primitives:
                    if public_abi(ast,primitive) != public_abi(wrapper_ast,primitive):
                        raise ValueError("incompatible allocator ABI: " + primitive)
                wrappers[factory] = {"source":str(Path(config.allocator_source).resolve()),
                                     "dependencies":wrapper_deps,
                                     "effects":verify_allocator(wrapper_ast,overlay,method["resize"] if method else None)}
            report = verify(ast,overlay,method)
            report["release_operand_audit"] = tx.validate_release_effects(path,ast,overlay,report)
            method_contract = {}
            if method:
                from method import check_method
                method_proof = check_method(ast,dict(overlay,mutable_method=method),config.method[1],
                                            size_bits=tx.size_width())
                evidence_args = {p["mutable_invariant"]["limit_argument"] for p in report["paths"]
                                 if isinstance(p.get("mutable_invariant"),dict)}
                if len(evidence_args) != 1:
                    raise ValueError("no uniform public limit argument")
                method_contract = {"mutable_method":{"member":method["member"],"limit_argument":evidence_args.pop(),
                                    "precondition":config.method[1],"permission":"exclusive",
                                    "size_bits":tx.size_width(), **({"initial_length_bound":0,
                                    "length_bound_on_either_return":"entry_bound + input_count"}
                                    if config.method[1] == "representable-append" else {})}}
                report["method_proof"] = method_proof
                report["method_overlay_sha256"] = sha(data)
                report["post_method_destructor_witnesses"] = len(report["post_method_checks"])
            evidence = report.pop("package_checks")
            if not evidence:
                raise ValueError("no successful checked package export")
            for record in evidence + report.pop("post_method_checks",[]):
                checked = subprocess.run([kernel],input=record,text=True,capture_output=True,timeout=5)
                if checked.returncode or checked.stdout != "verified\n":
                    raise ValueError("package kernel rejected evidence: " + checked.stderr[:512])
                linked_evidence.append(f"factory {factory}\n" + record + "end_factory\n")
            contracts[factory] = {**method_contract,"signature":abi["signature"],"interface":report["interface"],
                                  "destructor_member":report["destructor_member"]}
            report.update(source=str(Path(path).resolve()), dependencies=deps,
                          overlay_sha256=sha(overlay_bytes), public_abi_sha256=sha(json.dumps(abi,sort_keys=True).encode()),
                          package_checks_verified=len(evidence))
            if config.forwarder:
                report["forwarder_link"] = {"comparison":"factory signature and transitive result interface ABI",
                    "sha256":sha(json.dumps(required_abi,sort_keys=True).encode())}
            reports.append(report)
        if config.forwarder:
            from caller import check_forwarder
            spec_bytes = Path(config.forwarder).read_bytes()
            if len(spec_bytes) > 8192:
                raise ValueError("oversized forwarding overlay")
            client = check_forwarder(client_ast, config.client[1], contracts,
                                     json.loads(spec_bytes, object_pairs_hook=unique))
            if config.parser_entry:
                from parser_entry import check_entry
                client["entry_prefix"] = check_entry(client_ast,config.parser_entry,client)
            client["overlay_sha256"] = sha(spec_bytes)
        else:
            client = check_client(client_ast,config.client[1],contracts)
            client_ir = client.pop("client_ir")
            replay = subprocess.run([kernel,"--client"],input="".join(linked_evidence) + client_ir,
                                    text=True,capture_output=True,timeout=10)
            if replay.returncode or replay.stdout != "verified\n":
                raise ValueError("C++ linked-client replay rejected: " + replay.stderr[:512])
            client["client_ir_sha256"] = sha(client_ir.encode())
            client["post_states_replayed"] = client["checked_transitions"]
        if client["status"] != "verified_with_trust":
            raise ValueError("client did not discharge its interface obligations")
        scope = "factory, abstract client and destructor on normal return"
        if config.forwarder:
            scope = "conditional synchronous production forwarding with checked factory, method and destructor"
        elif method:
            scope = "factory, exclusive method, abstract client and destructor on normal return"
        return {"status":"verified_with_trust", "scope":scope,
                "configuration":tx.profile,"audited_ast_events":tx.audit_events,"validated_ast_operands":tx.operand_coverage,
                "include_probes":tx.include_probes,"verified_allocator_wrappers":wrappers,
                "assumed_primitives":{overlay["factory"]:{**({"nullable_resize":overlay["allocator_type"]+"."+wrappers[overlay["factory"]]["effects"]["resize"]["hook"]} if method else {}),"nullable_allocate":(overlay["allocator_type"]+"."+wrappers[overlay["factory"]]["effects"]["allocate"]["hook"] if config.allocator_source else overlay["allocate"]),
                      "sized_release":(overlay["allocator_type"]+"."+wrappers[overlay["factory"]]["effects"]["release"]["hook"] if config.allocator_source else overlay["release"])} for _,overlay in overlays},"providers":reports,"public_contracts":contracts,
                "client":dict(client, dependencies=client_deps,source=str(Path(config.client[0]).resolve())),
                "mutation_assumptions":([] if not method else [
                    "For a nonzero request the selected resize hook on null result preserves the original live allocation, extent and initialized prefix.",
                    "On nonnull result the hook consumes the old generation and returns its unique replacement in the same domain, preserving the smaller extent prefix even at the same address.",
                    "The hook does not retain aliases, reenter, or change the parent or external input. Byte copy follows the selected C implementation.",
                ]),"trust":[
                    "The linked factory and public declarations correspond to these analyzed translation units and target ABI.",
                    "All input pointers evaluated by the admitted code are valid for their C uses. Allocator instances, contexts and hooks stay initialized and stable through the final release.",
                    "On success the allocation primitive returns fresh disjoint writable storage of the requested extent and suitable fundamental alignment. Failure returns null without a new obligation.",
                    "The release primitive consumes exactly its live allocation base, using the same allocator and size. Neither primitive retains a conflicting capability, reenters the client, nor exits nonlocally.",
                    "Opaque pointer-to-size conversion follows the selected target. Live allocations and the sealed interface receive no concurrent, signal or unverified alias mutation.",
                    "Only the certified client operations are exercised on the package. Other installed callbacks have no verification judgment from this check."
                ]}
    finally:
        tx.close()


def main(clang,kernel,audit):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider",nargs=2,action="append",required=True,metavar=("SOURCE","OVERLAY"))
    parser.add_argument("--client",nargs=2,required=True,metavar=("SOURCE","ENTRY"))
    parser.add_argument("-I","--include",action="append",default=[],help="project include search directory")
    parser.add_argument("--headers",action="append",default=[],help="additional header snapshot root for relative includes")
    parser.add_argument("--system",action="append",default=[],help="native system header search directory")
    parser.add_argument("--allocator-source",help="verify exact forwarding by linked sized allocator wrappers")
    parser.add_argument("--method",nargs=2,metavar=("OVERLAY","PRECONDITION"),
                        help="verify exclusive mutation using unrestricted, positive-limit or representable-append admission")
    parser.add_argument("--forwarder", metavar="OVERLAY", help="check a scoped forwarding callback in --client")
    parser.add_argument("--parser-entry", metavar="FUNCTION", help="also check the request installation prefix in the forwarding translation unit")
    config=parser.parse_args()
    try:
        report=analyze(config,clang,kernel,audit)
    except ObligationFailure as error:
        print(json.dumps({"status":"rejected","diagnostic":"CR853","reason":str(error)}))
        return 1
    except (ValueError,KeyError,TypeError,IndexError,OSError,RecursionError,subprocess.SubprocessError) as error:
        print(json.dumps({"status":"unsupported","diagnostic":"CR850","reason":str(error)}))
        return 1
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0
