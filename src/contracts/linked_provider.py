"""Rebuild both objects, resolve a direct provider, and replay the optional closed caller."""
import json
from pathlib import Path
import re
import subprocess

from link_compatibility import configured_interface, correspond, relocate_reader
from standalone_correspondence import check_inspection
from translation import sha
from witness import replay_function, model_environment, compile_model
import tempfile


def linked_definition(mapping, symbol):
    objects, rest = mapping.split("# Object files:\n")[1].split("# Sections:\n")
    files = dict(re.findall(r"^\[\s*(\d+)\] (.+)$", objects, re.M))
    symbols = rest.split("# Symbols:\n")[1].split("# Dead Stripped Symbols:")[0]
    matches = re.findall(r"^(0x[0-9A-Fa-f]+)\s+(0x[0-9A-Fa-f]+)\s+\[\s*(\d+)\] "
                         + re.escape("_" + symbol) + "$", symbols, re.M)
    if len(matches) != 1 or matches[0][2] not in files:
        raise ValueError("ambiguous linked definition")
    address, size, index = matches[0]
    return int(address, 16), int(size, 16), Path(files[index]).resolve(strict=True)


def check(tx, plugin, lean, caller, provider, entry, contract, *, kernel=None, expected_return=None):
    caller, provider = Path(caller).resolve(), Path(provider).resolve()
    symbol = contract["function"]
    if (caller == provider or entry == symbol or contract["linkage"] != "external" or
            contract["effect"] != "inspect_shared" or contract["evidence"] != "definition"):
        raise ValueError("unsupported provider binding")
    overlay = [dict(function=entry, linkage="external", effect="scalar_function", parameter=[], evidence="definition")]
    ast, caller_deps = tx.parse(caller, plugin, [entry], link_interface=symbol,
                                resource_operands=bool(kernel), layout_operands=bool(kernel),
                                function_contracts=json.dumps(overlay).encode() if kernel else None)
    incoming = configured_interface(tx, caller, ast, symbol)
    if kernel:
        from typed_memory_correspondence import check as check_caller
        tx.check_production_tokens(caller)
        tx.check_production_tokens(provider)
        module = tx.lowered[entry]
        check_caller(tx, ast, caller, entry, module["ir"], external=incoming)
        imports = module["unresolved_entries"]
        if set(imports) != {incoming["declaration"]}:
            raise ValueError("unresolved call does not name selected declaration")
        provider_entry = imports[incoming["declaration"]]
    else:
        # Restrict binary call-site matching to an unambiguous single return-call.
        # No inference from counts when there are multiple candidate call sites.
        fn, = [f for f in ast["inner"] if f.get("kind") == "FunctionDecl" and f.get("name") == entry]
        body, = [n for n in fn["inner"] if n["kind"] == "CompoundStmt"]
        def only(node, kind):
            children = node.get("inner", [])
            if len(children) != 1 or children[0]["kind"] != kind:
                raise ValueError("unsupported caller for binary call-site matching")
            return children[0]
        call = only(only(body, "ReturnStmt"), "CallExpr")
        target = call["inner"][0]
        if (target.get("castKind") != "FunctionToPointerDecay" or
                only(target, "DeclRefExpr")["referencedDecl"]["id"] != incoming["declaration"]):
            raise ValueError("call does not use imported declaration")
        pending = list(call["inner"][1:])
        while pending:
            node = pending.pop()
            if node["kind"] not in {"ImplicitCastExpr", "IntegerLiteral", "ParenExpr", "DeclRefExpr"}:
                raise ValueError("unsupported call argument for binary correspondence")
            pending.extend(node.get("inner", []))
    ast, provider_deps = tx.parse(provider, plugin, [symbol], link_interface=symbol,
                                  layout_operands=True, resource_operands=True,
                                  function_contracts=json.dumps([contract]).encode())
    exported = configured_interface(tx, provider, ast, symbol)
    members = correspond(incoming, exported)
    bound = tx.bound_inspections[symbol]
    check_inspection(ast, symbol, contract, bound, tx.layouts[str(provider)][symbol],
                     tx.integer_profile()["int"])
    ordinal = bound["ordinal"]
    if (bound["record_decl"] != exported["record_declaration"] or
            members[ordinal][1] != bound["field_decl"] or
            bound["offset_bits"] != exported["fields"][ordinal]["offset"] or
            exported["parameters"][bound["source"]] != "pointer-to-const-record"):
        raise ValueError("verified projection differs from exported interface")
    if not exported["target"].startswith("arm64-apple-"):
        raise ValueError("unsupported static link audit target")
    work = tx.work.resolve()
    for source, output in [(caller, "caller.o"), (provider, "provider.o")]:
        subprocess.run([*tx.compile_args(), "-O0", "-gline-tables-only" if kernel and source == caller else "-g0", "-fno-lto", "-c", source,
                        "-o", work / output], cwd=work, env=tx.env, check=True)
    sdk = subprocess.check_output(["/usr/bin/xcrun", "--sdk", "macosx", "--show-sdk-path"],
                                  cwd=work, env=tx.env, text=True).strip()
    linker = Path(subprocess.check_output(["/usr/bin/xcrun", "--find", "ld"],
                                          env=tx.env, text=True).strip()).resolve(strict=True)
    subprocess.run([tx.clang, "--no-default-config", "--ld-path=" + str(linker),
                    "-isysroot", sdk, "-target", exported["target"],
                    work / "caller.o", work / "provider.o", "-Xlinker", "-map", "-Xlinker",
                    work / "link.map", "-o", work / "program"], cwd=work, env=tx.env, check=True)
    mapping = (work / "link.map").read_text()
    start, size, owner = linked_definition(mapping, entry)
    destination, _, selected = linked_definition(mapping, symbol)
    if "# Arch: arm64\n" not in mapping or owner != work / "caller.o" or selected != work / "provider.o":
        raise ValueError("incorrect object selected at link")
    objdump = tx.clang.parent / "llvm-objdump"
    disassembly = subprocess.check_output([objdump, "-d",
                                          "--no-show-raw-insn", work / "program"],
                                         env=tx.env, text=True)
    branches = []
    for pc, op, operands in re.findall(r"^[ \t]*([0-9a-f]+):[ \t]+(\w+)[ \t]*([^\n]*)$", disassembly, re.M):
        if start <= int(pc, 16) < start + size:
            if op in {"bl", "blr"}:
                branches.append((int(pc, 16), op, operands.strip()))
    if kernel:
        # The source correspondence pass accounts for every executed operation.
        # This controlled image admits just one import site and the two ISO allocator calls.
        indirect = subprocess.check_output([objdump,"--macho","--indirect-symbols",work/"program"],
                                           env=tx.env,text=True)
        tables = indirect.split("Indirect symbols for (__TEXT,__stubs) ")
        if len(tables) != 2:
            raise ValueError("unavailable import stub table")
        stubs = {int(address,16): name for address,name in re.findall(
            r"^(0x[0-9a-fA-F]+)\s+\d+\s+(\w+)$",tables[1].split("Indirect symbols for")[0],re.M)}
        expected = {}
        for row in module["ir"].splitlines():
            words = row.split()
            if words[0] in ("call_local","try_alloc_sized","destroy_with"):
                site, = [int(w[1:]) for w in words if w.startswith("@")]
                if site in expected:
                    raise ValueError("ambiguous call sites on one source line")
                expected[site] = {"call_local":"_"+symbol,"try_alloc_sized":"_malloc","destroy_with":"_free"}[words[0]]
        symbols = subprocess.check_output([tx.clang.parent/"llvm-nm","-n",work/"caller.o"],
                                          env=tx.env,text=True)
        origin, = re.findall(r"^([0-9a-fA-F]+) T "+re.escape("_"+entry)+r"$",symbols,re.M)
        origin = int(origin,16)
        obj = subprocess.check_output([objdump,"-drl","--no-show-raw-insn",work/"caller.o"],env=tx.env,text=True)
        line = None
        relocations = {}
        for row in obj.splitlines():
            if marker := re.fullmatch(r"; (.+):(\d+)",row):
                line = int(marker[2]) if Path(marker[1]) == caller else None
            if target := re.fullmatch(r"\s*([0-9a-fA-F]+):\s+ARM64_RELOC_BRANCH26\s+(\w+)",row):
                offset = int(target[1],16)-origin
                if 0 <= offset < size:
                    relocations[offset] = (line,target[2])
        resolved = []
        for address,op,operand in branches:
            target = int(operand.split()[0],16)
            line,sym = relocations.pop(address-start,(None,None))
            if op != "bl" or line not in expected or expected.pop(line) != sym:
                raise ValueError("incorrect object call site or relocation")
            if sym == "_"+symbol and target == destination:
                resolved.append((address,op,operand))
            elif sym not in {"_malloc","_free"} or stubs.get(target) != sym:
                raise ValueError("incorrect linked call target")
        if expected or relocations or not resolved:
            raise ValueError("unaccounted source or object call site")
        branches = resolved
    elif len(branches) != 1 or branches[0][1] != "bl" or branches[0][2].split()[0] != hex(destination):
        raise ValueError("linked call does not directly reach verified input object")
    proof = replay_function(lean, bound)
    result = dict(provider=symbol, call_offset=branches[0][0] - start, source=provider_deps,
                call_offsets=[pc-start for pc,_,_ in branches], caller_source=caller_deps, profile=tx.profile, link_sdk=sdk,
                tool_digests={str(p): sha(p.read_bytes()) for p in (linker, objdump)},
                link_map_sha256=sha((work / "link.map").read_bytes()),
                contract=contract, provider_proof=proof, linked_objects={
                    file: sha((work / file).read_bytes()) for file in ("caller.o", "provider.o", "program")},
                member=exported["fields"][ordinal]["name"], cross_unit_import="closed")

    if kernel:
        caller_record = next(line.split()[1] for line in module["ir"].splitlines() if line.startswith("integer_record "))
        caller_decl = members[ordinal][0]
        caller_member, = [i for i,f in enumerate(incoming["fields"]) if f["declaration"] == caller_decl]
        field = incoming["fields"][caller_member]
        source_place = ["0",str(ordinal),"int",str(bound["width_bits"]),str(bound["offset_bits"])]
        target_place = [caller_record,str(caller_member),"int",str(field["width"]),str(field["offset"])]
        image = relocate_reader(module["ir"], provider_entry, bound["ir"], source_place, target_place)
        native = subprocess.run([kernel,*(["--expect-return",str(expected_return)] if expected_return is not None else [])], input=image, text=True, capture_output=True, timeout=30)
        if native.returncode or native.stdout != "native-invocation-checked\n":
            raise ValueError("native linked invocation refused: " + native.stderr)
        formal, ownership, model, env, _ = model_environment(lean)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            compiled = compile_model(lean, directory, formal, ownership, model, env)
            (directory/"Run.lean").write_text("import ResourceCFG\n")
            (directory/"provider.ir").write_text(bound["ir"])
            (directory/"image.ir").write_text(image)
            from lean_reference import run as reference_run
            checked, execution = reference_run(lean, compiled, directory, ["linked-invocation", "provider.ir", "image.ir",
                                               str(provider_entry), caller_record, str(caller_member),
                                               *([str(expected_return)] if expected_return is not None else [])],
                                               env, 60)
            if checked.returncode or checked.stdout != "accepted\n":
                raise ValueError("independent linked replay refused: " + checked.stdout + checked.stderr)
        if expected_return is not None:
            result["all_feasible_returns_equal"] = expected_return
        result.update(linked_lean_model=compiled.receipt(), linked_lean_execution=execution, cross_unit_import="checked", ownership="native-invocation-checked", caller_replay="accepted",
                      caller_graph=image, provider_graph=bound["ir"], provider_entry=provider_entry,
                      caller_graph_sha256=sha(image.encode()), caller_record=int(caller_record),
                      caller_member=caller_member, provider_record=0, provider_member=ordinal,
                      trust=[*module["trust"],"no unmodeled interfering writer", "controlled configured compile and link"])
    return result
