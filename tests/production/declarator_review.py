"""Independent real-source regressions for effects erased from Clang JSON."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("clang")
    parser.add_argument("audit_plugin")
    parser.add_argument("keel", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    real_relative = Path("src/protocols/http/http_body_reader_buffer.c")
    provider = (args.keel / real_relative).read_text()
    client = (root / "tests/production/reader_client.c").read_text()
    signature = "KlHttpBodyReader *kl_http_body_reader_buffer(KlAllocator *alloc,"
    destructor = "static void buf_destroy(KlHttpBodyReader *self) {"
    client_entry = "void consume_reader(KlAllocator *allocator,"
    hidden = "extern int hidden_effect(void);\n"
    macro = ('#pragma clang diagnostic ignored "-Wvla"\n'
             '#define OWNER_PARAM(T,x) T x[hidden_effect()]\n')
    cases = [
        ("provider control", provider, True, ["buf_destroy", "kl_http_body_reader_buffer"]),
        ("factory VLA", provider.replace(signature,hidden+signature.replace(
            "KlAllocator *alloc", "KlAllocator alloc[hidden_effect()]")), False,
         ["kl_http_body_reader_buffer"]),
        ("destructor VLA", provider.replace(destructor,hidden+destructor.replace(
            "KlHttpBodyReader *self", "KlHttpBodyReader self[hidden_effect()]")), False, ["buf_destroy"]),
        ("macro and suppressed warning", provider.replace(signature,hidden+macro+signature.replace(
            "KlAllocator *alloc", "OWNER_PARAM(KlAllocator,alloc)")), False, ["kl_http_body_reader_buffer"]),
        ("adjusted function parameter", "void probe(void callback(void)) {(void)callback;}", False, ["probe"]),
        ("ordinary object alignment", "struct S { char v; }; struct S *probe(void *x) { return x; }",
         True, ["probe"]),
        ("alignment inherited from a member",
         "struct S { _Alignas(256) char v; }; struct S *probe(void *x) {return x;}",
         False, ["probe"]),
        ("alignment inherited from a typedef",
         "typedef char A __attribute__((aligned(256))); A *probe(void *x) { return x; }",
         False, ["probe"]),
        ("client control", client, True, ["consume_reader"]),
        ("client VLA", client.replace(client_entry,hidden+client_entry.replace(
            "KlAllocator *allocator", "KlAllocator allocator[hidden_effect()]")), False, ["consume_reader"]),
        ("client assembly", client + '\n__asm__("");\n', False, ["consume_reader"]),
    ]
    sdk = (["-isysroot", subprocess.check_output(["xcrun","--show-sdk-path"],text=True).strip()]
           if sys.platform == "darwin" else [])
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        src = temp / real_relative
        src.parent.mkdir(parents=True)
        shutil.copy(args.keel / "src/allocator_validate.h", temp / "src/allocator_validate.h")
        for label, contents, accepted, names in cases:
            src.write_text(contents)
            command = [args.clang, "--no-default-config", "-std=c11", "-pedantic-errors", "-Werror",
                       *sdk, "-I" + str((args.keel / "include").resolve()),
                       "-fsyntax-only", "-Xclang", "-load", "-Xclang", args.audit_plugin,
                       "-Xclang", "-add-plugin", "-Xclang", "crust-production-audit"]
            for arg in [str(temp / "audit.json"), *names]:
                command += ["-Xclang","-plugin-arg-crust-production-audit","-Xclang",arg]
            proc = subprocess.run([*command, src], capture_output=True,text=True)
            if accepted != (proc.returncode == 0) or (not accepted and "CR851" not in proc.stderr):
                raise SystemExit(f"{label}: expected {'accept' if accepted else 'CR851'}; "
                                 f"clang returned {proc.returncode}\n{proc.stderr}")
        # The one-token change preserves all audited operation kinds and offsets.
        # Only interpreting the actual member operand distinguishes these paths.
        sys.path.insert(0, str(root / "src/production"))
        from verify import verify, ObligationFailure
        overlay = json.loads((root / "src/production/keel.json").read_text())
        reports = []
        original = "kl_free(br->alloc, br->data, br->cap)"
        if provider.count(original) != 1:
            raise AssertionError("release mutation must replace one operand")
        for valid, contents in ((True,provider), (False,provider.replace(original,original.replace("cap","len")))):
            src.write_text(contents)
            args_audit = []
            for arg in [str(temp / "audit.json"), "buf_destroy", "kl_http_body_reader_buffer"]:
                args_audit += ["-Xclang","-plugin-arg-crust-production-audit","-Xclang",arg]
            dump = subprocess.check_output([args.clang,"--no-default-config","-std=c11","-pedantic-errors",
                "-Werror",*sdk,"-I" + str((args.keel / "include").resolve()),"-fsyntax-only",
                "-Xclang","-load","-Xclang",args.audit_plugin,"-Xclang","-add-plugin","-Xclang",
                "crust-production-audit",*args_audit,"-Xclang","-ast-dump=json",src])
            reports.append(json.loads((temp / "audit.json").read_text())["events"])
            try:
                verify(json.loads(dump), overlay)
            except ObligationFailure as error:
                if valid or "release allocator or size mismatch" not in str(error):
                    raise
            else:
                if not valid:
                    raise AssertionError("member substitution escaped the release check")
        if reports[0] != reports[1]:
            raise AssertionError("review mutation changed structural audit evidence")
    print(f"{len(cases)} independent production-declarator cases passed")


if __name__ == "__main__":
    main()
