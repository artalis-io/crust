"""Mutate unmodified Keel lifecycle bodies, preserving the production include context."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/production"))
from verify import verify, Rejected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("clang")
    parser.add_argument("keel", type=Path)
    args = parser.parse_args()
    sdk = ["-isysroot",subprocess.check_output(["xcrun","--show-sdk-path"], text=True).strip()] if sys.platform == "darwin" else []
    overlay = json.loads((ROOT / "src/production/keel.json").read_text())
    name = Path("src/protocols/http/http_body_reader_buffer.c")
    text = (args.keel / name).read_text()
    header_name = Path("include/keel/http_body_reader.h")
    header = (args.keel/header_name).read_text()
    validator = (args.keel / "src/allocator_validate.h").read_text()
    cleanup = "kl_free(alloc, br, sizeof(KlHttpBufReader));"
    release = "kl_free(br->alloc, br->data, br->cap);"
    done = "return &br->base;"
    cases = {
        "ordinary source": (done, done, True),
        "missing failure cleanup": (cleanup, "(void)req;", False),
        "wrong failed allocation size": (cleanup, "kl_free(alloc, br, init_cap);", False),
        "wrong child release size": (release, release.replace("br->cap", "br->len"), False),
        "invalid interior base": (release, release.replace("br->data,", "&br->base,"), False),
        "lost child": ("br->cap = init_cap;", "br->data = NULL; br->cap = init_cap;", False),
        "wrong saved size": ("br->cap = init_cap;", "br->cap = max_size;", False),
        "aliased child": ("br->len = 0;", "char *copy = br->data; (void)copy; br->len = 0;", False),
        "destructor replaced": ("br->base.destroy = buf_destroy;", "br->base.destroy = buf_on_error;", False),
        "destructor reassigned": (done, "br->base.destroy = buf_on_error; "+done, False),
        "no-op destructor": (release, "(void)self;", False),
        "double release": (release, "{"+release+release+"}", False),
        "use after release": (release, "{"+release+" if (br->data) return;}", False),
        "early parent release": ("if (br->data)", "kl_free(br->alloc, br, sizeof(KlHttpBufReader)); if (br->data)", False),
        "second enclosing owner": (done, "KlHttpBufReader *copy = br; return &copy->base;", False),
        "wrong allocator": (cleanup, "kl_free((KlAllocator *)req, br, sizeof(KlHttpBufReader));", False),
        "wrong enclosing recovery": ("(KlHttpBufReader *)self;\n    if (br->data)", "(KlHttpBufReader *)((char *)self + 1);\n    if (br->data)", False),
        "incompatible private alignment": (done,done,False),
        "side effect in header": (done, done, False),
        "renamed callback and locals": ("buf_destroy", "destroy_owned", True),
    }
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        shutil.copytree(args.keel/"include",root/"include")
        source = root/name
        source.parent.mkdir(parents=True)
        for label,(before,after,expected) in cases.items():
            assert before in text,label
            source.write_text(text.replace(before,after))
            (root/header_name).write_text(header.replace("} KlHttpBufReader;", "} KlHttpBufReader __attribute__((aligned(256)));") if label == "incompatible private alignment" else header)
            change = validator
            role = dict(overlay)
            if label == "renamed callback and locals":
                role["destructor"] = "destroy_owned"
                source.write_text(source.read_text().replace("init_cap","start_capacity"))
            if label == "side effect in header":
                change = change.replace("return a &&", "kl_free((KlAllocator *)a, (void *)a, sizeof(*a)); return a &&")
            (root/"src/allocator_validate.h").write_text(change)
            dump = subprocess.check_output([args.clang,*sdk,"--no-default-config","-std=c11","-I"+str(root/"include"),
                "-fsyntax-only","-Xclang","-ast-dump=json",source])
            try:
                report = verify(json.loads(dump),role)
                assert report["package_checks"] and expected, label
            except Rejected as error:
                assert not expected,(label,error)
    print(f"{len(cases)} real-source mutation cases passed")


if __name__ == "__main__":
    main()
