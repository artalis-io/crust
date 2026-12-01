"""Reproduce the architecture audit against pinned upstream bytes, without building them."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("crust", type=Path)
parser.add_argument("--json-c", required=True, type=Path, help="json-c 0.18 arraylist.c")
parser.add_argument("--ffmpeg", required=True, type=Path, help="FFmpeg n8.0.1 libavutil/dict.c")
parser.add_argument("--musl", required=True, type=Path, help="Emscripten 4.0.1 musl closedir.c")
parser.add_argument("--growth", nargs=3, metavar=("CLANG", "AUDIT_PLUGIN", "SDK_INCLUDE"),
                    help="also try the production reserve role overlay using sibling arraylist.h")
args = parser.parse_args()
binary = args.crust.resolve()

def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path} differs from the audited source")
    return data.decode()

array = pinned(args.json_c, "71527ce16c73bb8e1e2641ed821126e7635ccf71b616ef7d5806c9d9f8ba0a53")
dictionary = pinned(args.ffmpeg, "7af36341177b718f04257caed6df73a60dd6b22c9dacddde7cd6d96fdaa32b3a")
directory = pinned(args.musl, "6aa80e09176c48e3f1097ca385cc3092a82b10be020ff40e874d707c3f167184")

# These header-free environments isolate the general signature gate. They are
# parse fixtures, not a basis for a production/source correspondence claim.
array_env = """
typedef unsigned long size_t;
static const size_t SIZE_T_MAX = (size_t)-1;
static void *const NULL = (void *)0;
typedef void (array_list_free_fn)(void *);
struct array_list { void **array; size_t length; size_t size; array_list_free_fn *free_fn; };
void *malloc(size_t);
void *realloc(void *,size_t);
void free(void *);
"""
dictionary_env = """
static void *const NULL = (void *)0;
typedef struct AVDictionaryEntry { char *key; char *value; } AVDictionaryEntry;
typedef struct AVDictionary { int count; AVDictionaryEntry *elems; } AVDictionary;
static void av_assert2(int cond) { (void)cond; }
"""
directory_env = """
typedef struct Dir { int fd; } DIR;
int close(int);
void free(void *);
"""
cases = [
    ("array_list_expand_internal", "static int array_list_expand_internal(", array, array_env),
    ("array_list_new2", "struct array_list *array_list_new2(", array, array_env),
    ("av_dict_iterate", "const AVDictionaryEntry *av_dict_iterate(", dictionary, dictionary_env),
    ("closedir", "int closedir(", directory, directory_env),
]
client = """
struct avifImage;
CR_TRUST_TRY_CREATE struct avifImage *avifImageCreateEmpty(void);
CR_TRUST_DESTROY void avifImageDestroy(struct avifImage *image);
CR_VERIFIED void lifecycle(void) {
    CR_OWN struct avifImage *image = avifImageCreateEmpty();
    if (!image) return;
    avifImageDestroy(CR_MOVE(image));
}
"""
header = '#include "crust.h"\n'

def run(folder, name, source, target, expected):
    path = folder / (name + ".c")
    path.write_text(header + source)
    start = time.perf_counter()
    proc = subprocess.run([binary, "check", path], capture_output=True, text=True, timeout=30)
    elapsed = round(1000 * (time.perf_counter() - start), 1)
    if proc.returncode == 2:
        result = {"status": "translation_refused", "message": proc.stderr.strip()}
    else:
        entries = json.loads(proc.stdout)
        result, = [entry for entry in entries if entry["function"] == target]
        result.pop("declaration_file", None)
    if result["status"] != expected:
        raise ValueError(f"{name}: expected {expected}, observed {result}, stderr {proc.stderr}")
    if expected == "translation_refused" and "CR901: unsupported preprocessing" not in result["message"]:
        raise ValueError(f"{name}: unexpected admission failure {result}")
    if expected == "unsupported" and result.get("message") != "unsupported verified signature or redeclaration":
        raise ValueError(f"{name}: unexpected lowering failure {result}")
    if expected == "verified_with_trust" and {item.split("=")[0] for item in result["trust"]} != {"avifImageCreateEmpty", "avifImageDestroy"}:
        raise ValueError(f"{name}: unanticipated control trust inventory")
    print(json.dumps({"case": name, "milliseconds": elapsed, "exit": proc.returncode, **result}))

with tempfile.TemporaryDirectory() as temp:
    folder = Path(temp)
    for name, signature, unit, env in cases:
        start = unit.index("\n" + signature) + 1
        end = unit.index("\n}", start) + 2
        fn = unit[start:end]
        run(folder, name + "-unit", unit[:start] + "CR_VERIFIED " + unit[start:], name, "translation_refused")
        run(folder, name + "-body", env + "CR_VERIFIED " + fn, name, "unsupported")
    for mode, text, expected in (
        ("valid", client, "verified_with_trust"),
        ("leak", client.replace("avifImageDestroy(CR_MOVE(image));", ""), "rejected"),
        ("double", client.replace("avifImageDestroy(CR_MOVE(image));", "avifImageDestroy(CR_MOVE(image)); avifImageDestroy(CR_MOVE(image));"), "rejected"),
    ):
        run(folder, "avif-control-" + mode, text, "lifecycle", expected)

    if args.growth:
        # Same selected LP64 configuration for this unit throughout.
        clang, audit, sdk = (Path(arg).resolve(strict=True) for arg in args.growth)
        folder.joinpath("arraylist.c").write_text(array)
        upstream_header = pinned(args.json_c.with_name("arraylist.h"), "87fca0c05be03dd60a9615b0ea5807f8d646cf0081bdd20fecd5c814d3f1cd4e")
        folder.joinpath("arraylist.h").write_text(upstream_header)
        folder.joinpath("config.h").write_text(
            "#define STDC_HEADERS 1\n#define SIZEOF_SIZE_T 8\n#define SIZEOF_INT 4\n"
            "#define SIZEOF_LONG 8\n#define SIZEOF_LONG_LONG 8\n")
        production = Path(__file__).resolve().parents[2] / "src/production"
        sys.path.insert(0, str(production))
        from translation import Translation

        start = time.perf_counter()
        tx = Translation(clang, [folder / "arraylist.c"], [folder], [], [sdk])
        try:
            _, deps = tx.parse(folder / "arraylist.c")
            print(json.dumps({"case": "json-c-frozen-frontend", "parsed_dependencies": len(deps),
                              "milliseconds": round(1000 * (time.perf_counter() - start), 1)}))
        finally:
            tx.close()

        signature = cases[0][1]
        begin = array.index(signature)
        extracted = array_env + array[begin:array.index("\n}", begin) + 2]
        folder.joinpath("renamed.c").write_text(extracted.replace("realloc", "audit_heap_resize"))
        for file, hook, expected in (("arraylist.c", "realloc", "CR851"),
                                     ("renamed.c", "audit_heap_resize", "incompatible reserve helper")):
            overlay = folder / "roles.json"
            overlay.write_text(json.dumps({"helper": "array_list_expand_internal", "resize": hook, "allocator": "libc"}))
            start = time.perf_counter()
            cmd = [sys.executable, production / "growth.py", "--source", folder / file, "--overlay", overlay,
                   "--clang", clang, "--audit", audit, "-I", folder, "--system", sdk]
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
            result = json.loads(proc.stdout)
            if proc.returncode != 1 or result["status"] != "unsupported" or expected not in result["reason"]:
                raise ValueError(f"{file}: {proc.stdout}, {proc.stderr}")
            print(json.dumps({"case": "growth-overlay/" + file, "exit": proc.returncode, "reason": expected,
                              "milliseconds": round(1000 * (time.perf_counter() - start), 1)}))
