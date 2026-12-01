"""Verify pinned upstream C and exercise generic contracts under independent transformations."""
import argparse
from copy import deepcopy
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
UPSTREAM = HERE / "json-c-0.18"
HASHES = {
    "arraylist.c":"71527ce16c73bb8e1e2641ed821126e7635ccf71b616ef7d5806c9d9f8ba0a53",
    "arraylist.h":"87fca0c05be03dd60a9615b0ea5807f8d646cf0081bdd20fecd5c814d3f1cd4e",
    "COPYING":"74c1e6ca5eba76b54d0ad00d4815c8315c1b3bc45ff99de61d103dc92486284c",
}
START = "struct array_list *array_list_new2("
END = "extern void array_list_free("
INITIALIZE = "\tarr->size = initial_size;\n\tarr->length = 0;\n\tarr->free_fn = free_fn;"
STORAGE = "arr->size * sizeof(void *)"
GUARD = "initial_size < 0 || (size_t)initial_size >= SIZE_T_MAX / sizeof(void *)"


def sub(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"fixture anchor changed: {old!r}")
    return text.replace(old, new)


def alpha(text, names):
    return re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)


@dataclass
class Source:
    before: str
    factory: str
    after: str
    header: str
    client: str
    contract: dict

    def change(self, old, new):
        return replace(self, factory=sub(self.factory,old,new))

    def consumer(self, old, new):
        return replace(self, client=sub(self.client,old,new))

    def write(self, dest):
        (dest / "arraylist.c").write_text(self.before + self.factory + self.after)
        (dest / "arraylist.h").write_text(self.header)
        (dest / "client.c").write_text(self.client)
        (dest / "contracts.json").write_text(json.dumps(self.contract))
        (dest / "config.h").write_bytes((UPSTREAM/"config.h").read_bytes())


def original():
    for name,digest in HASHES.items():
        if hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest() != digest:
            raise ValueError("unrecognized upstream artifact " + name)
    text = (UPSTREAM / "arraylist.c").read_text()
    start = text.index(START)
    end = text.index(END,start)
    return Source(text[:start],text[start:end],text[end:],(UPSTREAM/"arraylist.h").read_text(),
                  (HERE/"client.c").read_text(),json.loads((HERE/"contracts.json").read_text()))


def cases(b):
    yield "upstream", True, b
    renamed = replace(b, factory=alpha(b.factory, {"arr":"made","initial_size":"count","free_fn":"release_item"}))
    # Preserve the public callback field name while renaming the formal parameter.
    renamed.factory = sub(renamed.factory,"made->release_item","made->free_fn")
    yield "alpha-locals", True, renamed
    yield "reordered-independent-stores", True, b.change(INITIALIZE,"\n".join(reversed(INITIALIZE.splitlines())))
    helper = ("static void initialize_slots(struct array_list *out, array_list_free_fn *drop, int n)\n"
              "{\n" + alpha(INITIALIZE, {"arr":"out","initial_size":"n"}).replace("= free_fn;", "= drop;") + "\n}\n\n")
    extracted = b.change(INITIALIZE,"\tinitialize_slots(arr, free_fn, initial_size);")
    yield "source-checked-helper", True, replace(extracted,before=b.before+helper)
    yield "helper-inlined", True, b
    yield "equivalent-null-test", True, b.change("if (!arr)","if (arr == NULL)")
    yield "guard-as-two-returns", True, b.change("if ("+GUARD+")\n\t\treturn NULL;",
        "if (initial_size < 0) return NULL;\n\tif ((size_t)initial_size >= SIZE_T_MAX / sizeof(void *)) return NULL;")
    yield "scalar-temporary", True, b.change("arr->size = initial_size;", "size_t slots = (size_t)initial_size;\n\tarr->size = slots;")
    # Keep the same public header and client. A trusted pair within the same
    # allocator family provides a different implementation of the byte hooks.
    hooks = deepcopy(b.contract)
    hooks["primitives"] = {"other_alloc":hooks["primitives"]["malloc"],"other_release":hooks["primitives"]["free"]}
    alt_factory = alpha(b.factory,{"malloc":"other_alloc","free":"other_release","arr":"out"})
    alt_factory = sub(alt_factory,INITIALIZE.replace("arr->","out->"),
                      "\n".join(reversed(INITIALIZE.replace("arr->","out->").splitlines())))
    yield "same-contract-alternative-hooks", True, replace(b,before=b.before+"void *other_alloc(size_t);\nvoid other_release(void *);\n",
                                                           factory=alt_factory,contract=hooks)
    # Rename public roles as well. This changes identifiers across both TUs
    # and the binding overlay, while retaining the checked effect language.
    public_names = {"array_list":"bag","array_list_new2":"bag_make","array_list_free":"bag_drop",
                    "array":"slots","length":"used","size":"capacity","free_fn":"releaser","use_list":"exercise"}
    overlay = deepcopy(b.contract)
    desc = overlay["resources"]["list"]
    desc["record"] = "bag"
    desc["fields"] = {public_names.get(k,k):v for k,v in desc["fields"].items()}
    desc["fields"]["slots"]["count"] = "capacity"
    overlay["functions"] = {public_names[k]:v for k,v in overlay["functions"].items()}
    yield "alpha-public-bindings", True, Source(*(alpha(x,public_names) for x in
        (b.before,b.factory,b.after,b.header,b.client)), overlay)
    # All negative cases below either violate a claimed contract or introduce
    # an unclassified effect. Mere C parser failure is a harness failure.
    yield "missing-partial-cleanup", False, b.change("free(arr);","(void)arr;")
    yield "double-partial-cleanup", False, b.change("free(arr);","free(arr); free(arr);")
    yield "wrong-release-object", False, b.change("free(arr);","free(arr->array);")
    yield "short-parent", False, b.change("malloc(sizeof(struct array_list))","malloc(sizeof(arr))")
    shadow = deepcopy(b.contract)
    shadow["primitives"]["sized_hook"] = {"effect":"allocate_nullable", "family":"heap"}
    shadow_size = b.change("(struct array_list *)malloc(sizeof(struct array_list))",
                           "sized_hook(sizeof(struct array_list { char one; }))")
    yield "same-tag-distinct-sizeof", False, replace(shadow_size,contract=shadow,
                                                    before=b.before+"void *sized_hook(size_t);\n")
    # New storage at the same place does not inherit callback or length initialization.
    second_epoch = """free(arr->array);
        free(arr);
        arr = (struct array_list *)malloc(sizeof(struct array_list));
        if (!arr) return NULL;
        arr->size = initial_size;
        if (!(arr->array = (void **)malloc(arr->size * sizeof(void *)))) {
            free(arr);
            return NULL;
        }
        return arr;"""
    yield "new-parent-stale-metadata", False, b.change("return arr;", second_epoch)
    yield "short-array", False, b.change(STORAGE,"arr->size")
    yield "wrong-live-count", False, b.change("arr->length = 0;","arr->length = 1;")
    yield "wrong-child-extent", False, b.change("return arr;","arr->size = 1; return arr;")
    yield "wrong-callback", False, b.change("arr->free_fn = free_fn;","arr->free_fn = NULL;")
    yield "lose-child-owner", False, b.change("return arr;","arr->array = NULL; return arr;")
    yield "return-null-with-live-package", False, b.change("return arr;", "return NULL;")
    yield "return-child-as-parent", False, b.change("return arr;","return (struct array_list *)arr->array;")
    yield "hidden-escape", False, replace(b.change("return arr;","observe(arr); return arr;"),
                                          before=b.before+"void observe(void *);\n")
    yield "dereference-failed-parent", False, b.change("if (!arr)","if (arr == NULL && arr->length == 0)")
    yield "concealed-callback-effect", False, b.change("return arr;","free_fn(arr); return arr;")
    yield "signed-size-wrap", False, b.change(GUARD,"initial_size == 0")
    wrong = deepcopy(b.contract)
    wrong["primitives"]["other_release"]={"effect":"release","family":"other"}
    yield "wrong-family", False, replace(b.change("free(arr);","other_release(arr);"),
                                         before=b.before+"void other_release(void *);\n",contract=wrong)
    helper_bad = sub(helper, "out->length = 0;", "out->length = 1;")
    yield "unsafe-extracted-helper", False, replace(extracted,before=b.before+helper_bad)
    yield "client-drop-omitted", False, b.consumer("array_list_free(result);","(void)result;")
    yield "client-double-consume", False, b.consumer("array_list_free(result);","array_list_free(result); array_list_free(result);")
    yield "client-wrong-transfer", False, b.consumer("array_list_free(result);","array_list_free(NULL);")
    yield "client-conditional-leak", False, b.consumer("array_list_free(result);","if (n) array_list_free(result);")
    yield "client-unknown-retention", False, replace(b,client=b.client.replace("void use_list(","void keep(void *);\nvoid use_list(")
        .replace("array_list_free(result);","keep(result); array_list_free(result);"))
    # Make the source argument independent of this TUs header to test linking.
    # This prototype has the same spelling and return type, but materializes a
    # different private record under that tag and a different factory argument.
    broken_abi = """typedef void array_list_free_fn(void *);
struct array_list { int unrelated; };
struct array_list *array_list_new2(array_list_free_fn *, long);
void array_list_free(struct array_list *);
"""
    yield "incompatible-client-abi", False, replace(b,client=sub(b.client,'#include "arraylist.h"',broken_abi))
    extra = b.change("return arr;", "arr->other = malloc(4); return arr;")
    yield "untracked-owned-field", False, replace(extra, header=sub(b.header,"void **array;","void **array; void *other;"))
    yield "aliased-exported-fields", False, b.change("return arr;","arr->array = (void **)arr; return arr;")
    yield "freed-exported-owner", False, b.change("return arr;","free(arr); return arr;")
    # The following mutate the declaration side as well as an expression.
    attr = b.change("struct array_list *arr;","struct array_list *arr __attribute__((cleanup(take)));")
    yield "implicit-cleanup", False, replace(attr,before=b.before+"void take(struct array_list **);\n")
    yield "evaluated-sizeof-vla", False, b.change("arr->size = initial_size;",
        "arr->size = initial_size + 0 * sizeof(char[(free(arr), 1)]);")
    yield "hidden-parameter-bound", False, b.consumer("int n)", "int n, int hidden[(drop(NULL), 1)])")
    yield "contract-callback-mismatch", False, b.consumer("array_list_new2(drop, n)","array_list_new2(NULL, n)").consumer(
        "array_list_free(result);","drop(result); array_list_free(result);")
    yield "mask-provider-with-assumption", False, replace(b,contract={**b.contract,"functions":{
        **b.contract["functions"],"array_list_new2":{**b.contract["functions"]["array_list_new2"],"evidence":"assumed"}}})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang",required=True,type=Path)
    parser.add_argument("--kernel",required=True,type=Path)
    parser.add_argument("--audit",type=Path,help="native C declaration and operand audit plugin")
    parser.add_argument("--system",action="append",default=[])
    parser.add_argument("--syntax-only",action="store_true",help="validate generated C and pinned provenance without invoking the checker")
    parser.add_argument("--case",help="run only this named trial")
    args = parser.parse_args()
    outcomes = []
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        for label,valid,source in cases(original()):
            if args.case and args.case != label:
                continue
            source.write(root)
            check = [args.clang,"-std=c11","-I",root,"-fsyntax-only",root/"arraylist.c",root/"client.c"]
            syntax = subprocess.run(check,capture_output=True,text=True,timeout=60)
            if syntax.returncode:
                raise RuntimeError(f"invalid audit fixture {label}: {syntax.stderr}")
            if args.syntax_only:
                outcomes.append(True)
                continue
            command = [sys.executable,ROOT/"src/contracts/check.py","--clang",args.clang,"--kernel",args.kernel,
                       "--contracts",root/"contracts.json","--source",root/"arraylist.c","--client",root/"client.c","-I",root]
            if args.audit:
                command.extend(["--audit",args.audit])
            for system in args.system:
                command.extend(["--system",system])
            start = time.perf_counter()
            run = subprocess.run(command,capture_output=True,text=True,timeout=90)
            elapsed = round(1000*(time.perf_counter()-start))
            try:
                result = json.loads(run.stdout or run.stderr)
            except ValueError as exc:
                raise RuntimeError(f"missing checker report for {label}: {run.stdout} {run.stderr}") from exc
            status = result.get("status",result.get("verdict"))
            if not status:
                raise RuntimeError(f"missing verdict for {label}: {result}")
            accepted = run.returncode == 0 and status in {"verified","verified_with_trust"}
            ownership_errors = {
                "missing-partial-cleanup":"CR004", "double-partial-cleanup":"CR001",
                "wrong-release-object":"CR005", "return-null-with-live-package":"CR004",
                "wrong-family":"CR006", "client-drop-omitted":"CR004",
                "client-double-consume":"CR001", "client-conditional-leak":"CR004",
            }
            reason = result.get("reason", result.get("message", ""))
            agrees = valid == accepted
            if label in ownership_errors:
                agrees = status == "rejected" and run.returncode == 1 and reason.startswith(ownership_errors[label])
            outcomes.append(agrees)
            print(json.dumps({"case":label,"expected":"accept" if valid else "reject","verdict":status,
                              "reason":reason,"ms":elapsed,"matches":agrees}),flush=True)
    if not outcomes or not all(outcomes):
        raise SystemExit(1)
    if args.syntax_only:
        print(f"{len(outcomes)} syntax-valid source trials")


if __name__ == "__main__":
    main()
