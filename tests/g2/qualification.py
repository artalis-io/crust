"""Run G1's source trial harness on the mutable public lifecycle."""
import copy
from dataclasses import replace
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("g1_source_trials", HERE.parent / "g1/qualification.py")
g1 = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g1
spec.loader.exec_module(g1)
base = g1.original()
base = replace(base, contract=json.loads((HERE / "contracts.json").read_text()),
               client=(HERE / "client.c").read_text())


def cases(b):
    yield "upstream", True, b
    renamed = {"arr":"bag", "t":"replacement", "max":"requested", "new_size":"capacity_after"}
    yield "alpha-private-bindings", True, replace(b, after=g1.alpha(b.after, renamed))
    yield "equal-branch-operands", True, replace(b, after=g1.sub(
        b.after, "new_size == arr->size", "arr->size == new_size"))
    yield "helper-extraction-in-constructor", True, next(
        source for label, _, source in original_cases(b) if label == "source-checked-helper")
    # Keep ABI and resource contract fixed while changing all private field names.
    names = {"array":"slots", "length":"used", "size":"capacity", "free_fn":"dropper"}
    overlay = copy.deepcopy(b.contract)
    fields = overlay["resources"]["list"]["fields"]
    fields["array"]["count"] = "capacity"
    overlay["resources"]["list"]["fields"] = {names[k]:v for k,v in fields.items()}
    # Change every physical member offset. No layout is imported by the public client.
    layout = "\tvoid **array;\n\tsize_t length;\n\tsize_t size;\n\tarray_list_free_fn *free_fn;"
    reordered = g1.sub(b.header,layout,"\n".join(reversed(layout.splitlines())))
    yield "alternate-field-layout-names", True, replace(
        b, before=g1.alpha(b.before,names),factory=g1.alpha(b.factory,names),
        after=g1.alpha(b.after,names), header=g1.alpha(reordered,names),contract=overlay)

    def mutation(label, old, new, occurrence=0):
        at = b.after.index(old)
        if occurrence:
            at = b.after.index(old, at + len(old))
        return label, False, replace(b, after=b.after[:at] + new + b.after[at+len(old):])

    for index, name in enumerate(("grow", "shrink")):
        yield mutation(name+"-lost-owner-on-failure", "return -1;\n\tarr->array = (void **)t;",
                       "{ arr->array = NULL; return -1; }\n\tarr->array = (void **)t;", index)
        yield mutation(name+"-stale-capacity", "arr->size = new_size;", "(void)new_size;", index)
        yield mutation(name+"-wrong-release", "arr->array = (void **)t;",
                       "free(arr->array); arr->array = (void **)t;", index)
        yield mutation(name+"-orphan-replacement", "arr->array = (void **)t;", "(void)t;", index)
        yield mutation(name+"-short-extent", "realloc(arr->array, new_size * sizeof(void *))",
                       "realloc(arr->array, new_size)", index)
    yield mutation("grow-failure-after-new-lifetime", "arr->size = new_size;\n\treturn 0;",
                   "arr->size = new_size;\n\treturn -1;")
    yield mutation("grow-failure-after-extent-change", "return -1;\n\tarr->array = (void **)t;",
                   "{ arr->size = new_size; return -1; }\n\tarr->array = (void **)t;")
    yield mutation("grow-stale-pointer-evaluation", "arr->array = (void **)t;",
                   "(void)arr->array; arr->array = (void **)t;")
    yield mutation("grow-invalidates-empty-invariant", "arr->size = new_size;",
                   "arr->size = new_size; arr->length = 1;")
    yield mutation("destructor-loop-now-reachable", "i < arr->length", "i <= arr->length")
    # On LP64 these conversions yield UINT_MAX and SIZE_MAX respectively.
    # Dropping the child on the taken branch leaks it during final destruction.
    yield mutation("distinct-unsigned-conversion-widths", "free(arr->array);",
                   "if ((size_t)(unsigned int)-1 != (size_t)-1) arr->array = NULL;\n\tfree(arr->array);")
    yield mutation("leak-child", "free(arr->array);", "(void)arr->array;")
    yield mutation("early-parent-release", "free(arr->array);\n\tfree(arr);",
                   "free(arr);\n\tfree(arr->array);")
    yield mutation("double-release-child", "free(arr->array);", "free(arr->array); free(arr->array);")
    incompatible = copy.deepcopy(b.contract)
    incompatible["primitives"]["realloc"]["family"] = "unrelated"
    yield "wrong-replacement-family", False, replace(b,contract=incompatible)
    yield "client-mutates-consumed", False, replace(b,client=b.client.replace(
        "array_list_free(result);","array_list_free(result); array_list_shrink(result, 0);"))
    yield "client-loses-owner", False, replace(b,client=b.client.replace("array_list_free(result);","return;"))


original_cases = g1.cases
g1.original = lambda: base
g1.cases = cases
if __name__ == "__main__":
    g1.main()
