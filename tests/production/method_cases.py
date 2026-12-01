"""Mutate Keel's actual append method and check all supported normal exits."""
import argparse
import json
from itertools import combinations, product
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/production"))
from method import Linear, check_method, possible
from verify import Rejected


def check_affine_pruning():
    # Each concrete witness must survive abstract pruning. Infeasible integer
    # sets may survive elimination and lead to a conservative rejection.
    constraints = [Linear((a,b,0,0,c))
                   for a,b in product((-2,-1,0,1,2),repeat=2) if (a,b)!=(0,0)
                   for c in (-2,0,2)]
    bounds = [Linear(row) for row in [(1,0,0,0,2),(-1,0,0,0,2),
                                      (0,1,0,0,2),(0,-1,0,0,2)]]
    points = list(product(range(-2,3),repeat=2))
    count = 0
    for pair in combinations(constraints,2):
        if any(all(e.v[0]*x+e.v[1]*y+e.v[-1] >= 0 for e in pair) for x,y in points):
            assert possible([*bounds,*pair]), pair
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("clang")
    parser.add_argument("keel",type=Path)
    args = parser.parse_args()
    sdk = ["-isysroot",subprocess.check_output(["xcrun","--show-sdk-path"],text=True).strip()] if sys.platform=="darwin" else []
    macros = subprocess.check_output([args.clang,*sdk,"-dM","-E","-x","c","-"],input="",text=True)
    width = int(next(l.split()[-1] for l in macros.splitlines() if l.startswith("#define __SIZE_WIDTH__ ")))
    overlay=json.loads((ROOT/"src/production/keel.json").read_text())
    overlay["mutable_method"]=dict(target="buf_on_data",member="on_data",used="len",limit="max_size",resize="kl_realloc")
    src=Path("src/protocols/http/http_body_reader_buffer.c")
    original=(args.keel/src).read_text()
    grow="if (len > br->cap - br->len)"
    limit="if (br->max_size > 0 && len > br->max_size - br->len)"
    copy="memcpy(br->data + br->len, data, len);"
    replace="kl_realloc(br->alloc, br->data, br->cap, new_cap)"
    repeated = """br->cap = new_cap;
        new_data = br->data + br->len;
        char *second = kl_realloc(br->alloc, br->data, br->cap, br->cap);
        if (!second) return -1;
        br->data = second;
        LAST;
"""
    cases=[
        ("prefix budget with either configured limit",grow,grow,"representable-append",None),
        ("overwrite an invalidated interior without reading it","br->cap = new_cap;",
         repeated.replace("LAST","new_data = second"),"positive-limit",None),
        ("read an invalidated interior after second replacement","br->cap = new_cap;",
         repeated.replace("LAST","second = new_data"),"positive-limit","invalidated child"),
        ("zero-offset alias retired even on same-size success","br->cap = new_cap;",
         repeated.replace("br->data + br->len", "br->data + 0").replace("LAST","second = new_data"),
         "positive-limit","invalidated child"),
        ("one-past alias retired on same-size success","br->cap = new_cap;",
         repeated.replace("br->data + br->len", "br->data + br->cap").replace("LAST","second = new_data"),
         "positive-limit","invalidated child"),
        ("failed replacement keeps interior value readable","br->cap = new_cap;",
         repeated.replace("if (!second) return -1;", "if (!second) { second = new_data; return -1; }")
                 .replace("LAST","new_data = second"),
         "positive-limit",None),
        ("rederived interior belongs to new generation","br->cap = new_cap;",
         repeated.replace("LAST","new_data = br->data + br->len; second = new_data"),
         "positive-limit",None),
        ("original limited",limit,limit,"positive-limit",None),
        ("original unlimited",limit,limit,"unrestricted","nonwrapping size"),
        ("guarded unlimited",limit,"if (len > SIZE_MAX - br->len) return -1;\n    "+limit,"unrestricted",None),
        ("changed failure preserves invariant",limit,"if (len > 23) { br->len = 0; return -1; }\n    "+limit,"positive-limit",None),
        ("dead unknown call",limit,"if (br->cap < br->len) kl_free(br->alloc, br, sizeof(*br));\n    "+limit,"positive-limit","unsupported method call"),
        ("renamed local","new_data","replacement","positive-limit",None),
        ("unchecked doubling","if (br->cap > SIZE_MAX / 2)","if (br->cap > SIZE_MAX)","positive-limit","nonwrapping size"),
        ("limit guards wrong operand","len > br->max_size - br->len","br->len > br->max_size - br->len","positive-limit","nonwrapping size"),
        ("wrong old extent",replace,replace.replace("br->cap","br->len"),"positive-limit","old size"),
        ("stale base", "br->data = new_data;","","positive-limit","invalidated child"),
        ("lost child on failure","if (!new_data) return -1;","if (!new_data) { br->data = new_data; return -1; }","positive-limit","restore unique child"),
        ("stale extent after success","br->cap = new_cap;","br->cap = br->cap;","positive-limit","extent or initialized prefix"),
        ("cross-input resize",replace,replace.replace("br->data","(void *)data"),"positive-limit","unchecked enclosing recovery"),
        ("wrong destination offset",copy,copy.replace("+ br->len","+ br->cap"),"positive-limit","destination byte range"),
        ("source aliases child",copy,copy.replace(", data,",", br->data,"),"positive-limit","separate input span"),
        ("lost initialization update","br->len += len;","br->len = 0;","positive-limit","successful final length"),
        ("omitted byte initialization",copy,"","positive-limit","initialized prefix"),
        ("callback replacement",copy,"br->base.destroy = 0; "+copy,"positive-limit","field"),
        ("failure corrupts extent","if (!new_data) return -1;","if (!new_data) { br->cap = new_cap; return -1; }","positive-limit","extent or initialized prefix"),
        ("zero-size exceptional realloc",replace,replace.replace("new_cap","0"),"positive-limit","positive replacement size"),
        ("skip growth",grow,"if (br->cap > br->max_size)","positive-limit","destination byte range"),
    ]
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        source=root/src
        source.parent.mkdir(parents=True)
        shutil.copy(args.keel/"src/allocator_validate.h",root/"src")
        for label,old,new,precondition,error in cases:
            assert old in original,label
            source.write_text(original.replace(old,new))
            ast=json.loads(subprocess.check_output([args.clang,*sdk,"--no-default-config","-std=c11",
                    "-I"+str(args.keel/"include"),"-fsyntax-only","-Xclang","-ast-dump=json",source]))
            try:
                result=check_method(ast,overlay,precondition,size_bits=width)
            except Rejected as e:
                assert error is not None and error in str(e),(label,error,str(e))
            else:
                assert error is None and result["exits"] and all(x["invariant_closed"] for x in result["exits"]),label
    print(f"{len(cases)} actual-method checks and {check_affine_pruning()} feasible affine systems passed")


if __name__=="__main__":
    main()
