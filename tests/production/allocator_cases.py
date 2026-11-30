"""Mutations of the actual Keel allocator dispatch definitions."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/production"))
from allocator import verify_allocator
from verify import Rejected

clang, directory = sys.argv[1:]
keel = Path(directory)
src = (keel/"src/allocator.c").read_text()
overlay = json.loads((ROOT/"src/production/keel.json").read_text())
sdk = ["-isysroot",subprocess.check_output(["xcrun","--show-sdk-path"],text=True).strip()] if sys.platform=="darwin" else []
cases = [
    ("ptr, old_size, new_size);","ptr, new_size, old_size);",False),
    ("ptr, old_size, new_size);","a, old_size, new_size);",False),
    ("return a->malloc(a->ctx, size);","return a->malloc(a->ctx, size);",True),
    ("if (!ptr) return;", "if (!ptr) { return; }", True),
    ("a->malloc(a->ctx, size)", "a->malloc(a, size)",False),
    ("a->malloc(a->ctx, size)", "a->malloc(a->ctx, size+1)", False),
    ("return a->malloc(a->ctx, size);", "a->malloc(a->ctx, size); return NULL;",False),
    ("if (!ptr) return;", "if (ptr) return;", False),
    ("if (!ptr) return;", "if (!a) return;", False),
    ("if (!ptr) return;", "",False),
    ("a->free(a->ctx, ptr, size);", "a->free(a->ctx, a, size);",False),
    ("a->free(a->ctx, ptr, size);", "a->free(a->ctx, ptr, 0);",False),
    ("a->free(a->ctx, ptr, size);", "a->free(ptr, ptr, size);",False),
    ("a->free(a->ctx, ptr, size);", "a->free(a->ctx, ptr, size); a->free(a->ctx, ptr, size);",False),
]
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp)/"allocator.c"
    for old,new,expected in cases:
        assert old in src
        source.write_text(src.replace(old,new))
        data = subprocess.check_output([clang,"--no-default-config",*sdk,"-std=c11","-fsyntax-only",
                                       "-I"+str(keel/"include"),"-Xclang","-ast-dump=json",source])
        try:
            verify_allocator(json.loads(data),overlay,"kl_realloc")
            assert expected,(old,new)
        except Rejected as exc:
            assert not expected,(old,new,exc)
print(f"{len(cases)} real allocator forwarding cases passed")
