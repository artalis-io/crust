"""Reject coordinated alterations to safe invocation graphs against unchanged C."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parents[2]/"src/admission"),str(here.parents[2]/"src/contracts")]
from translation import Translation
from typed_memory_correspondence import check

clang,audit,kernel = map(Path,sys.argv[1:])
for source in sorted(here.glob("*.c")):
    name = "inspect_" + source.stem
    row = dict(function=name,linkage="external",effect="scalar_function",parameter=[],evidence="definition")
    tx = Translation(clang,[source],[],[],[],scoped_admission=True)
    try:
        ast,_ = tx.parse(source,audit,[name],resource_operands=True,layout_operands=True,
                         function_contracts=json.dumps([row]).encode())
        graph = tx.lowered[name]["ir"]
        assert check(tx,ast,source,name,graph)
        subprocess.run([kernel],input=graph,text=True,check=True)
        for before,after in [("5 4 @","5 0 @"),("allocator_alignment 0 4","allocator_alignment 0 8")]:
            assert before in graph
            changed = graph.replace(before,after)
            subprocess.run([kernel],input=changed,text=True,check=True)
            try:
                check(tx,ast,source,name,changed)
            except ValueError:
                pass
            else:
                raise AssertionError("altered source binding admitted")
    finally:
        tx.close()

# These are well-formed C configurations that cannot supply the closed
# record's allocation or object-access premises.
from tempfile import TemporaryDirectory
original = (here/"pair.c").read_text()
with TemporaryDirectory() as work:
    for old,new in [("malloc","custom_alloc"),
                    ("struct pair { int first, second; };","struct pair { int first; unsigned second; };"),
                    ("malloc(sizeof(struct pair))","(struct pair *)(unsigned long)malloc(sizeof(struct pair))"),
                    ("extern void free(void *);",'extern void free(void *) __asm__("other_free");')]:
        source = Path(work)/"altered.c"
        source.write_text(original.replace(old,new))
        tx = Translation(clang,[source],[],[],[],scoped_admission=True)
        try:
            row = dict(function="inspect_pair",linkage="external",effect="scalar_function",parameter=[],evidence="definition")
            try:
                ast,_ = tx.parse(source,audit,["inspect_pair"],resource_operands=True,layout_operands=True,
                                 function_contracts=json.dumps([row]).encode())
                check(tx,ast,source,"inspect_pair",tx.lowered["inspect_pair"]["ir"])
            except ValueError:
                pass
            else:
                raise AssertionError("incorrect allocator or object type accepted")
        finally:
            tx.close()
