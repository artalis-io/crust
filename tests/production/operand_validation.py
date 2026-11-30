"""Fault injection in the lowered release ledger with unchanged native source."""
from copy import deepcopy
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root/"src/production"))
from translation import Translation
from verify import verify

clang, plugin, checkout, *system_dirs = sys.argv[1:]
keel = Path(checkout).resolve()
provider = keel/"src/protocols/http/http_body_reader_buffer.c"
spec = json.loads((root/"src/production/keel.json").read_text())
tx = Translation(clang,[provider],[keel/"include"],[keel/"src"],system_dirs)
try:
    ast,_ = tx.parse(provider,plugin,[spec["destructor"],spec["factory"]])
    report = verify(ast,spec)
    audit = tx.validate_release_effects(provider,ast,spec,report)
    assert audit["checked_operands"] == {"allocator":6,"base":6,"size":6} and audit["unclassified_operands"] == 0
    for key,corruption in (("allocator","arg9"),("base","r0"),("size","0")):
        damaged = deepcopy(report)
        effects = next(p["effects"] for p in damaged["paths"] if p["outcome"]=="package")
        child = next(e for e in effects if e["operation"]=="release")
        assert child[key] != corruption
        child[key] = corruption
        try:
            tx.validate_release_effects(provider,ast,spec,damaged)
        except ValueError as error:
            assert str(error) == "native release operand disagrees with lowered "+key
        else:
            raise AssertionError("accepted corrupted "+key)
    print("18 concrete release operands agreed; 3 injected lowering faults rejected")
finally:
    tx.close()
