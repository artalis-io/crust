"""Reject consumer symbols or reverse dependencies in the general implementation."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BLOCKED = re.compile(r"\b(?:keel|hull|lua|json[-_]?c|ffmpeg|multipart|htslib|bitnet|inkleberry|otto|kstring_t|BnBackendSession)\b|\b(?:kl_[a-z]|hl_cap_|luaS_|mp_on_|array_list_new2|av_dict_|ks_(?:str|resize|free|initialize)\b|bn_backend_session_)|(?:src/|\.\./)production/", re.I)
FILES = [ROOT / "formal/lean" / (name + ".lean") for name in
         ("Ownership", "Construction", "Interface", "Package", "PackageWitness",
          "Mutation", "View", "Range", "Temporal", "ResourceCFG")]
for directory in ("src/frontend", "src/kernel", "src/contracts", "src/admission", "src/package", "include"):
    FILES.extend(p for p in (ROOT / directory).rglob("*")
                 if p.suffix in (".hpp", ".cpp", ".py", ".h", ".in", ".inc") or p.name == "CMakeLists.txt")
errors = []
for p in FILES:
    for line, text in enumerate(p.read_text().splitlines(), 1):
        if BLOCKED.search(text):
            errors.append(f"{p.relative_to(ROOT)}:{line}: forbidden application dependency")
if errors:
    sys.exit("\n".join(errors))
print(f"Checked {len(FILES)} general implementation files")
