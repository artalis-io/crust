"""Require a documented classification when the native CFG operation sets change."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
header = (root / "src/kernel/kernel.hpp").read_text()
inventory = (root / "docs/arithmetic-consumers.md").read_text()
rows = [line.split("|")[1:3] for line in inventory.splitlines() if line.startswith("| ")]
for enum in ("Op", "Guard"):
    definition = re.search(r"enum class " + enum + r"\s*\{([^}]+)\}", header)
    if definition is None:
        raise SystemExit(f"cannot inventory CFG enum {enum}")
    for value in definition[1].split(","):
        name = value.strip()
        matches = [classification for form, classification in rows
                   if any(name in re.findall(r"\w+", group) for group in re.findall(r"\(([^()]*)\)", form))]
        if len(matches) != 1 or not matches[0].strip():
            raise SystemExit(f"{enum}::{name} needs exactly one numerical classification")
# Declarations (including contracts) are not members of the instruction enum.
# Cover the native reader's discriminants independently of enum order.
directives = set()
for filename in ("reader.cpp", "scalar_cfg.cpp"):
    source = (root / "src/kernel" / filename).read_text()
    directives.update(re.findall(r'w\[0\]\s*==\s*"([a-z_]+)"', source))
forms = {word for form, _ in rows for word in re.findall(r"[a-z][a-z_]+", form)}
missing = sorted(directives - forms)
if missing:
    raise SystemExit("unclassified wire directives: " + ", ".join(missing))
print(f"Numerical classification covers all native instructions, guards and {len(directives)} wire directives")
