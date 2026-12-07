"""N3 architectural boundary: the correspondence library is independent of lowering.

Three mechanical checks:

- **Sources.** Every `#include` in `src/correspondence/` names the library's
  own header, an LLVM or Clang header, or a standard header. Nothing reaches
  `src/frontend` (lowering), `src/admission` (the audit consumer) or
  `src/kernel`, by relative path or by name.
- **Build.** The library's CMake target has no include directory or link
  dependency other than LLVM and Clang: no `crust_kernel`, no frontend or
  admission directory.
- **Link.** The compiled archive references no symbol of the kernel
  (`crust::verify`, `crust::parse` and the like), the frontend lowering
  (`crust::frontend::`) or the admission audit. Dependencies are therefore
  excluded transitively, not only by spelling.
"""
import argparse
import re
import subprocess
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--library", required=True, type=Path, help="the built libcrust_correspondence.a")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
folder = root / "src/correspondence"
failures = []


def check(label, ok, detail=""):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + detail if detail else ''}")
    if not ok:
        failures.append(label)


allowed = re.compile(r'^(correspondence\.hpp|(llvm|clang)/[\w/.]+\.h|[a-z_]+)$')
offending = []
for path in sorted(folder.glob("*")):
    if path.suffix not in (".cpp", ".hpp", ".h"):
        continue
    for n, line in enumerate(path.read_text().splitlines(), 1):
        m = re.match(r'\s*#\s*include\s*[<"]([^>"]+)[>"]', line)
        if m and (not allowed.match(m.group(1)) or ".." in m.group(1) or
                  re.search(r"frontend|admission|kernel|lowering|audit", m.group(1))):
            offending.append(f"{path.name}:{n}: {m.group(1)}")
check("sources include only the library header, LLVM, Clang and standard headers", not offending, "; ".join(offending))

cmake = (folder / "CMakeLists.txt").read_text()
check("the build target names no frontend, admission or kernel directory or target",
      not re.search(r"crust_kernel|src/frontend|src/admission|src/kernel|\.\./(frontend|admission|kernel)", cmake))
check("the build target's include directories are LLVM's and Clang's only",
      re.findall(r"target_include_directories\([^)]*\)", cmake) ==
      ["target_include_directories(crust_correspondence SYSTEM PUBLIC ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})"])

symbols = subprocess.run(["nm", "-u", "-C", str(opts.library)], capture_output=True, text=True).stdout
forbidden = [s.strip() for s in symbols.splitlines()
             if re.search(r"crust::(verify|parse|compose|dump|checkInstructionForms|verifyOwnership|frontend::)|"
                          r"lowerConfigured|bindContracts|crust::admission|crust::source", s)]
check("the archive references no kernel, lowering or audit symbol", not forbidden, "; ".join(forbidden[:5]))
defined = subprocess.run(["nm", "-g", "-C", "--defined-only", str(opts.library)], capture_output=True, text=True).stdout
check("the archive defines the correspondence entry points",
      "crust::correspondence::Session::check" in defined and "crust::correspondence::compositionBinding" in defined)

if failures:
    raise SystemExit(f"{len(failures)} boundary checks failed")
print("the correspondence library is independent of lowering, the audit consumer and the kernel")
