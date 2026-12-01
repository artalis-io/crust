"""Public contract checker against C11 branch truth with arithmetic at ownership boundaries."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FIX = ROOT / "tests/g3"
# The body of each selected arm violates the declared method contract. A
# single defined native execution entering that arm rules out verification.
# 'must_verify' applies only to admitted programs with exact scalar evidence.
CASES = (
    ("unsigned intermediate width", "(size_t)(unsigned int)-1 != (size_t)-1", False),
    ("same intermediate width", "(size_t)(unsigned int)-1 != (size_t)(unsigned int)-1", True),
    ("narrow and widen", "(size_t)(unsigned int)count != count", False),
    ("branch-local narrowing", "count <= 255 && (unsigned char)count != count", False),
    ("signed and unsigned comparison", "(-1 < 1U)", True),
    ("promoted narrow inputs", "((unsigned char)255 + (unsigned char)1) != 256", False),
    ("promoted signed operand", "((unsigned short)0 - 1) < 0", False),
    ("modular unsigned addition", "((~0U) + 1U) == 0U", False),
    ("modular unsigned subtraction", "(0U - 1U) == ~0U", False),
    ("modular unsigned multiplication", "((~0U) * (~0U)) == 1U", False),
    ("distinct integer ranks", "((unsigned long)(unsigned int)count != count)", False),
    ("symbolic equality", "count < count + 0U", True),
    ("branch-locally safe add", "count < 4 && count + 1 < count", True),
    ("branch-local subtraction", "count >= 2 && count - 2 > count", True),
    ("wrong element width", "(count == 2 && count * sizeof(void *) == sizeof(void *))", True),
    ("branch must not leak bound", "(count == 3 || count > 4) && count == 5", False),
    ("same final type after narrow stages", "count == 65537 && (size_t)(unsigned short)count != (size_t)(unsigned char)2", False),
)

# Arithmetic which has no portable oracle on some executions. These providers
# are submitted only to the checker. The native harness never compiles them.
STATIC_REFUSALS = (
    ("unbounded allocation scaling", "size_t bytes = count * sizeof(void *); (void)bytes;"),
    ("negative intermediate", "size_t bytes = count - 1; (void)bytes;"),
    ("branch-local multiplication bound", "if (count < 4) { (void)count; } size_t bytes = count * sizeof(void *); (void)bytes;"),
    ("signed overflow", "int q = __INT_MAX__; int limit = q + 1; (void)limit;"),
    ("shift by promoted width", "size_t bytes = count << (sizeof(size_t) * 8); (void)bytes;"),
    ("unrelated pointer subtraction", "long distance = (char *)p - (char *)p->items; (void)distance;"),
    ("unsequenced arithmetic operands", "size_t bytes = count++ + count; (void)bytes;"),
)

def native(cc, folder):
    programs = []
    for _, guard, _ in CASES:
        programs.append(f'  used = 0; for (unsigned i = 0; i < ns; i++) {{ size_t count = inputs[i]; used |= !!({guard}); }} printf("%d\\n", used);')
    text = '''#include <stddef.h>
#include <stdio.h>
#include <stdint.h>
#include <limits.h>
int main(void) {
  static const size_t inputs[] = {0, 1, 2, 3, 4, 5, 127, 128, 255, 256, 257, 32767, 32768,
                                  65535, 65536, 65537, INT_MAX, UINT_MAX, SIZE_MAX / 2, SIZE_MAX};
  const unsigned ns = sizeof inputs / sizeof *inputs;
  int used;
''' + "\n".join(programs) + "\n}\n"
    unit = folder / "observations.c"
    unit.write_text(text)
    binary = folder / "observations"
    subprocess.run([cc, "-std=c11", "-pedantic-errors", "-fsanitize=undefined",
                    "-fno-sanitize-recover=all", unit, "-o", binary], check=True)
    return list(map(int, subprocess.check_output([binary], text=True).split()))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", required=True)
    parser.add_argument("--driver", type=Path, required=True)
    args = parser.parse_args()
    provider = (FIX / "projected.c").read_text()
    marker = "    (void)count;"
    assert provider.count(marker) == 1
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        observed = native(args.cc, folder)
        assert len(observed) == len(CASES)
        source = folder / "provider.c"
        totals = {"verified_with_trust": 0, "unsupported": 0, "rejected": 0}
        for (label, guard, must_verify), reachable in zip(CASES, observed):
            source.write_text(provider.replace(marker, f"    if ({guard}) return 1;"))
            run = subprocess.run([args.driver.resolve(), "--source", source,
                "--client", FIX / "projected_client.c", "--contracts", FIX / "projected.json"],
                capture_output=True, text=True, timeout=90)
            receipt = json.loads(run.stdout)
            status = receipt["status"]
            totals[status] += 1
            if reachable:
                assert status in {"unsupported", "rejected"} and run.returncode != 0, (label, receipt)
            elif must_verify:
                assert status == "verified_with_trust" and run.returncode == 0, (label, receipt)
        for label, statements in STATIC_REFUSALS:
            source.write_text(provider.replace(marker, "    " + statements))
            run = subprocess.run([args.driver.resolve(), "--source", source,
                "--client", FIX / "projected_client.c", "--contracts", FIX / "projected.json"],
                capture_output=True, text=True, timeout=90)
            receipt = json.loads(run.stdout)
            assert run.returncode != 0 and receipt["status"] in {"unsupported","rejected"}, (label,receipt)
        print(f"{len(CASES)} source/defined-C comparisons, {sum(observed)} reachable invalid exits refused, "
              f"{totals}; {len(STATIC_REFUSALS)} additional unsafe or unsupported providers refused")

if __name__ == "__main__":
    main()
