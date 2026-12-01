"""Differential checks against actual, defined C11 integer evaluations."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/contracts"))
from arithmetic import Decision, Scalars
from lower import PathState
from schema import Unsupported, Violation

# C describes its own type limits. Negative signed values never travel through
# unsigned output formatting, and the negative bound of long long is not negated.
FORMATS = (
    ("signed char", "SCHAR_MIN", "SCHAR_MAX"), ("unsigned char", "0", "UCHAR_MAX"),
    ("short", "SHRT_MIN", "SHRT_MAX"), ("unsigned short", "0", "USHRT_MAX"),
    ("int", "INT_MIN", "INT_MAX"), ("unsigned int", "0", "UINT_MAX"),
    ("long", "LONG_MIN", "LONG_MAX"), ("unsigned long", "0", "ULONG_MAX"),
    ("long long", "LLONG_MIN", "LLONG_MAX"), ("unsigned long long", "0", "ULLONG_MAX"),
)

def oracle(cc, folder):
    rows = []
    for ctype, lo, hi in FORMATS:
        rows.append(f'printf("%lld %llu\\n", (long long)({lo}), (unsigned long long)({hi}));')
    code = '''
#include <stdio.h>
#include <limits.h>
_Static_assert(UCHAR_MAX == 255 && INT_MAX >= 65025, "8-bit bytes, safe promoted products");
int main(void) {
''' + '\n'.join(rows) + '''
    for (unsigned a = 0; a <= 255; ++a) {
        for (unsigned b = 0; b <= 255; ++b) {
            unsigned char x = (unsigned char)a, y = (unsigned char)b;
            printf("%d %d %d %u %u %u\\n", x+y, x-y, x*y,
                   (unsigned)(unsigned char)(x+y),
                   (unsigned)(unsigned char)(x-y),
                   (unsigned)(unsigned char)(x*y));
        }
    }
    for (int x = -8; x <= 8; ++x)
        for (int y = -8; y <= 8; ++y)
            if (y != 0) printf("%d %d\\n", x/y, x%y);
    for (unsigned int bit = 0; bit < sizeof(unsigned int)*CHAR_BIT; ++bit)
        printf("%u %u\\n", 1U << bit, UINT_MAX >> bit);
}
'''
    unit, exe = folder/"oracle.c", folder/"oracle"
    unit.write_text(code)
    subprocess.run([cc, "-std=c11", "-pedantic-errors", "-fsanitize=undefined",
                    "-fno-sanitize-recover=all", unit, "-o", exe], check=True)
    return iter(subprocess.check_output([exe], text=True).splitlines())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        outputs = oracle(args.cc, Path(work))
    widths = {t: tuple(map(int, next(outputs).split())) for t, _, _ in FORMATS}
    arith = Scalars(widths)
    path = PathState(0)
    def exact(value):
        return arith.interval(path, value)
    def check(value, n):
        assert exact(value) == (n, n), (value, n, exact(value))
    for t, _, _ in FORMATS:
        lo, hi = widths[t]
        for n in {lo, lo+1, 0, hi-1, hi}:
            val = arith.integer(n, t)
            check(val, n)
            # Signed-to-unsigned, narrowing and widening are defined in C.
            for u, _, _ in FORMATS:
                lower, upper = widths[u]
                if lower <= n <= upper or lower == 0:
                    expect = n if lower else n % (upper+1)
                    check(arith.convert(path, val, u), expect)
    promoted = [arith.convert(path, arith.integer(n, "unsigned char"), "int") for n in range(256)]
    for x in promoted:
        for y in promoted:
            native = list(map(int, next(outputs).split()))
            for i, op in enumerate(("+", "-", "*")):
                val = arith.binary(path, op, x, y, "int")
                check(val, native[i])
                check(arith.convert(path, val, "unsigned char"), native[i+3])
    for x in range(-8, 9):
        for y in range(-8, 9):
            if y:
                q, r = map(int, next(outputs).split())
                a, b = arith.integer(x,"int"), arith.integer(y,"int")
                check(arith.binary(path, "/", a, b, "int"), q)
                check(arith.binary(path, "%", a, b, "int"), r)
    uint = "unsigned int"
    maximum = widths[uint][1]
    one, last = arith.integer(1, uint), arith.integer(maximum, uint)
    for n in range(maximum.bit_length()):
        left, right = map(int, next(outputs).split())
        bits = arith.integer(n, "int")
        check(arith.binary(path, "<<", one, bits, uint), left)
        check(arith.binary(path, ">>", last, bits, uint), right)
    assert next(outputs, None) is None
    # Mixed comparison requires a converted common domain. In C, -1 < 0U
    # is false, even though its operands considered as mathematical integers
    # satisfy that order.
    neg, zero = arith.integer(-1,"int"), arith.integer(0,uint)
    assert arith.decide(path, neg, zero, strict=True) is Decision.UNSUPPORTED
    assert arith.decide(path, arith.convert(path, neg, uint), zero, strict=True) is Decision.CONTRADICTED
    # These invalid operations are only presented to the static evaluator.
    for op, a, b, t in [
            ("/", arith.integer(widths["int"][0], "int"), neg, "int"),
            ("%", arith.integer(widths["int"][0], "int"), neg, "int"),
            ("/", one, zero, uint), ("<<", one, arith.integer(maximum.bit_length(), "int"), uint),
            ("+", one, last, uint), ("+", neg, zero, uint),
            ("+", arith.integer(250,"unsigned char"), arith.integer(20,"unsigned char"), "unsigned char")]:
        try:
            arith.binary(path, op, a, b, t)
        except (Unsupported, Violation):
            continue
        raise AssertionError(("invalid/missing conversion or unproved wrap", op, a, b, t))
    print("65536 native unsigned-char pairs, 393216 exact promoted/narrowed values; ten C type boundaries checked")

if __name__ == "__main__":
    main()
