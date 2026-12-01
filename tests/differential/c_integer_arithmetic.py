"""Cross-check defined C11 conversions and small-domain operations with Lean CFG arithmetic."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / "formal/lean/ResourceCFG.lean"

# Each printf prints operands, followed by observed intermediate/final values.
# Only defined cases reach C. INT_MIN/-1 is a rejected Lean-only case.
NATIVE = r'''
#include <stdint.h>
#include <limits.h>
#include <stdio.h>
int main(void) {
    printf("profile %zu %zu %zu %zu %zu\n", sizeof(char)*CHAR_BIT, sizeof(short)*CHAR_BIT,
           sizeof(int)*CHAR_BIT, sizeof(long)*CHAR_BIT, sizeof(long long)*CHAR_BIT);
    for (int i = -256; i <= 511; ++i) {
        unsigned char narrow = (unsigned char)i;
        unsigned short wider = (unsigned short)i;
        printf("chain %d %u %u %llu %llu\n", i, (unsigned)narrow, (unsigned)wider,
               (unsigned long long)narrow, (unsigned long long)wider);
    }
    for (int a=-8; a<8; ++a) {
        for (int b=-8; b<8; ++b) {
            printf("pair %d %d %d %d %d %d %d %d\n", a,b,a+b,a-b,a*b,
                   a<b, b ? a/b : 0, b ? a%b : 0);
        }
    }
    printf("limits %u %llu %d %d %u %llu\n", UINT_MAX, ULLONG_MAX,
           INT_MAX, INT_MIN, (unsigned)(-1), (unsigned long long)(-1));
    return 0;
}
'''

def lit(tag, n):
    return f"lit:{tag}:{n}"


def native_cases(exe):
    rows = subprocess.check_output([exe], text=True).splitlines()
    widths = list(map(int, rows[0].split()[1:]))
    wc, ws, wi, _, wll = widths
    si, ui = f"s{wi}r3", f"u{wi}r3"
    ull = f"u{wll}r5"
    trials = []
    for row in rows[1:]:
        kind, *numbers = row.split()
        n = list(map(int, numbers))
        if kind == "chain":
            i, uchar, ushort, via_char, via_short = n
            for tag, middle, final in [(f"u{wc}r1", uchar, via_char),
                                       (f"u{ws}r2", ushort, via_short)]:
                trials.append((f"{lit(si,i)} cast:{tag}:{middle} cast:{ull}:{final}", True))
        elif kind == "pair":
            a, b, plus, minus, times, lt, quotient, remainder = n
            for op, result in [("add", plus), ("sub", minus), ("mul", times), ("lt", lt),
                               *(([("div", quotient), ("rem", remainder)]) if b else [])]:
                trials.append((f"{lit(si,a)} {lit(si,b)} {op}:{si}:{result}", True))
        elif kind == "limits":
            umax, ullmax, imax, imin, from_minus_one, widest = n
            trials.extend([
                (f"{lit(si,-1)} cast:{ui}:{from_minus_one}", True),
                (f"{lit(si,-1)} cast:{ull}:{widest}", True),
                (f"{lit(ui,umax)} {lit(ui,1)} add:{ui}:0", False),
                (f"{lit(si,imax)} {lit(si,1)} add:{si}:{imin}", False),
                (f"{lit(si,imin)} {lit(si,-1)} div:{si}:{imax}", False),
                (f"{lit(si,imin)} {lit(si,-1)} rem:{si}:0", False),
                (f"{lit(ull,ullmax)} cast:{si}:-1", False),
                (f"{lit(ui,0)} {lit(ui,1)} sub:{ui}:{umax}", False),
                (f"{lit(ull,ullmax)} {lit(ull,2)} mul:{ull}:{ullmax-1}", False),
                (f"{lit(ui,1)} {lit(si,wi)} shl:{ui}:0", False),
                (f"{lit(si,1)} {lit(ui,1)} add:{ui}:2", False),
                (f"{lit(si,257)} cast:u{wc}r1:257 cast:{ui}:257", False),
            ])
        else:
            raise ValueError(f"unrecognized native trial {kind}")
    for rank, width in enumerate(widths, 1):
        for sign in ("s","u"):
            tag = f"{sign}{width}r{rank}"
            lower = -2**(width-1) if sign == "s" else 0
            upper = 2**(width-(sign == "s"))-1
            trials.extend((lit(tag,i), allowed) for i,allowed in
                          [(lower-1,False),(lower,True),(upper,True),(upper+1,False)])
    # Keep outputs unchanged while corrupting intermediate rank, width, or value.
    trials.extend([
        (f"{lit(si,257)} cast:u{wc}r1:1 cast:{ui}:257",False),
        (f"{lit(si,257)} cast:u{ws}r1:257 cast:{ui}:257",False),
        (f"{lit(si,256)} cast:u{ws}r2:256 cast:u{wc}r1:0 cast:{ui}:256",False),
        (f"{lit('u8r1',1)} {lit('u8r1',1)} add:u8r1:2",False),
        (f"{lit(si,2)} {lit(si,0)} div:{si}:0",False),
        (f"{lit(ui,1)} {lit(si,-1)} shr:{ui}:0",False),
        (f"{lit(si,1)} {lit(si,2)}",False),
        (f"{lit(si,1)} mul:{si}:1",False),
        ("scalar_fact:unknown:yes",False),
    ])
    return widths, trials


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        source = tmp/"oracle.c"
        source.write_text(NATIVE)
        exe = tmp/"oracle"
        subprocess.run([args.cc, "-std=c11", "-pedantic-errors", source, "-o", exe], check=True)
        widths, trials = native_cases(exe)
        witness = tmp/"arithmetic.txt"
        witness.write_text("integer_profile " + " ".join(map(str,widths)) + "\n" +
                           "".join(t+"\n" for t,_ in trials))
        subprocess.run([args.lean, "-o", tmp/"Ownership.olean", ROOT/"formal/lean/Ownership.lean"],
                       check=True, cwd=ROOT)
        env = dict(os.environ,LEAN_PATH=str(tmp))
        subprocess.run([args.lean,"-o",tmp/"ResourceCFG.olean",MODEL],env=env,check=True,cwd=ROOT)
        runner = tmp/"Run.lean"
        runner.write_text("import ResourceCFG\n")
        result = subprocess.run([args.lean,"--run",runner,"arithmetic",witness],env=env,
                                text=True,capture_output=True)
        answers = result.stdout.splitlines()
        assert len(answers) == len(trials), (answers[:3], result.stderr)
        for (expr, admitted), answer in zip(trials, answers):
            assert answer == ("accepted" if admitted else "rejected"), (expr, answer)
        assert result.returncode == 1
        print(f"{len(trials)} typed traces, {sum(ok for _,ok in trials)} accepted and "
              f"{sum(not ok for _,ok in trials)} rejected, target rank widths {widths}")
        # 2*x + y <= 0, -x <= 0, -y + 1 <= 0 cannot simultaneously
        # hold. Corrupt the atom order, a sign, scale, shape or path premise.
        affine_cases = [
            ("2 3 1 2 1 0 2 1 0 -1 0 1 0 -1", True),
            ("1 2 1 1 0 1 1 -1", True),
            ("0 1 5 1", True),
            ("2 3 1 1 1 0 2 1 0 -1 0 1 0 -1", False),
            ("2 3 1 2 1 0 2 1 0 -1 0 0 0 -1", False),
            ("2 3 1 2 1 0 2 1 0 -1 0 1 -1 0", False),
            ("2 2 1 2 0 2 1 0 -1 0", False),
            ("2 3 1 2 -1 0 2 1 0 -1 0 1 0 -1", False),
            ("2 3 1 2 1 0 2 1 0 -1 0 1 0", False),
            ("0 1 0 99", False),
        ]
        affine = tmp/"affine.txt"
        affine.write_text("affine_rows 1\n" + "".join(s+"\n" for s,_ in affine_cases))
        checked = subprocess.run([args.lean,"--run",runner,"affine",affine],env=env,
                                 text=True,capture_output=True)
        assert checked.returncode == 1, checked.stderr
        assert checked.stdout.splitlines() == ["accepted" if ok else "rejected" for _,ok in affine_cases]
        print("Three weighted contradictions accepted and seven altered derivations rejected")

        # Input boxes are scoped premises. Every derived endpoint is recomputed.
        a = "var:s32r3:1:-3:5"
        b = "var:s32r3:2:2:4"
        product = f"{a} {b} math_mul:s32r3:-12:20"
        narrow = "var:s32r3:1:-3:260 cast:u8r1:0:255"
        overflow = "lit:s32r3:2147483647 lit:s32r3:1 math_add:s32r3:2147483648:2147483648"
        box_cases = [
            (product+" math_fit:s32r3", True),
            (product+" lit:s32r3:20 math_le", True),
            (narrow+" math_fit:u8r1", True),
            ("var:s32r3:1:0:5 cast:u8r1:0:5 math_fits:s32r3", True),
            ("var:s32r3:1:0:5 lit:s32r3:6 math_lt", True),
            ("var:s32r3:1:0:5 var:s32r3:1:0:5 math_sub:s32r3:-5:5 math_fit:s32r3", True),
            (product.replace("-12:20","-11:20")+" math_fit:s32r3",False),
            (product.replace("-12:20","-12:19")+" math_fit:s32r3",False),
            (product.replace("math_mul","math_add")+" math_fit:s32r3",False),
            (product+" lit:s32r3:20 math_lt",False),
            ("lit:s32r3:20 "+product+" math_le",False),
            (narrow.replace("0:255","0:5")+" math_fit:u8r1",False),
            ("var:s32r3:1:-130:5 cast:s8r1:-128:5 math_fit:s8r1",False),
            ("var:s32r3:1:0:5 var:s32r3:1:0:4 math_sub:s32r3:-4:5 math_fit:s32r3",False),
            (overflow+" math_fit:s32r3",False),
            (product+" lit:s32r3:20 le",False),
            (product+" math_fit:u32r3",False),
        ]
        boxes = tmp/"interval.txt"
        boxes.write_text("integer_profile " + " ".join(map(str,widths)) + "\n" +
                         "".join(row+"\n" for row,_ in box_cases))
        checked = subprocess.run([args.lean,"--run",runner,"interval",boxes],env=env,
                                 text=True,capture_output=True)
        assert checked.returncode == 1, (checked.stdout,checked.stderr)
        assert checked.stdout.splitlines() == ["accepted" if ok else "rejected" for _,ok in box_cases]
        print(f"{sum(ok for _,ok in box_cases)} interval derivations accepted and "
              f"{sum(not ok for _,ok in box_cases)} altered derivations rejected")

if __name__ == "__main__":
    main()
