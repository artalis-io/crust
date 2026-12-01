"""Mutate graph edges, contract applications and inferred loop-boundary facts."""
from pathlib import Path
import sys
import tempfile
import subprocess

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/production"))
from loop_witness12 import MODEL, SOURCE_EFFECTS, projection, serialize, witness

def main():
    lean, = sys.argv[1:]
    edges = projection(SOURCE_EFFECTS)
    ir = serialize(edges)
    facts = witness(edges)
    def change(text, before, after):
        if before not in text: raise AssertionError(before)
        return text.replace(before,after,1)

    cases = [("complete projection",ir,facts,True)]
    for label,before,after in [
        ("foreign owner","pending 1","pending 2"),
        ("active loan at loop join","ready 1","loan 1"),
        ("forgot pending count","pending 1","ready 1"),
        ("revive cancelled loan","cancelled 1","loan 1"),
        ("live at discharge","dead 1","ready 1"),
        ("unreachable label","loan 1","unreachable 1"),
        ("drop edge certificate","0 total-room stable-append\n",""),
        ("unchecked append arithmetic","total-room","true"),
        ("retire before capability relinquishment","retirement-clear","true"),
        ("wrong contract","fresh-generation","stable-append"),
        ("unbounded publication","positive-prefix","true"),
        ("reuse dead backing","exclusive-retirement","unchanged"),
        ("duplicate edge claim","0 total-room","1 total-room"),
    ]:
        cases.append((label,ir,change(facts,before,after),False))
    for label,before,after in [
        ("consume deferred bytes twice","2 apply 1 0","2 apply 1 2"),
        ("borrow survives replacement","0 replace 1 0","1 replace 1 1"),
        ("destroy active loan","0 destroy 1 4","1 destroy 1 4"),
        ("cancel then read from parser","1 cancel 1 3","1 cancel 1 0"),
        ("foreign receiver","0 append 1 0","0 append 2 0"),
        ("exit bypass","5 1 4","5 1 2"),
        ("bad destination","0 publish 1 1","0 publish 1 9"),
    ]:
        cases.append((label,change(ir,before,after),facts,False))
    # Compile/typecheck the formal checker once, checking every case via its
    # actual decoder. A malformed witness must never be treated as a test-pass
    # from a crashed checker.
    with tempfile.TemporaryDirectory() as temp:
        t = Path(temp)
        args = []
        for i,(label,code,w,expected) in enumerate(cases):
            prog,cert = t/f"{i}.ir",t/f"{i}.w"
            prog.write_text(code)
            cert.write_text(w)
            args.extend((str(prog),str(cert)))
        cmd = [lean,"--run",str(MODEL),"batch",*args]
        run = subprocess.run(cmd,capture_output=True,text=True,timeout=60,check=True)
        assert run.stdout.splitlines() == ["accepted" if row[3] else "rejected" for row in cases],run.stdout
    print(f"one cyclic five-block witness accepted, {len(cases)-1} corrupt witnesses or CFGs rejected ({len(edges)} edges)")
if __name__ == "__main__":
    main()
