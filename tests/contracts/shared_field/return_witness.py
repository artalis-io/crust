"""Mutation checks using the common decoder and an independently elaborated proof."""
from pathlib import Path
import sys
import subprocess

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "src/contracts"))
from function_proof import check_candidate, suggest

GRAPH = """crust-ir 1
nullable_shared 1 0 0 1 int 32 32 7
slot 0 loan
block 0
  present 0 @1 1 2
block 1
  read_field 0 0 1 int 32 32 @2
  return_value 1 0
block 2
  return_int 7
"""
FORMAL = dict(source=1, ordinal=1, width_bits=32, offset_bits=32, on_null=7)


def exercise(lean, tmp, env, kernel):
    ir = tmp / "program.ir"
    source = suggest(GRAPH, FORMAL)
    runner = tmp / "Decode.lean"
    runner.write_text("import ResourceCFG\n")
    for extra, valid in [("", True), ("destroy 0 @1\nreturn_int 0", False),
                         ("read 999 @1\nreturn_int 0", False),
                         ("try_alloc 0 @1 1 2", False), ("unreachable", False)]:
        graph = GRAPH + ("block 3\n" + extra + "\n" if extra else "")
        ir.write_text(graph)
        native = subprocess.run([kernel, "--dump"], input=graph, text=True, capture_output=True)
        proof = subprocess.run([lean, "--run", runner, "decode-function", ir],
                               env=env, text=True, capture_output=True)
        assert native.returncode == proof.returncode == (0 if valid else 2), extra
        if valid:
            assert native.stdout == graph


    def accepted(graph, script):
        ir.write_text(graph)
        return check_candidate(lean, tmp, env, script, FORMAL)[0]

    # Closed invocations use the same resource worklist in C++ and the
    # universal CheckedPath checker in Lean. No incoming store is supplied.
    sized = """crust-ir 1
scalar_function int 32
size_bits 64
extent_literal 2 13
slot 0 owner
slot 1 allocator
slot 2 symbol
block 0
  define_int 13 @1
  try_alloc_sized 0 1 2 @2 1 2
block 1
  destroy_sized_value 0 1 0 0 @3
  return_value 0 0
block 2
  return_int 0
"""
    diamond = """crust-ir 1
scalar_function int 32
block 0
  edges 1 2
block 1
  define_int 13 @1
  edges 3
block 2
  define_int 13 @2
  edges 3
block 3
  return_value 1 0
"""
    cases = [(sized, 0), (sized.replace("define_int 13", "define_int 12"), 1),
             (sized.replace("return_int 0", "return"), 1),
             (sized.replace("return_value 0 0", "return_int 0").replace(
                 "  destroy_sized_value 0 1 0 0 @3\n", ""), 1),
             (sized.replace("0 1 0 0 @3", "0 1 1 0 @3"), 2),
             (diamond, 1), (diamond.replace("return_value 1 0", "return_value 2 0"), 1),
             (diamond.replace("return_value 1 0", "return_int 0"), 0)]
    for graph, status in cases:
        ir.write_text(graph)
        native = subprocess.run([kernel], input=graph, text=True, capture_output=True)
        proof = subprocess.run([lean, "--run", runner, "invocation", ir],
                               env=env, text=True, capture_output=True)
        assert native.returncode == proof.returncode == status, (graph, native.stderr, proof.stdout, proof.stderr)

    assert accepted(GRAPH, source)
    # The checker selects this proposition from the audited public interface.
    # A true proof of another postcondition cannot instantiate this call.
    assert not check_candidate(lean, tmp, env, source, dict(FORMAL, on_null=8))[0]
    assert not accepted(GRAPH, '#eval IO.println "accepted"\n')
    for old, new in [
        ("present 0 @1 1 2", "present 0 @1 2 1"),
        ("return_value 1 0", "return_value 2 0"),
        ("return_int 7", "return_int 8"),
        ("  read_field 0 0 1 int 32 32 @2\n", ""),
        ("read_field 0 0 1", "read_field 0 0 0"),
        ("nullable_shared 1", "nullable_shared 0"),
    ]:
        assert not accepted(GRAPH.replace(old, new), source), old

    # A regenerated, structurally matching graph literal still needs a proof
    # that the numerical result and its dynamic origin meet the public contract.
    for old, new in [("return_value 1 0", "return_int 7"), ("return_int 7", "return_int 8"),
                     ("present 0 @1 1 2", "present 0 @1 2 1")]:
        wrong = GRAPH.replace(old, new)
        assert not accepted(wrong, suggest(wrong, FORMAL)), wrong
    print("1 provider proof replayed; 9 graph mutations, a wrong public postcondition and a spoofed verdict refused")
