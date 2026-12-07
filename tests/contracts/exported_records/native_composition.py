"""Native checked provider composition: per-exit differential against Lean.

For every producer/consumer pair, the native kernel (`crust-ir --compose`) and
the Lean reference (`composeExitsReport`, whose verdict is `checkComposition`'s)
must agree on four things:

- the set of actual producer exit states;
- transport acceptance or refusal at each exit;
- the transported consumer state;
- the consumer's outcome from it, and the aggregate verdict.

The comparison uses the canonical representation in `compose_compare.py`.

Pairs:

- **The 19 hand-written pairs of composition_graphs.py.** Their expected
  verdicts are preserved, and both engines must give them.
- **Targeted transport mutations** of those pairs, covering:
  - preservation (extra live allocations, loans, relation and installation
    damage);
  - identity (installed through other members);
  - extent (literal, token, scalar-local and absent evidence; token ranges);
  - alignment (allocator, exit and entry premises);
  - provenance (designation and descriptor storage);
  - permissions;
  - multiple successful exits.
- **Seeded generic mutations** of either side, from the decoder differential's
  generator.

Native composition time and memory are measured on the binary alone, separate
from Lean and from this harness.
"""
import argparse
import importlib.util
import json
import random
import re
import platform
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", required=True, type=Path)
cli.add_argument("--mutations", type=int, default=12, help="generic mutations per base pair")
cli.add_argument("--seed", type=int, default=20261206)
cli.add_argument("--results", type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
sys.path.insert(0, str(here))
import composition_graphs  # noqa: E402
from compose_compare import compare, lean_batch, native  # noqa: E402

spec = importlib.util.spec_from_file_location("decoder_differential", root / "tests/formal/decoder_differential.py")
generic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generic)

BASE = composition_graphs.cases


def sub(pattern, replacement):
    def apply(text):
        out, n = re.subn(pattern, replacement, text, count=1, flags=re.M)
        return out if n else None
    return apply


def insert_before(pattern, lines):
    def apply(text):
        m = re.search(pattern, text, flags=re.M)
        return text[:m.start()] + lines + text[m.start():] if m else None
    return apply


# (name, side, transform). A transform returns None when it does not apply.
PRODUCER_MUTATIONS = [
    ("relation removed", sub(r"^  store_value 1 0 5 320 7 @9\n", "")),
    ("relation to another member", sub(r"store_value 1 0 5 320 7", "store_value 1 0 6 384 7")),
    ("token child through a literal local", sub(r"value_set 7 6 @5", "value_set 7 4 @5")),
    ("literal child through a scalar local", sub(r"try_alloc_sized 3 0 4 field", "try_alloc_sized 3 0 7 field")),
    ("token child acquired directly", sub(r"try_alloc_sized 3 0 7 field", "try_alloc_sized 3 0 4 field")),
    ("token range bounded", sub(r"compare_branch gt v:6 c:0", "compare_branch gt v:6 c:4096")),
    ("only the token exit", sub(r"compare_branch gt v:6 c:0 @4 (\d+) (\d+)", r"compare_branch gt v:6 c:0 @4 \1 \1")),
    ("only the literal exit", sub(r"compare_branch gt v:6 c:0 @4 (\d+) (\d+)", r"compare_branch gt v:6 c:0 @4 \2 \2")),
    ("exit alignment 16", sub(r"^exit_record 1 0 2 8$", "exit_record 1 0 2 16")),
    ("exit alignment 4", sub(r"^exit_record 1 0 2 8$", "exit_record 1 0 2 4")),
    ("allocator alignment 8", sub(r"^allocator_alignment 0 16$", "allocator_alignment 0 8")),
    ("allocator alignment 32", sub(r"^allocator_alignment 0 16$", "allocator_alignment 0 32")),
    ("no allocator alignment", sub(r"^allocator_alignment 0 16\n", "")),
    ("descriptor invalidated", insert_before(r"^  export_record", "  allocator_invalidate 0 @9\n")),
    ("live loan at export", lambda t: insert_before(r"^  export_record", "  shared 1 8 @9\n")(
        t.replace("slot 7 extent", "slot 7 extent\nslot 8 loan", 1)) if "slot 8 " not in t else None),
    ("exit child extent member", sub(r"^exit_child 3 5$", "exit_child 3 4")),
    ("owned extent member", sub(r"^owned_extent 3 0 5$", "owned_extent 3 0 4")),
    ("record size", sub(r"^extent_literal 2 56$", "extent_literal 2 64")),
    ("child size zero", sub(r"^extent_literal 4 1024$", "extent_literal 4 0")),
    ("record layout shifted", sub(r"desc:64:16:8 own:64:24:8", "own:64:16:8 desc:64:24:8")),
]
CONSUMER_MUTATIONS = [
    ("entry alignment 16", sub(r"^entry_record 4 2 3 8$", "entry_record 4 2 3 16")),
    ("entry alignment 4", sub(r"^entry_record 4 2 3 8$", "entry_record 4 2 3 4")),
    ("entry child live", sub(r"entry_child 1 3 nullable", "entry_child 1 3 live")),
    ("record released with 48", sub(r"define_int 56 @3", "define_int 48 @3")),
    ("child released by literal 1024", sub(r"  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2",
                                            "  define_int 1024 @2\n  define_int 0 @2\n  release_sized 1 2 1 3 1 4 @2")),
    ("child released by literal 0", sub(r"  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2",
                                         "  define_int 0 @2\n  define_int 0 @2\n  release_sized 1 2 1 3 1 4 @2")),
    ("child leaked", sub(r"  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 3 @2\n", "")),
    ("child released twice", insert_before(r"^  edges 3\nblock 2",
                                           "  define_int 0 @2\n  release_sized 1 2 member 0 3 ulong 64 320 1 5 @2\n")),
    ("descriptor read before borrow", sub(r"  shared 4 0 @2\n", "")),
    ("exclusive borrow (outside profile)", sub(r"shared 4 0 @2", "exclusive 4 0 @2")),
    ("consumer models the callback members", lambda t: models_callbacks(t)),
]


def models_callbacks(text):
    """The consumer also models the two callback members, so the producer's stored
    function designators land in consumer-modelled members: transport must refuse."""
    if "typed_record 0 56 8 64 desc:64:16:8" not in text:
        return None
    for before, after in (("typed_record 0 56 8 64 desc:64:16:8", "typed_record 0 56 8 64 fn:64:0:8 fn:64:8:8 desc:64:16:8"),
                          ("entry_descriptor 0 2", "entry_descriptor 2 2"), ("entry_child 1 3", "entry_child 1 5"),
                          ("owned_field 1 0 1", "owned_field 1 0 3"), ("load_descriptor 0 0 0 128 2", "load_descriptor 0 0 2 128 2"),
                          ("load_descriptor 5 0 0 128 2", "load_descriptor 5 0 2 128 2"),
                          ("member 0 3 ulong 64 320", "member 0 5 ulong 64 320")):
        if before not in text:
            return None
        text = text.replace(before, after)
    return text


def stores_callbacks(text):
    """The producer stores both callback designators (as a real factory does)."""
    if "owned_extent 3 0 5\n" not in text or "  store_value 1 0 5 320 7 @9\n" not in text:
        return None
    text = text.replace("owned_extent 3 0 5\n", "owned_extent 3 0 5\ndesignator 0 on_data\ndesignator 1 destroy\n", 1)
    return text.replace("  store_value 1 0 5 320 7 @9\n",
                        "  store_function 1 0 0 0 0 @9\n  store_function 1 0 1 64 1 @9\n  store_value 1 0 5 320 7 @9\n", 1)


# Both sides at once: (name, producer transform, consumer transform).
PAIR_MUTATIONS = [
    ("callbacks stored, consumer leaves them unmodelled", stores_callbacks, lambda t: t),
    ("callbacks stored, consumer models them (transport refuses)", stores_callbacks, models_callbacks),
]


def main():
    rng = random.Random(opts.seed)
    words = generic.keywords((root / "formal/lean/ResourceCFG.lean").read_text())
    pairs = []  # (id, origin, producer, consumer, expected verdict or None)
    for name, (producer, consumer, expected) in BASE.items():
        pairs.append((f"b{len(pairs)}", "base: " + name, producer, consumer, expected))
    for name, (producer, consumer, _) in BASE.items():
        for label, apply in PRODUCER_MUTATIONS:
            mutated = apply(producer)
            if mutated and mutated != producer:
                pairs.append((f"m{len(pairs)}", f"producer {label} / {name}", mutated, consumer, None))
        for label, apply in CONSUMER_MUTATIONS:
            mutated = apply(consumer)
            if mutated and mutated != consumer:
                pairs.append((f"m{len(pairs)}", f"consumer {label} / {name}", producer, mutated, None))
        for label, left, right in PAIR_MUTATIONS:
            mp, mc = left(producer), right(consumer)
            if mp and mc:
                pairs.append((f"m{len(pairs)}", f"pair {label} / {name}", mp, mc, None))
        for _ in range(opts.mutations):
            if rng.random() < 0.5:
                text, tag = generic.mutate(producer, rng, words)
                pairs.append((f"g{len(pairs)}", f"producer generic {tag} / {name}", text, consumer, None))
            else:
                text, tag = generic.mutate(consumer, rng, words)
                pairs.append((f"g{len(pairs)}", f"consumer generic {tag} / {name}", producer, text, None))

    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        files = []
        for pid, _, producer, consumer, _ in pairs:
            a, b = work / f"{pid}.p.ir", work / f"{pid}.c.ir"
            a.write_text(producer)
            b.write_text(consumer)
            files.append((pid, a, b))
        start = time.monotonic()
        lean = lean_batch(opts.lean, opts.modules, work, files)
        lean_seconds = time.monotonic() - start
        failures, verdicts, levels = [], {}, {"exits": 0, "transported": 0, "refused": 0, "consumer_rejected": 0}
        for (pid, origin, _, _, expected), (_, a, b) in zip(pairs, files):
            lines, code, err = native(opts.kernel, a, b)
            problem = compare(lines, lean[pid])
            verdict = next((json.loads(l)["verdict"] for l in lines if '"verdict"' in l), None)
            verdicts[verdict] = verdicts.get(verdict, 0) + 1
            for line in lines:
                row = json.loads(line)
                if "exit" in row:
                    levels["exits"] += 1
                    levels["transported"] += row.get("transport") == "accepted"
                    levels["refused"] += row.get("transport") == "refused"
                    levels["consumer_rejected"] += row.get("consumer") == "rejected"
            if expected is not None and verdict != expected:
                problem = (problem + "; " if problem else "") + f"expected {expected}, native {verdict}"
            if problem:
                failures.append({"pair": origin, "problem": problem, "native_stderr": err[:200],
                                 "producer": a.read_text(), "consumer": b.read_text()})
                print(f"FAIL {origin}: {problem[:400]}")
            elif expected is not None:
                print(f"ok   {origin}: {verdict} (native and Lean, every exit)")

        # Native performance on the base pairs: the binary alone, repeated.
        # Portable measurement: wall time around the process, and the children's peak
        # resident memory (ru_maxrss: bytes on macOS, kilobytes on Linux).
        samples, peak = [], 0
        for _ in range(20):
            for pid, a, b in files[:len(BASE)]:
                started = time.monotonic()
                child = subprocess.Popen([opts.kernel, "--compose", a, b], stdout=subprocess.DEVNULL,
                                         stderr=subprocess.DEVNULL)
                _, _, usage = os.wait4(child.pid, 0)
                child.returncode = 0  # reaped here; keep Popen from waiting again
                samples.append(time.monotonic() - started)
                peak = max(peak, usage.ru_maxrss * (1 if platform.system() == "Darwin" else 1024))
        throughput_start = time.monotonic()
        for pid, a, b in files:
            subprocess.run([opts.kernel, "--compose", a, b], capture_output=True, timeout=600)
        throughput = len(files) / (time.monotonic() - throughput_start)

    report = {"pairs": len(pairs), "base_pairs": len(BASE), "mismatches": len(failures),
              "native_verdicts": verdicts, "exit_levels": levels, "seed": opts.seed,
              "native_latency_seconds": {"median": statistics.median(samples), "max": max(samples),
                                         "samples": len(samples)},
              "native_peak_rss_bytes": peak, "native_pairs_per_second_including_process_start": round(throughput, 1),
              "lean_batch_seconds": round(lean_seconds, 1), "failures": failures[:50]}
    if opts.results:
        opts.results.mkdir(parents=True, exist_ok=True)
        (opts.results / "native_composition.json").write_text(json.dumps(report, indent=1))
    print(json.dumps({k: v for k, v in report.items() if k != "failures"}, indent=1))
    if failures:
        raise SystemExit(f"{len(failures)} native/Lean composition disagreements")
    print("native composition agrees with Lean at every exit of every pair")


main()
