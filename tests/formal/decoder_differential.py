"""Differential qualification of the Lean graph decoder against a frozen reference.

The graph decoder (`parseProgram`, `decodeFunctionGraph`, `decodeProviderGraph`) is
part of the trusted boundary: its theorems treat the decoded `Program` as given.
A refactoring that is meant to change only compilation cost is qualified by
comparing the decoded structures of a frozen reference model (the decoder before
the change) and the candidate model on the same inputs:

  * every graph in the supplied corpus (captured from a release regression, the
    committed graph files, and receipts), and
  * deterministically generated variants of them: truncated, extended and
    reordered lines, invalid numerals and identifiers, wrong keywords, missing and
    unexpected operands, malformed locations, whitespace and size limits, and
    random lines.

For each input and each entry point the full `repr` of the decoded
`Option Program` is compared, not a checker verdict. This is differential
evidence over the generated inputs, not a proof of decoder equivalence.
"""
import argparse
import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ENTRY_POINTS = ("parseProgram", "decodeFunctionGraph", "decodeProviderGraph")
RUNNER = """import ResourceCFG
open CRust.ResourceCFG
def crustShow (o : Option Program) : String := ((repr o).pretty 1000000).replace "\\n" "\\\\n"
#eval show IO Unit from do
  let files := (← IO.FS.readFile "inputs.txt").splitOn "\\n" |>.filter (!·.isEmpty)
  let out ← IO.FS.Handle.mk "outputs.txt" .write
  for f in files do
    let s ← IO.FS.readFile f
    out.putStrLn s!"{f}\\tparseProgram\\t{crustShow (parseProgram s)}"
    out.putStrLn s!"{f}\\tdecodeFunctionGraph\\t{crustShow (decodeFunctionGraph s)}"
    out.putStrLn s!"{f}\\tdecodeProviderGraph\\t{crustShow (decodeProviderGraph s)}"
"""
NUMERALS = ["", "-1", "+1", "01", "0", "4294967295", "4294967296", "99999999999", "18446744073709551615",
            "18446744073709551616", "1.5", "0x10", "1e3", "١", "１", "x"]
IDENTIFIERS = ["", "_", "9abc", "x-y", "a b", "member", "null", "nonnull", "default", "é"]
LOCATIONS = ["@", "@x", "7", "@-1", "@4294967296", "@01", "@@1"]


def corpus(paths):
    """Graph texts from files and from string values inside JSON files."""
    found = {}

    def add(text):
        if isinstance(text, str) and text.startswith("crust-ir 1"):
            found.setdefault(hashlib.sha256(text.encode()).hexdigest(), text)

    def walk(value):
        if isinstance(value, dict):
            for v in value.values():
                walk(v)
        elif isinstance(value, list):
            for v in value:
                walk(v)
        else:
            add(value)

    for root in paths:
        files = [root] if root.is_file() else sorted(p for p in root.rglob("*") if p.is_file())
        for path in files:
            try:
                data = path.read_bytes()
            except OSError:
                continue
            if len(data) > 64 << 20:
                continue
            if data.startswith(b"crust-ir 1"):
                try:
                    add(data.decode())
                except UnicodeDecodeError:
                    pass
            elif path.suffix == ".py" and b"crust-ir 1" in data:
                # graphs embedded in test sources as triple-quoted literals
                for match in re.finditer(r'("""|\'\'\')(crust-ir 1\n.*?)\1', data.decode(errors="replace"), re.S):
                    add(match.group(2))
            elif path.suffix == ".json" and b"crust-ir 1" in data:
                try:
                    walk(json.loads(data))
                except (ValueError, UnicodeDecodeError):
                    pass
    return found


def keywords(reference_source):
    """Line keywords the reference decoder recognises (string literals in its decoder region)."""
    start = reference_source.index("private def natural")
    end = reference_source.index("def printBinding")
    region = reference_source[start:end]
    collect = reference_source.index("private def collectScalar")
    region += reference_source[collect:reference_source.index("private def compatibleMetadataProfile")]
    return sorted(set(re.findall(r'"([a-z][a-z0-9_]*)"', region)))


def supplements(graphs):
    """Accepted inputs for keywords the captured corpus exercises only in rejected
    graphs: a plain `try_alloc` creation, and byte reads beside existing byte writes."""
    out = [("crust-ir 1\nslot 0 owner\nblock 0\n  try_alloc 0 @1 1 2\nblock 1\n  destroy 0 @2\n  return\n"
            "block 2\n  return\n", "supplement")]
    for digest in sorted(graphs):
        text = graphs[digest]
        if "scalar_byte_write" in text:
            out.append((text.replace("scalar_byte_write", "scalar_byte_read"), "supplement"))
            lines = []
            for line in text.split("\n"):
                lines.append(line)
                if line.strip().startswith("scalar_byte_write"):
                    lines.append(line.replace("scalar_byte_write", "scalar_byte_read"))
            out.append(("\n".join(lines), "supplement"))
    return out


def mutate(text, rng, words):
    lines = text.split("\n")
    body = list(range(1, len(lines)))
    kind = rng.randrange(17)
    if not body:
        return "crust-ir 1\n" + " ".join(rng.choice(words) for _ in range(rng.randrange(1, 6))), "random-line"
    i = rng.choice(body)
    toks = lines[i].split(" ")
    if kind == 0:
        del lines[i]; tag = "drop-line"
    elif kind == 1:
        lines.insert(i, lines[i]); tag = "duplicate-line"
    elif kind == 2 and i + 1 < len(lines):
        lines[i], lines[i + 1] = lines[i + 1], lines[i]; tag = "swap-lines"
    elif kind == 3 and len(toks) > 1:
        lines[i] = " ".join(toks[:-1]); tag = "missing-operand"
    elif kind == 4:
        lines[i] = lines[i] + " " + rng.choice(["0", "x", "@0", "1", "member"]); tag = "unexpected-operand"
    elif kind == 5:
        nums = [k for k, t in enumerate(toks) if t.isdigit()]
        if not nums:
            return mutate(text, rng, words)
        toks[rng.choice(nums)] = rng.choice(NUMERALS); lines[i] = " ".join(toks); tag = "invalid-numeral"
    elif kind == 6:
        nums = [k for k, t in enumerate(toks) if t.isdigit()]
        if not nums:
            return mutate(text, rng, words)
        k = rng.choice(nums)
        toks[k] = str(int(toks[k]) + rng.choice([1, -1, 2, 7, 64, 128])).lstrip("-"); lines[i] = " ".join(toks)
        tag = "shifted-numeral"
    elif kind == 7:
        names = [k for k, t in enumerate(toks) if k > 0 and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_:]*", t)]
        if not names:
            return mutate(text, rng, words)
        toks[rng.choice(names)] = rng.choice(IDENTIFIERS + words); lines[i] = " ".join(toks); tag = "invalid-identifier"
    elif kind == 8:
        locs = [k for k, t in enumerate(toks) if t.startswith("@")]
        if not locs:
            return mutate(text, rng, words)
        toks[rng.choice(locs)] = rng.choice(LOCATIONS); lines[i] = " ".join(toks); tag = "invalid-location"
    elif kind == 9:
        toks[0] = rng.choice(words); lines[i] = " ".join(toks); tag = "wrong-keyword"
    elif kind == 10:
        lines[0] = rng.choice(["crust-ir 2", "crust-ir", "crust-ir 1 x", ""]); tag = "bad-header"
    elif kind == 11:
        sep = rng.choice(["\t", "  ", " \t "])
        lines[i] = sep.join(toks) + rng.choice(["", " ", "\t", "\r"]); tag = "whitespace"
    elif kind == 12:
        lines.insert(i, rng.choice(["", " ", "\t"])); tag = "empty-line"
    elif kind == 13:
        n = rng.randrange(1, max(2, len(text)))
        return text[:n], "truncated-file"
    elif kind == 14:
        arity = rng.randrange(0, 13)
        pool = words + NUMERALS[:6] + LOCATIONS[:2] + [str(rng.randrange(0, 300)) for _ in range(8)] + ["@1"]
        lines.insert(i, " ".join([rng.choice(words)] + [rng.choice(pool) for _ in range(arity)])); tag = "random-line"
    elif kind == 15:
        nums = [k for k, t in enumerate(toks) if t.isdigit()]
        if not nums:
            return mutate(text, rng, words)
        k = rng.choice(nums)
        toks[k] = toks[k].replace(toks[k], str(rng.choice([0, 1, 2, 3, 8, 16, 31, 32, 63, 64, 65, 127, 128, 8191, 8192])))
        lines[i] = " ".join(toks); tag = "boundary-numeral"
    else:
        j = rng.choice(body)
        lines[i], lines[j] = lines[j], lines[i]; tag = "reorder-lines"
    return "\n".join(lines), tag


def generated(rng, words):
    """Inputs not derived from the corpus: limits, empty and minimal graphs."""
    out = [("", "empty"), ("crust-ir 1", "header-only"), ("crust-ir 1\n", "header-newline"),
           ("crust-ir 1\nblock 0\n  return", "minimal-return"),
           ("crust-ir 1\nslot 0 owner\nblock 0\n  " + "x" * 5000, "oversized-line"),
           ("crust-ir 1\n" + "slot 0 owner\n" * 90000, "oversized-file"),
           ("crust-ir 1\n" + "\n".join(f"slot {k} owner" for k in range(129)) + "\nblock 0\n  return", "slot-limit")]
    for _ in range(400):
        lines = ["crust-ir 1"]
        for _ in range(rng.randrange(1, 12)):
            arity = rng.randrange(0, 13)
            lines.append(" ".join([rng.choice(words)] + [rng.choice(words + NUMERALS + LOCATIONS + ["0", "1", "2", "@1"])
                                                          for _ in range(arity)]))
        out.append(("\n".join(lines), "random-graph"))
    return out


def run_model(lean, modules, work, inputs, shards):
    """Decode every input with one model; return {(file, entry): repr} and wall seconds per shard."""
    chunks = [inputs[k::shards] for k in range(shards)]

    def one(index):
        d = Path(work) / f"shard{index}"
        d.mkdir(parents=True)
        (d / "Run.lean").write_text(RUNNER)
        (d / "inputs.txt").write_text("\n".join(str(p) for p in chunks[index]) + "\n")
        start = time.monotonic()
        run = subprocess.run([lean, "Run.lean"], cwd=d, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C",
                                                             "LEAN_PATH": str(modules)},
                             capture_output=True, text=True, timeout=36000)
        seconds = time.monotonic() - start
        if run.returncode != 0:
            raise SystemExit(f"model {modules} failed on shard {index}: {run.stderr[-2000:]}{run.stdout[-2000:]}")
        result = {}
        for line in (d / "outputs.txt").read_text().splitlines():
            f, entry, value = line.split("\t", 2)
            result[(f, entry)] = value
        return result, seconds

    with ThreadPoolExecutor(shards) as pool:
        parts = list(pool.map(one, range(shards)))
    merged = {}
    for part, _ in parts:
        merged.update(part)
    return merged, [s for _, s in parts]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", required=True)
    cli.add_argument("--reference", required=True, type=Path, help="module directory of the frozen reference model")
    cli.add_argument("--reference-source", required=True, type=Path, help="ResourceCFG.lean of the reference model")
    cli.add_argument("--candidate", required=True, type=Path, help="module directory of the candidate model")
    cli.add_argument("--corpus", required=True, type=Path, nargs="+")
    cli.add_argument("--mutations", type=int, default=24, help="generated variants per corpus graph")
    cli.add_argument("--seed", type=int, default=20261205)
    cli.add_argument("--shards", type=int, default=4)
    cli.add_argument("--results", required=True, type=Path)
    opts = cli.parse_args()

    words = keywords(opts.reference_source.read_text())
    graphs = corpus(opts.corpus)
    rng = random.Random(opts.seed)
    opts.results.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as work:
        inputs, origin = [], {}
        def add(text, tag):
            path = Path(work) / "inputs" / f"{len(inputs):07d}.ir"
            path.parent.mkdir(exist_ok=True)
            path.write_text(text)
            inputs.append(path)
            origin[str(path)] = tag
        bases = [(graphs[d], "corpus") for d in sorted(graphs)] + supplements(graphs)
        for text, tag in bases:
            add(text, tag)
        for text, _ in bases:
            for _ in range(opts.mutations):
                variant, tag = mutate(text, rng, words)
                add(variant, tag)
        for text, tag in generated(rng, words):
            add(text, tag)

        reference, ref_seconds = run_model(opts.lean, opts.reference, Path(work) / "ref", inputs, opts.shards)
        candidate, cand_seconds = run_model(opts.lean, opts.candidate, Path(work) / "cand", inputs, opts.shards)

        mismatches, accepted, by_tag = [], {e: 0 for e in ENTRY_POINTS}, {}
        heads_accepted, heads_seen = {}, {}
        for path in inputs:
            f = str(path)
            tag = origin[f]
            stats = by_tag.setdefault(tag, {"inputs": 0, "accepted_somewhere": 0})
            accepted_tag = tag in ("corpus", "supplement")
            stats["inputs"] += 1
            any_ok = False
            for entry in ENTRY_POINTS:
                a, b = reference.get((f, entry)), candidate.get((f, entry))
                if a is None or b is None or a != b:
                    mismatches.append({"input": path.read_text()[:4000], "origin": tag, "entry": entry,
                                       "reference": (a or "<missing>")[:2000], "candidate": (b or "<missing>")[:2000]})
                if a != "none":
                    accepted[entry] += 1 if accepted_tag else 0
                    any_ok = True
            stats["accepted_somewhere"] += int(any_ok)
            heads = {line.split()[0] for line in path.read_text().split("\n")[1:] if line.split()}
            for h in heads:
                heads_seen[h] = heads_seen.get(h, 0) + 1
                if any_ok:
                    heads_accepted[h] = heads_accepted.get(h, 0) + 1
        report = {
            "corpus_graphs": len(graphs),
            "corpus_sha256": hashlib.sha256("\n".join(sorted(graphs)).encode()).hexdigest(),
            "supplements": len(bases) - len(graphs),
            "inputs_sha256": hashlib.sha256(b"".join(hashlib.sha256(p.read_bytes()).digest() for p in inputs)).hexdigest(), "inputs": len(inputs), "seed": opts.seed, "mutations_per_graph": opts.mutations,
            "comparisons": len(inputs) * len(ENTRY_POINTS), "mismatches": len(mismatches),
            "corpus_and_supplements_accepted_by_entry_point": accepted, "by_origin": by_tag,
            "keywords": {w: {"in_inputs": heads_seen.get(w, 0), "in_accepted_inputs": heads_accepted.get(w, 0)}
                         for w in words},
            "keywords_never_accepted": [w for w in words if not heads_accepted.get(w)],
            "decode_seconds": {"reference_shards": ref_seconds, "candidate_shards": cand_seconds},
        }
        (opts.results / "decoder_differential.json").write_text(json.dumps(report, indent=1, sort_keys=True))
        (opts.results / "mismatches.json").write_text(json.dumps(mismatches[:200], indent=1))
        print(json.dumps({k: report[k] for k in ("corpus_graphs", "corpus_sha256", "supplements", "inputs",
                                                 "inputs_sha256", "comparisons", "mismatches",
                                                 "corpus_and_supplements_accepted_by_entry_point", "decode_seconds")}, indent=1))
        if mismatches:
            raise SystemExit(f"{len(mismatches)} decoded structures differ")
        print("decoder differential: every decoded structure identical")


if __name__ == "__main__":
    main()
