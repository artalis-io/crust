# Decoder differential qualification (reproduction procedure)

The 2026-12 restructuring of the Lean graph decoder changed compilation cost
only. Its qualification is in
[qualification.md](qualification.md#lean-graph-decoder-restructuring-2026-12-06).
This document is the procedure to reconstruct that qualification. It does not
depend on anything outside the repository, the pinned toolchain and the steps
below.

The tool is [tests/formal/decoder_differential.py](../tests/formal/decoder_differential.py).

- **Not part of routine CI:** it needs a compiled frozen reference model.
- **Evidence it gives:** identical decoded structures on the generated inputs.
  That is strong empirical evidence of equivalence, not a proof. The decoder
  remains in the trusted computing base.

## Identities

| Item | Value |
|---|---|
| Frozen reference | `formal/lean/ResourceCFG.lean` at commit `029d54f`, SHA-256 `34d6bd1e1a9e7f341bb90d47c621c0a0a93758d9c86632f8b20e53cf95225680` (and `Ownership.lean` from the same commit) |
| Candidate | `formal/lean/ResourceCFG.lean` SHA-256 `ad46b389b993bbbf0f7225488996d3e8dd3222322cb1dc2490aa1ac2a733c874` |
| Toolchain | Lean 4.19.0 (`lean-4.19.0-darwin_aarch64`), each file verified against the pinned manifest before use (4,581 files) |
| Seed | `20261205`; 24 variants per base graph |
| Corpus | 1,322 distinct graphs; SHA-256 over their sorted SHA-256 digests: `0ec4bb75b3a4dfb16e3e059db59fe1e6773b87e1a674e5ad6eb3986c5b1f4f03` |
| Inputs | 34,482; digest over the inputs in generation order: `6f7b7a5782360d0d962b666764689810cc62361d28d39a1dcfb960241d91b18a` |

## 1. Build both models

Use the same verified toolchain for both builds. The two models must not
share a directory.

```sh
LEAN=/path/to/lean-4.19.0/bin/lean
mkdir -p ref cand
git show 029d54f:formal/lean/Ownership.lean    > ref/Ownership.lean
git show 029d54f:formal/lean/ResourceCFG.lean  > ref/ResourceCFG.lean
cp formal/lean/Ownership.lean formal/lean/ResourceCFG.lean cand/
for m in ref cand; do
  (cd $m && LEAN_PATH=$PWD $LEAN -o Ownership.olean Ownership.lean &&
            LEAN_PATH=$PWD $LEAN -o ResourceCFG.olean ResourceCFG.lean)
done
```

The reference compile takes 30–50 minutes and up to 9 GB of memory.

## 2. Build the corpus

The corpus is the union of four sources. The tool reads them all and removes
duplicates by content:

1. **Every graph handed to a subprocess during a complete release-tier run**
   (`ci/qualification.py --tier release`). The graphs are captured by a
   throwaway `sitecustomize.py` placed first on `PYTHONPATH` for that run only.
   It is **not** part of the repository or of any qualification
   infrastructure.

   The hook does three things, ignoring any capture failure:

   - It first executes the interpreter's own `sitecustomize.py`. This is
     needed because CTest uses another Python version, and loading the wrong
     one breaks start-up.
   - It wraps `subprocess.Popen.__init__`. Any argument naming a regular file
     smaller than 4 MiB whose content starts with `crust-ir 1` is copied to
     `$CRUST_GRAPH_CAPTURE/<sha256>.ir`.
   - It wraps `Popen.communicate` to save standard input that starts with
     `crust-ir 1` in the same way.

   ```python
   import os, sys
   here = os.path.dirname(os.path.abspath(__file__))
   for entry in sys.path:                       # chain to the real sitecustomize
       cand = os.path.join(entry or ".", "sitecustomize.py")
       if os.path.abspath(entry or ".") != here and os.path.isfile(cand):
           exec(compile(open(cand).read(), cand, "exec"), {"__name__": "sitecustomize", "__file__": cand}); break
   out = os.environ.get("CRUST_GRAPH_CAPTURE")
   if out:
       import hashlib, subprocess
       def save(data):
           try:
               data = data.encode() if isinstance(data, str) else data
               if isinstance(data, bytes) and data.startswith(b"crust-ir 1") and len(data) < 4 << 20:
                   with open(os.path.join(out, hashlib.sha256(data).hexdigest() + ".ir"), "wb") as f:
                       f.write(data)
           except Exception:
               pass
       init, communicate = subprocess.Popen.__init__, subprocess.Popen.communicate
       def popen(self, args, *a, **kw):
           try:
               for arg in (args if isinstance(args, (list, tuple)) else []):
                   if isinstance(arg, (str, os.PathLike)) and os.path.isfile(arg) and os.path.getsize(arg) < 4 << 20:
                       data = open(arg, "rb").read()
                       if data.startswith(b"crust-ir 1"):
                           save(data)
           except Exception:
               pass
           return init(self, args, *a, **kw)
       subprocess.Popen.__init__ = popen
       subprocess.Popen.communicate = lambda self, input=None, *a, **kw: (save(input), communicate(self, input, *a, **kw))[1]
   ```

   Set `CRUST_GRAPH_CAPTURE` to an empty directory and `PYTHONPATH` to the
   hook's directory around `ci/qualification.py`. The release run qualifying
   the candidate captured 1,252 distinct graphs.

   The native kernel and the contract driver do not pass through Python's
   `subprocess`, so the graphs they decode internally reach the corpus only
   through the receipts (source 2).
2. **The release run's results and work directories.** The tool extracts every
   `crust-ir` string inside JSON receipts.
3. **The repository's `tests/` tree:** committed graph files, plus graphs
   embedded as triple-quoted literals in the Python tests.
4. **Supplements, generated by the tool.** These give an accepted occurrence
   to the two keywords that the captured corpus exercises only in rejected
   graphs:
   - a minimal `try_alloc` graph;
   - for every corpus graph with `scalar_byte_write`, two variants with byte
     reads.

## 3. Run

```sh
python3 tests/formal/decoder_differential.py --lean $LEAN \
  --reference ref --reference-source ref/ResourceCFG.lean --candidate cand \
  --corpus CAPTURE_DIR RELEASE/results RELEASE/work tests \
  --mutations 24 --seed 20261205 --shards 6 --results OUT
```

**What it compares.** For every input it compares the full `repr` of the
decoded `Option Program`, for `parseProgram`, `decodeFunctionGraph` and
`decodeProviderGraph`. It exits non-zero on any difference.

**Generated inputs.** Each base graph gets 24 variants:

- dropped, duplicated, swapped and reordered lines;
- missing and unexpected operands;
- invalid, shifted and boundary numerals, including 2^32, 2^64, `01`, `+1`,
  `1e3` and non-ASCII digits;
- invalid identifiers and locations;
- wrong keywords, bad headers, tab and carriage-return whitespace, empty lines,
  truncated files and random lines.

There are also 400 random graphs, plus empty, header-only, oversized-line
(over 4,096 bytes), oversized-file (over 1 MiB) and slot-limit inputs.

**Coverage.** The report lists, for every literal keyword of the reference
decoder, how many inputs and accepted inputs contain it.

**Reproducibility.** The corpus digest identifies the corpus. With the same
corpus, seed and tool, the input digest is reproduced exactly.

## 4. Declaration comparison

The theorem statements and definitions were compared by dumping every
declaration of module `ResourceCFG` from each compiled model:

- **Theorems:** type.
- **Definitions:** type and value.
- **Method:** a structural hash that ignores bound-variable names. Constants
  whose names depend on elaboration order are hashed by their own content:
  shared `match_N` helpers, `_proof_N` lemmas and hygienic names.

The result is that all 1,363 theorem statements are identical. The only
definitions that differ are the decoder's `parseProgramCore`,
`decodeMemberRelease`, `recordInstruction` and `factoryInstruction`, plus the
new decoder helpers. The dump script, run with `lean Canon.lean` in a directory
whose `LEAN_PATH` is one model:

```lean
import Lean
import ResourceCFG
open Lean
def auxName (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "match_").length > 1 || (s.splitOn "_proof_").length > 1 || (s.splitOn "_hyg").length > 1
def erase (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => if auxName n then some (.const `aux us) else none
    | _ => none
partial def canonHash (env : Environment) (memo : IO.Ref (Std.HashMap Name UInt64)) (e : Expr) : IO UInt64 := do
  let mut acc : UInt64 := hash (erase e)
  for c in e.getUsedConstants do
    if auxName c then
      let h ← match (← memo.get).get? c with
        | some h => pure h
        | none => do
          memo.modify (·.insert c 0)
          let some ci := env.find? c | pure (hash c)
          let h := mixHash (← canonHash env memo ci.type)
            (← match ci.value? with | some v => canonHash env memo v | none => pure 0)
          memo.modify (·.insert c h); pure h
      acc := mixHash acc h
    else acc := mixHash acc (hash c)
  return acc
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `ResourceCFG | throwError "no module"
  let memo ← IO.mkRef ({} : Std.HashMap Name UInt64)
  let h ← IO.FS.Handle.mk "canon.txt" .write
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n != some idx || auxName n then continue
    let hv ← match ci with | .defnInfo d => canonHash env memo d.value | _ => pure 0
    let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | _ => "other"
    h.putStrLn s!"{n}\t{kind}\t{← canonHash env memo ci.type}\t{hv}"
```

Compare the two `canon.txt` files by name.

**Expected differences beyond the four decoder definitions.** Compiler stages
(`_cstage*`, `_closed_*`, `_spec_*`) also differ, and one universe-parameter
name in the generated `GraphArithmetic.Comparison.noConfusionType` differs.
Neither carries meaning.

## 5. Performance measurement

**Cold compiles.** `ResourceCFG` is compiled in a fresh directory with
`/usr/bin/time -l` (`Ownership` first). There are three repetitions, with
reference and candidate alternating (reference first, then candidate first,
then reference first) and never concurrent. For each run, record:

- the load average before and after;
- wall time;
- user and system CPU;
- peak resident memory.

**Release-tier model build.** Taken from `model_build_seconds` in the release
record written by `src/contracts/lean_model.py release --record`.

**Decoder execution.** `decode_seconds` in the differential report: the same
inputs decoded by each model, with equal sharding.

**Concurrent workload.** Other sessions on the same machine are not
controlled, so the load average is recorded and wall times under different
loads are not compared.
