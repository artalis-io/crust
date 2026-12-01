"""Generate the outcome-blind primary-TU production sample from the Core C11 census."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
DATA = REPO / "docs/core-c11/data"
PROJECTS = ("keel", "hull", "bitnet.c", "inkleberry", "otto")
# Apply scarce signature signals before broad body-operation signals.
QUOTAS = {"ownership_transfer": 3, "conditional_cleanup": 3, "borrowing": 3,
          "allocation": 4, "destruction": 4, "field_access": 3}
ALLOC = re.compile(r"(?:^|_)(?:malloc|calloc|realloc|alloc|allocate|strdup|strndup)(?:_|$)")
FREE = re.compile(r"(?:^|_)(?:free|destroy|dispose|deinit|release|unref|fclose|close|unmap)(?:_|$)")
CREATE = re.compile(r"(?:^|_)(?:create|new|open)(?:_|$)")
SEED = "CRust:F1:core-c11:five-projects:100:v1"


def load(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as stream:
            return json.load(stream)
    return json.loads(path.read_bytes())


def checksums(root, rev, files):
    # Compare census inputs to Git object bytes in a single batch process.
    proc = subprocess.run(["git", "-C", root, "cat-file", "--batch"],
                          input="".join(f"{rev}:{p}\n" for p in files).encode(),
                          stdout=subprocess.PIPE, check=True)
    from io import BytesIO
    stream = BytesIO(proc.stdout)
    answer = {}
    for path in files:
        header = stream.readline().split()
        if header[-1] == b"missing":
            continue
        assert header[1] == b"blob", path
        answer[path] = hashlib.sha256(stream.read(int(header[2]))).hexdigest()
        assert stream.read(1) == b"\n"
    return answer


def membership_exclusions():
    excluded = set()
    for cohort in ("corpus", "holdout_next", "f1_holdout"):
        rows = load(REPO / f"tests/ownership_adoption/{cohort}/cohort.json")["cases"]
        excluded.update((r["project"].lower(), r["function"]) for r in rows)
    excluded.update((r["project"], r["entry"]) for r in load(REPO / "docs/core-c11/holdout.json")["cases"])
    excluded.update({("otto", "trace_destructor"), ("bitnet.c", "bn_platform_aligned_free")})
    return excluded


def signals(name, kinds, calls, body):
    alloc = sorted(f for f in calls if ALLOC.search(f))
    free = sorted(f for f in calls if FREE.search(f))
    matches = {}
    if alloc:
        matches["allocation"] = "direct call " + alloc[0]
    if free:
        matches["destruction"] = "direct call " + free[0]
        if re.search(r"\b(?:if|goto|switch)\b", body):
            matches["conditional_cleanup"] = "conditional control flow and direct call " + free[0]
    # Require return of a potentially owning result, or publication via an out parameter.
    if CREATE.search(name) and (alloc or any(CREATE.search(f) for f in calls)):
        if re.search(r"\breturn\s+(?:[a-zA-Z_]\w*\s*;|[a-zA-Z_]\w*\s*\()", body):
            matches["ownership_transfer"] = "constructor with allocating call and candidate result publication"
    if re.search(r"\bconst\b[^;{}]*?\*", body.split("{", 1)[0]) and (
            "member" in kinds or "ArraySubscriptExpr" in kinds or "dereference" in kinds):
        matches["borrowing"] = "const-qualified pointer input and storage access"
    if "member" in kinds:
        matches["field_access"] = "member expression"
    return matches


def project_cases(project, workspace, prior, snapshot, *, quotas=QUOTAS, seed=SEED):
    root = workspace / project
    rev = snapshot["projects"][project]["head"]
    files = load(DATA / f"{project}-source.json.gz")
    cmds = load(DATA / f"{project}-commands.json.gz")
    configs = {tu["source"]: tu["config"] for tu in cmds["tus"]
               if tu["profile"] == "native-survey" and tu["success"] and
               files[tu["source"]]["role"] == "production" and tu["source"].endswith(".c")}
    heads = checksums(root, rev, sorted(configs))
    definitions, calls, kinds = {}, defaultdict(set), defaultdict(set)
    with gzip.open(DATA / f"{project}-sites.tsv.gz", "rt") as stream:
        next(stream)
        for row in stream:
            profile, path, _, _, key, kind, detail = row.rstrip("\n").split("\t", 6)
            if profile != "native-survey" or not key or path not in configs:
                continue
            if kind == "definition":
                definitions[key] = int(detail)
            elif kind == "direct_call":
                calls[key].add(detail)
            kinds[key].add(kind)
    eligible = []
    text = {}
    for key, end in definitions.items():
        path, line, name = key.rsplit(":", 2)
        if path not in configs or heads.get(path) != files[path]["sha256"] or (project, name) in prior:
            continue
        if path not in text:
            content = (root / path).read_bytes()
            text[path] = (content.decode(errors="replace").splitlines()
                          if hashlib.sha256(content).hexdigest() == heads[path] else None)
        if text[path] is None:
            continue
        body = "\n".join(text[path][int(line)-1:end])
        hints = signals(name, kinds[key], calls[key], body)
        eligible.append((key, path, int(line), end, name, hints))
    counts = Counter(k for row in eligible for k in row[-1])
    selected, used = [], set()
    for stratum, n in quotas.items():
        pool = [r for r in eligible if r[0] not in used and stratum in r[-1]]
        pool.sort(key=lambda r: hashlib.sha256(f"{seed}|{project}|{stratum}|{r[0]}".encode()).digest())
        assert len(pool) >= n, (project, stratum, len(pool))
        for key, path, line, end, name, hints in pool[:n]:
            used.add(key)
            selected.append(dict(project=project, source=path, function=name, line=line, end_line=end,
                                 source_sha256=heads[path], revision=rev, stratum=stratum, signals=hints,
                                 config=configs[path], flags=cmds["flags"][configs[path]]))
    return selected, dict(eligible_definitions=len(eligible), candidate_signals=counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=REPO.parent)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    prior, snapshot = membership_exclusions(), load(DATA / "snapshot.json")
    cases, frames = [], {}
    for project in PROJECTS:
        chosen, frame = project_cases(project, args.workspace, prior, snapshot)
        cases.extend(chosen)
        frames[project] = frame
    payload = dict(seed=SEED, quotas_per_project=QUOTAS, frames=frames, cases=cases)
    args.output.write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
