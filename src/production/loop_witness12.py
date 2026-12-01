"""Generate and independently check a multipart credit/loan CFG projection."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / "formal/lean/ParserCFG.lean"

# These are semantic effects of successfully checked source rules. The two
# publications have different guards for deriving count, then the same credit
# transfer. Duplicated edges deliberately preserve both applications.
SOURCE_EFFECTS = ("initial", "append", "apply", "consume", "reset",
                  "publish_matched", "publish_tail", "frame")
APPLICATIONS = {
    "publish": ("positive-prefix", "shared-publication"),
    "end": ("true", "end-publication"),
    "consume": ("bounded-prefix", "bounded-consumption"),
    "apply": ("true", "bounded-consumption"),
    "append": ("total-room", "stable-append"),
    "replace": ("total-room", "fresh-generation"),
    "destroy": ("retirement-clear", "exclusive-retirement"),
    "cancel": ("true", "contract-expiration"),
    "reset": ("true", "new-part"),
    "frame": ("true", "unchanged"),
}

def projection(effects):
    """Emit the simulation target, with an edge for every supported effect."""
    if sorted(effects) != sorted(SOURCE_EFFECTS):
        raise ValueError("unaccounted or absent source effect in parser credit projection")
    edges = []
    def add(src, action, dst):
        edges.append((src, action, 1, dst))
    # 0 denotes the active loop head with an applied deferred prefix.
    # 1 is the published slice, 2 permits pending consumption but no active
    # slice, 3 is logically cancelled, 4 is physically destroyed.
    for pc in (0, 2):
        add(pc, "append", pc)
        add(pc, "replace", pc)
        add(pc, "apply", 0)
    add(0, "consume", 0)
    add(0, "reset", 0)
    add(0, "publish", 1)  # positive match distance
    add(0, "publish", 1)  # retained delimiter tail
    add(1, "end", 2)
    for pc in range(5):
        add(pc, "frame", pc)
    for pc in (0, 1, 2):
        add(pc, "cancel", 3)
    for pc in (0, 2, 3):
        add(pc, "destroy", 4)
    return edges

def serialize(edges):
    rows = ["5 1 4", *(" ".join(map(str, edge)) for edge in edges)]
    return "\n".join(rows) + "\n"

def witness(edges):
    # The producer's guessed modes and application table are untrusted.
    modes = ["ready", "loan", "pending", "cancelled", "dead"]
    applications = [f"{i} {' '.join(APPLICATIONS[edge[1]])}" for i,edge in enumerate(edges)]
    return "\n".join([*(f"{mode} 1" for mode in modes), "--", *applications]) + "\n"

def replay(lean, ir, facts):
    with tempfile.TemporaryDirectory() as work:
        source, supplied = Path(work)/"loop.ir", Path(work)/"loop.facts"
        source.write_text(ir)
        supplied.write_text(facts)
        result = subprocess.run([lean,"--run",MODEL,source,supplied],
                                text=True,capture_output=True,timeout=60)
    if result.returncode == 0 and result.stdout == "accepted\n":
        return True
    if result.returncode == 1 and result.stdout == "rejected\n":
        return False
    raise RuntimeError("Lean checker failed: " + (result.stderr+result.stdout)[:1024])

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def certify(lean, receipt):
    """The driver must obtain receipt from its own source verifier invocation."""
    expected_ir = digest((ROOT/"src/production/loop12.ir").read_text())
    if (receipt.get("status") != "verified_with_trust" or
            receipt.get("function") != "kl_http_multipart_next" or
            receipt.get("structured_ir_sha256") != expected_ir):
        raise ValueError("unverified or incompatible multipart source judgment")
    edges = projection(receipt["credit_effects"])
    ir = serialize(edges)
    facts = witness(edges)
    if not replay(lean,ir,facts):
        raise ValueError("independent parser projection witness rejected")
    return {"status":"accepted_witness", "scope":"loop credit, parser ownership, generation and output ticket projection",
            "source_receipt_sha256":digest(json.dumps(receipt,sort_keys=True,separators=(",",":"))),
            "model_sha256":digest(MODEL.read_text()), "ir_sha256":digest(ir), "witness_sha256":digest(facts),
            "ir":ir,"facts":facts,"blocks":5,"edges":len(edges),"credit_effects":list(SOURCE_EFFECTS),
            "arithmetic":"for every native maximum M, p+(L-D)<=total<=M and L<=total imply p+n<=M at publication after apply",
            "requires":["The supplied CFG projection overapproximates every reachable source effect on these fields.",
                        "The producer and helper checks establish 0<n<=L at publication, n<=L on consumption, and total+n<=M on successful append.",
                        "Frame effects include only observations that preserve the modeled resources; source scopes and scheduler contracts establish that frame.",
                        "Logical cancellation invalidates published outputs. Physical destruction requires actual exclusivity and retirement of external capabilities."],
            "outside":["full source-to-IR correspondence","metadata suballocation ledgers","pointer-difference representability","real scheduler retirement"]}
