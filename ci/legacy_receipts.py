"""Non-destructive semantic labels for specialized qualification receipts."""
import argparse
import hashlib
import json
from pathlib import Path

ENGINES = {
    "buffer-construction": "two-allocation construction, release and interface client",
    "buffer-stream": "bounded package producer, mutable method and client interpreter",
    "llhttp-forwarder": "typed forwarding prefix with package provider",
    "llhttp-entry": "request installation prefix plus forwarding profile",
    "multipart-errors": "scalar error frame",
    "multipart-destructor": "nullable field inventory",
    "multipart-construction": "bounded constructor suffix",
    "multipart-growth": "sized reserve helper",
    "multipart-window": "private initialized byte window",
    "multipart-compaction": "compaction block",
    "multipart-slice-export": "borrowed prefix publication cuts",
    "multipart-input-composition": "byte-window source composition",
    "multipart-search": "bounded matched prefix",
    "multipart-event-results": "return discriminator and output pairing",
    "hull-pull-consumer": "consumer branches and suspension cut",
    "multipart-m12": "sequential bounded multipart lifecycle, including Lua copy",
}


def nodes(obj, path=()):
    if isinstance(obj, dict):
        for key, value in obj.items():
            yield (*path, key), value
            yield from nodes(value, (*path, key))
    elif isinstance(obj, list):
        for index, value in enumerate(obj):
            yield from nodes(value, (*path, str(index)))


def label(name, data):
    report = json.loads(data)
    dependencies = {}
    assumptions = {}
    profiles = []
    for path, value in nodes(report):
        key = path[-1]
        if key == "configuration" and isinstance(value, dict) and value not in profiles:
            profiles.append(value)
        if key.endswith("dependencies") and isinstance(value, dict):
            for file, digest in value.items():
                if Path(file).is_absolute() and isinstance(digest, str) and len(digest) == 64:
                    dependencies.setdefault(file, set()).add(digest)
        if key == "trust" or any(word in key for word in ("assum", "trusted", "requires")):
            assumptions["/".join(path)] = value
    if not dependencies or not profiles or not assumptions:
        raise ValueError(f"{name}: incomplete historical evidence metadata")
    contents = {k: sorted(v) for k, v in dependencies.items()}
    encoded = json.dumps(contents, sort_keys=True).encode()
    return {
        "verification_engine": "specialized production qualification",
        "general_coverage": False,
        "receipt_sha256": hashlib.sha256(data).hexdigest(),
        "source_revision": {
            "recorded_source_and_dependency_hashes_sha256": hashlib.sha256(encoded).hexdigest(),
            "git": report.get("revisions", "unrecorded in original receipt"),
        },
        "compilation_profile": profiles,
        "semantic_model": ENGINES[name],
        "trusted_assumptions": assumptions,
        "source_to_model_correspondence": "Restricted AST admission and selected operand checks. "
            "Scope and open premises are those of the digest-bound original receipt.",
        "independent_witness_checking": "Lean ParserCFG replay for a projected credit and ticket graph only"
            if name == "multipart-m12" else "No independent Lean proof of this source receipt",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--multipart", type=Path)
    parser.add_argument("--archive", type=Path, action="append", default=[],
                        help="read historical JSON receipts below this build directory")
    args = parser.parse_args()
    result = {}
    if args.directory:
        index = json.loads((args.directory / "index.json").read_bytes())
        for name, digest in index.items():
            info = label(name, (args.directory / (name + ".json")).read_bytes())
            if digest != info["receipt_sha256"]:
                raise ValueError("receipt index digest mismatch")
            result[name] = info
    if args.multipart:
        result["multipart-m12"] = label("multipart-m12", args.multipart.read_bytes())
    aliases = {"http-entry":"llhttp-entry", "multipart":"multipart-destructor", "keel-multipart-destructor":"multipart-destructor",
               "stream":"buffer-stream", "keel-mutation":"buffer-stream", "event-results":"multipart-event-results",
               "slice-export":"multipart-slice-export", "compact":"multipart-compaction", "errors":"multipart-errors",
               "window":"multipart-window", "keel-report":"buffer-construction", "multipart-replay":"multipart-m12"}
    for folder in args.archive:
        for path in sorted(folder.rglob("*.json")):
            data = path.read_bytes()
            try:
                doc = json.loads(data)
            except ValueError:
                continue
            if (not isinstance(doc, dict) or doc.get("status", doc.get("verdict")) != "verified_with_trust"
                    or doc.get("verification_engine")):
                continue
            model = aliases.get(path.stem, path.stem)
            if model not in ENGINES:
                raise ValueError(f"{path}: unclassified historical source judgment")
            result[str(path)] = label(model, data)
    if not result:
        parser.error("supply a receipt directory or an M12 receipt")
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
