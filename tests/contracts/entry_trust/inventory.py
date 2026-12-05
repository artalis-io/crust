"""Entry-premise trust inventory of consumed-record providers (E1-E7).

The receipt text of each premise is derived from the contract's `entry` object
(src/contracts/entry_premises.py); lowering reports only structured keys. This
check fails if:

* a committed provider receipt's E1-E7 lines differ from the derivation of its
  committed contract, or its lowering keys differ from the contract's;
* any frozen element listed in `REQUIRED` is absent from a rendering, for the
  nullable and the live-child forms;
* the validator accepts a lowering that omits, duplicates, re-parameterizes or
  adds a premise key, or the detector misses a deleted required element.

Self-contained: no build, Lean or production checkout is needed.
"""
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "src/contracts"))
import entry_premises as ep  # noqa: E402

RECEIPTS = [  # committed consumed-record provider receipts: (contract, receipt, function)
    ("tests/ownership_adoption/keel/buf_destroy.json", "tests/ownership_adoption/keel/buf_destroy.receipt.json",
     "buf_destroy"),
]
failures = []


def fail(message):
    failures.append(message)
    print("FAIL", message)


def entry_of(contract, function):
    row, = [r for r in json.loads((root / contract).read_text()) if r["function"] == function]
    return row["entry"]


for contract, receipt_path, function in RECEIPTS:
    receipt = json.loads((root / receipt_path).read_text())
    entry = entry_of(contract, function)
    size = receipt["source_correspondence"]["consumed_record"]["record_bytes"]
    keys = {t for t in receipt["lowering"]["trust"] if "=" + ep.PREFIX in t}
    formal = next(iter(keys)).split("=", 1)[0].split(".", 1)[1]
    if keys != ep.keys(function, formal, entry, size):
        fail(f"{receipt_path}: lowering premise keys differ from the contract")
    lines = [t for t in receipt["requires"] if ep.PREFIX in t]
    if lines != ep.render(function, formal, entry, size):
        fail(f"{receipt_path}: E1-E7 text differs from the derivation of the committed contract")
    if ep.missing(receipt["requires"], entry, size):
        fail(f"{receipt_path}: omits {ep.missing(receipt['requires'], entry, size)}")
    print(f"ok   {receipt_path}: E1-E7 derived from the contract, every required element present")

# Both child forms, over a second record shape.
forms = [("buf_destroy", "self", entry_of(*RECEIPTS[0][::2]), 72),
         ("arena_destroy", "head", dict(container="struct arena_buf", first_member="base", alignment=16,
                                        descriptor="arena", owned="bytes", nullable=False, extent="size"), 48)]
mutations = 0
for function, formal, entry, size in forms:
    keys = ep.keys(function, formal, entry, size)
    lines = ep.validate(sorted(keys) + ["other=trusted"], function, formal, entry, size)
    if lines[0] != "other=trusted" or ep.missing(lines, entry, size):
        fail(f"{function}: rendering incomplete")
    for key in sorted(keys):
        variants = {"omitted": keys - {key},
                    "re-parameterized": (keys - {key}) | {key + "x"},
                    "added": keys | {key.replace("crust.entry.E", "crust.entry.E9")}}
        for how, reported in variants.items():
            mutations += 1
            try:
                ep.validate(sorted(reported), function, formal, entry, size)
                fail(f"{function}: {how} premise accepted: {key}")
            except ep.Incomplete:
                pass
    rendered = ep.render(function, formal, entry, size)
    fill = dict(entry, bytes=size)
    for premise, elements in ep.REQUIRED.items():
        wanted = elements + (ep.NULLABLE_REQUIRED if premise == "E5" and entry["nullable"] else [])
        for element in wanted:
            text = element.format(**fill)
            mutations += 1
            if not ep.missing([line.replace(text, "") for line in rendered], entry, size):
                fail(f"{function}: deleting '{text}' from {premise} was not detected")
    print(f"ok   {function} ({'nullable' if entry['nullable'] else 'live'} child): every required element "
          "rendered and every key mutation refused")

if failures:
    raise SystemExit(f"{len(failures)} entry trust inventory checks failed")
print(f"entry trust inventory: {len(RECEIPTS)} receipt(s), {mutations} mutations detected")
