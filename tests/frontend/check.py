import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
variants = [
    ("", "", "verified_with_trust"),
    ("inspect(q);", "while (done) { inspect(q); if (done) break; continue; }", "verified_with_trust"),
    ("inspect(q);", "while (done) destroy(CR_MOVE(q));", "rejected"),
    ("inspect(q);", "if (done) goto cleanup; inspect(q); cleanup:", "verified_with_trust"),
    ("inspect(q);", "if (done) goto bad; destroy(CR_MOVE(q)); bad:", "rejected"),
    ("return;", "", "rejected"),
    ("inspect(q);", "inspect(p);", "rejected"),
    ("inspect(q);", "p = q;", "unsupported"),
    ("inspect(q);", "inspect(q + 0);", "unsupported"),
    ("inspect(q);", "void (*fn)(struct Item *) = inspect; fn(q);", "unsupported"),
    ("inspect(q);", "if (done) destroy(CR_MOVE(q));", "rejected"),
    ("inspect(q);", "CR_BORROW struct Item *s = q; inspect(s); CR_END(s);", "verified_with_trust"),
    ("inspect(q);", "CR_BORROW struct Item *s = q; inspect(s);", "rejected"),
    ("inspect(q);", "CR_MUT struct Item *s = q; inspect(q); CR_END(s);", "rejected"),
    ("inspect(q);", "CR_MUT struct Item *s = q; CR_END(s); inspect(s);", "rejected"),
]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "case.c"
    for old, new, expected in variants:
        path.write_text(source.replace(old, new) if old else source)
        result = subprocess.run([exe, "check", path], capture_output=True, text=True)
        assert result.stdout, (old, new, result.stderr)
        rows = json.loads(result.stdout)
        assert rows[0]["status"] == expected, (old, new, result.stdout)
        assert result.returncode == (0 if expected == "verified_with_trust" else 1)
    path.write_text('#include "crust.h"\nCR_VERIFIED void missing(void);')
    assert subprocess.run([exe, "check", path], capture_output=True).returncode == 1
    path.write_text('#include "crust.h"\n#undef CR_VERIFIED\n')
    assert subprocess.run([exe, "check", path], capture_output=True).returncode == 2
    arena = Path(fixture).with_name("arena.c").read_text()
    for old, new, expected in [
        ("", "", "verified_with_trust"),
        ("CR_END(m);", "", "rejected"),
        ("p = item_new(b);", "", "rejected"),
        ("change(m);", "change(p);", "rejected"),
        ("arena_reset(b);", "arena_reset(a);", "rejected"),
        ("change(p);", "arena_drop(CR_MOVE(b)); change(p);", "rejected"),
        ("CR_CHILD", "CR_OWN", "unsupported"),
        ("CR_ARENA struct Arena *a", "CR_OWN struct Arena *a", "unsupported"),
        ("arena_reset(b);", "arena_drop(CR_MOVE(b));", "rejected"),
    ]:
        path.write_text(arena.replace(old, new) if old else arena)
        run = subprocess.run([exe, "check", path], capture_output=True, text=True)
        assert json.loads(run.stdout)[0]["status"] == expected, (old, new, run)
        assert run.returncode == (0 if expected == "verified_with_trust" else 1)
    views = arena.replace("CR_VERIFIED void run", """CR_TRUST_RETURN_SHARED struct Item *view(struct Item *item);
CR_TRUST_RETURN_MUT struct Item *edit(struct Item *item);
CR_VERIFIED void run""").replace("*m = p;", "*m = edit(p);")
    for old, new, expected in [
        ("", "", "verified_with_trust"),
        ("CR_MUT struct Item *m = edit(p);", "CR_BORROW struct Item *m = view(p);", "rejected"),
        ("edit(p)", "view(p)", "unsupported"),
        ("change(m);", "CR_MUT struct Item *other = edit(m); CR_END(other); change(m);", "verified_with_trust"),
        ("change(m);", "CR_MUT struct Item *other = edit(m); change(m); CR_END(other);", "rejected"),
        ("change(m);", "CR_MUT struct Item *other = edit(p); CR_END(other);", "rejected"),
        ("CR_END(m);", "", "rejected"),
        ("change(m);", "change(p);", "rejected"),
        ("change(m);", "change(m); CR_END(m); m = edit(p);", "verified_with_trust"),
        ("change(m);", "m = edit(p);", "rejected"),
        ("change(m);", "CR_OWN struct Item *duplicate = edit(p);", "unsupported"),
        ("arena_reset(b);", "change(m); arena_reset(b);", "rejected"),
    ]:
        path.write_text(views.replace(old, new) if old else views)
        run = subprocess.run([exe, "check", path], capture_output=True, text=True)
        assert json.loads(run.stdout)[0]["status"] == expected, (old, new, run)
    shared = views.replace("CR_MUT struct Item *m = edit(p);",
                           "CR_BORROW struct Item *m = view(p);").replace(
        "change(m);", "CR_BORROW struct Item *s = view(p); CR_END(s);")
    path.write_text(shared)
    row = json.loads(subprocess.check_output([exe, "check", path]))[0]
    assert "view=crust.trust.return.shared struct Item *(struct Item *)" in row["trust"]

    chain = source.replace("CR_VERIFIED void consume", "CR_VERIFIED static void consume") + """
CR_VERIFIED static void helper(int flag) { consume(flag); }
CR_VERIFIED void entry(void) { helper(1); }
"""
    for program, expected in [
        (chain, ["verified_with_trust"] * 3),
        (chain.replace("consume(flag);", "consume(flag++);"),
         ["verified_with_trust", "unsupported", "unsupported"]),
        (chain.replace("static void consume", "void consume"),
         ["verified_with_trust", "unsupported", "unsupported"]),
        (chain.replace("inspect(q);", "inspect(p);"), ["rejected", "unsupported", "unsupported"]),
        (chain.replace("CR_VERIFIED static void consume", "static void consume"),
         ["unverified", "unsupported", "unsupported"]),
        (chain.replace("consume(flag);", "helper(flag);"),
         ["verified_with_trust", "unsupported", "unsupported"]),
    ]:
        path.write_text(program)
        run = subprocess.run([exe, "check", path], capture_output=True, text=True)
        rows = json.loads(run.stdout)
        assert [row["status"] for row in rows] == expected, run
        if program == chain:
            assert rows[0]["trust"] and rows[2]["trust"] == rows[1]["trust"] == rows[0]["trust"]

    owner_view = source.replace("CR_VERIFIED void consume", """CR_TRUST_RETURN_SHARED struct Item *view(struct Item *p);
CR_VERIFIED void consume""").replace("inspect(q);", "CR_BORROW struct Item *s = view(q); inspect(s); CR_END(s);")
    path.write_text(owner_view)
    assert subprocess.run([exe, "check", path], capture_output=True).returncode == 0
    path.write_text(owner_view.replace("inspect(s);", "destroy(CR_MOVE(q));"))
    assert subprocess.run([exe, "check", path], capture_output=True).returncode == 1
    nullable = Path(fixture).with_name("nullable.c").read_text()
    for old, new, expected in [
        ("", "", "verified_with_trust"),
        ("if (!p) return;", "", "rejected"),
        ("if (!p) return;", "if (p) { inspect(p); } else return;", "verified_with_trust"),
        ("if (!p) return;", "if (!p) { inspect(p); return; }", "rejected"),
        ("inspect(p);", "CR_OWN struct Item *q = CR_MOVE(p); if (p) return;", "rejected"),
        ("drop(CR_MOVE(p));", "drop(CR_MOVE(p)); if (!p) return;", "rejected"),
        ("drop(CR_MOVE(p));", "", "rejected"),
        ("if (!p) return;", "p = try_create(); if (!p) return;", "rejected"),
        ("if (!p) return;", "if (!p) { p = try_create(); if (!p) return; }", "verified_with_trust"),
        ("if (!p) return;", "if (p == 0) return;", "unsupported"),
    ]:
        path.write_text(nullable.replace(old,new) if old else nullable)
        run = subprocess.run([exe, "check", path], capture_output=True, text=True)
        assert json.loads(run.stdout)[0]["status"] == expected, (old,new,run)
        assert run.returncode == (0 if expected=="verified_with_trust" else 1)
