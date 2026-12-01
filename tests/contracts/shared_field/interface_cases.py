"""Check the restricted cross-unit interface against real independent Clang parses."""
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
src = here.parents[2] / "src"
sys.path[:0] = [str(src / "admission"), str(src / "contracts")]
from translation import Translation
from link_compatibility import configured_interface, correspond

clang, plugin = map(Path, sys.argv[1:3])
provider = (here / "inspection.c").read_text()
caller = """typedef int count;
struct counters { count accepted; int deferred; };
int inspect(const struct counters *);
int use(const struct counters *arg) { return inspect(arg); }
"""
with tempfile.TemporaryDirectory() as work:
    def parse(name, text, selected):
        source = Path(work) / name
        source.write_text(text)
        tx = Translation(clang, [source], [], [], [], scoped_admission=True)
        try:
            ast, _ = tx.parse(source, plugin, [selected], link_interface="inspect")
            return configured_interface(tx, source, ast, "inspect")
        finally:
            tx.close()

    imported = parse("use.c", caller, "use")
    original = parse("provider.c", provider, "inspect")
    assert len(correspond(imported, original)) == 2
    for old, new in [
        ("counters", "other"),
        ("int accepted;\n    int deferred;", "int deferred;\n    int accepted;"),
        ("int accepted;", "unsigned int accepted;"),
        ("const struct counters *input", "struct counters *input"),
        ("const struct counters *input", "const struct counters *input, int extra"),
        ("int inspect(", "static int inspect("),
    ]:
        assert old in provider
        try:
            correspond(imported, parse("other.c", provider.replace(old, new), "inspect"))
        except ValueError:
            continue
        raise AssertionError("incompatible interface accepted: " + new)
print("configured declaration compatibility: 1 compatible, 6 refused")

if len(sys.argv) == 4:
    from linked_provider import check
    with tempfile.TemporaryDirectory() as work:
        main = Path(work) / "main.c"
        main.write_text(caller.replace("int use(const struct counters *arg) { return inspect(arg); }",
                                       "int main(void) { return inspect(0); }"))
        definition = here / "inspection.c"
        tx = Translation(clang, [main, definition], [], [], [], scoped_admission=True)
        try:
            result = check(tx, plugin, Path(sys.argv[3]), main, definition, "main",
                           {"function": "inspect", "linkage": "external", "effect": "inspect_shared",
                            "parameter": {"source": 0, "member": "accepted", "on_null": 0},
                            "evidence": "definition"})
            assert result["provider_proof"]["verdict"] == "accepted"
            assert result["cross_unit_import"] == "closed"
        finally:
            tx.close()
    print("configured provider definition replayed and linked, caller execution unqualified")
