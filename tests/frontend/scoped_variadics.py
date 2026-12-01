"""Paired configured admission on the same TU, including redeclaration identity."""
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/admission"))
from translation import Translation

clang, audit = map(Path, sys.argv[1:])
with tempfile.TemporaryDirectory() as work:
    source = Path(work).resolve() / "provider.c"
    ordinary = """
void sink(void *);
#define GNU(p,...) sink(p, ##__VA_ARGS__)
void clean(void *);
void clean(void *p) { sink(p); }
void extended(void *p) { GNU(p); }
"""
    # Macro use in a preprocessing condition can select a declaration even
    # when its expansion yields no AST expression at that location.
    directive = "#define FIRST(x,...) x\n#if FIRST(1)\nvoid unused(void);\n#endif\n"
    for selected, prefix, reason in (
            ("clean", "", None),
            ("extended", "", "GNU variadic expansion"),
            ("clean", directive, "GNU variadic expansion"),
            ("clean", 'void unused(void *) __asm__("other");\n', None),
            ("clean", 'void sink(void *) __asm__("other");\n', "unsupported attribute"),
    ):
        source.write_text(prefix + ordinary)
        rows = [dict(function=name, linkage="external", effect="consume", parameter=0, evidence=evidence)
                for name, evidence in [(selected, "definition"), ("sink", "assumed")]]
        tx = Translation(clang, [source], [], [], [], scoped_admission=True)
        try:
            tx.check_production_tokens(source)
            tx.parse(source, audit, [selected], function_contracts=json.dumps(rows).encode(),
                     literal_array_bounds=True, layout_operands=True, resource_operands=True)
        except ValueError as error:
            assert reason and "CR851" in str(error) and reason in str(error), error
        else:
            assert reason is None and tx.lowered[selected]["consumes"] == [0]
        finally:
            tx.close()
