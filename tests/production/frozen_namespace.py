"""Exercise the real frozen VFS and PP callbacks using only generated C inputs."""
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/production"))
from translation import Translation


def main():
    clang, audit = sys.argv[1:]
    audit = Path(audit).resolve(strict=True)
    with tempfile.TemporaryDirectory() as scratch:
        directory = Path(scratch).resolve()
        project = directory / "project"
        project.mkdir()
        system = directory / "system"
        system.mkdir()
        outside = directory / "outside.h"
        omitted = project / "ignored.fixture"
        trap = '#error "HOST_FIXTURE_SHOULD_BE_INVISIBLE"\n'
        outside.write_text(trap)
        omitted.write_text(trap)
        link = project / "redirect.h"
        link.symlink_to(outside)

        def fixture(name, code):
            path = directory / (name + ".c")
            path.write_text(code + "\nint selected(void) { return 0; }\n")
            return path

        known = project / "known.h"
        known.write_text("#define VALUE 42\n")
        probes = fixture("probes", f"""
#define HEADER "known.h"
#if __has_include(HEADER)
int visible;
#else
#error missing snapshotted header
#endif
#if __has_include("{outside}") || __has_include(<ignored.fixture>) || __has_include("redirect.h")
#error unexpected host lookup
#else
int restricted;
#endif
#if __has_include(<absent.h>)
#error unexpected absent file
#endif
#include HEADER
_Static_assert(VALUE == 42, "snapshot changed");
""")
        denied = [fixture("deny" + str(i), f'#include "{filename}"')
                  for i, filename in enumerate([outside, omitted, "redirect.h"])]
        # Time-sensitive expansions are disallowed even outside a selected
        # function. The preprocessor must account for project and system headers.
        project_time = project / "project_time.h"
        project_time.write_text('#define NOW __TIME__\nstatic const char *stamp = NOW;\n')
        system_time = system / "system_time.h"
        system_time.write_text('static const char *stamp = __TIMESTAMP__;\n')
        times = [fixture("direct_time", 'const char *stamp = __DATE__;'),
                 fixture("project_time", '#include "project_time.h"'),
                 fixture("system_time", '#include <system_time.h>'),
                 fixture("pasted_time", '#define JOIN(a,b) a ## b\n'
                         'const char *stamp = JOIN(__TI, ME__);')]
        inactive = fixture("inactive", '''#if 0
const char *unused = __TIMESTAMP__;
#endif
#define STRING(x) #x
const char *spelling = STRING(__DATE__);''')
        all_files = [probes, inactive, *times, *denied]
        tx = Translation(clang, all_files, [project], [], [system])
        try:
            # These host changes occur after *all* bytes and names are frozen.
            known.write_text(trap)
            (project / "absent.h").write_text(trap)
            ast, deps = tx.parse(probes, audit, ["selected"])
            names = {d.get("name") for d in ast["inner"]}
            if not {"visible", "restricted"} <= names or str(known) not in deps:
                raise RuntimeError("incorrect conditional branch or missing dependency")
            events = [(p["header"], p["angled"], p["found"])
                      for p in tx.include_probes[str(probes)]]
            expected = [("known.h", False, True), (str(outside), False, False),
                        ("ignored.fixture", True, False), ("redirect.h", False, False),
                        ("absent.h", True, False)]
            if events != expected:
                raise RuntimeError(f"include probe observations differ: {events}")
            tx.parse(inactive, audit, ["selected"])
            for path in denied:
                try:
                    tx.parse(path, audit, ["selected"])
                except ValueError as error:
                    # A dependency check after reading the host file would be late.
                    why = str(error)
                    if "file not found" not in why or "HOST_FIXTURE_SHOULD_BE_INVISIBLE" in why:
                        raise RuntimeError(f"{path.name}: expected lookup denial, got {why}") from error
                else:
                    raise RuntimeError(f"{path.name}: host-only direct include accepted")
            for path in times:
                try:
                    tx.parse(path, audit, ["selected"])
                except ValueError as error:
                    if "CR852" not in str(error):
                        raise RuntimeError(f"{path.name}: wrong time-macro diagnostic: {error}") from error
                else:
                    raise RuntimeError(f"{path.name}: time-dependent expansion admitted")
        finally:
            tx.close()
    print("9 frozen-namespace cases passed, including 5 observed include probes")


if __name__ == "__main__":
    main()
