"""Review the qualified C11 profile's nested project headers and inline bodies."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe, header_path = sys.argv[1:]
source = '#include "api.h"\nCR_VERIFIED void entry(void) { worker(); }\n'
api = '#include "types.h"\nCR_VERIFIED static inline void worker(void) {\n    CR_OWN struct Obj *p = make();\n    destroy(CR_MOVE(p));\n}\n'
types = '#include "crust.h"\nstruct Obj;\nCR_TRUST_CREATE struct Obj *make(void);\nCR_TRUST_DESTROY void destroy(struct Obj *p);\n'

with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    path = directory / "review.c"
    path.write_text(source)
    (directory / "api.h").write_text(api)
    (directory / "types.h").write_text(types)

    def run(code):
        result = subprocess.run([exe, "coverage", path], text=True, capture_output=True)
        assert result.returncode == code, result
        return json.loads(result.stdout) if code < 2 else result.stderr

    digests = {name: sha256((directory / name).read_bytes()).hexdigest()
               for name in ("types.h", "api.h")}
    inventory = run(0)
    assert inventory["project_headers"] == digests
    worker, entry = inventory["functions"]
    assert worker["function"] == "worker" and worker["status"] == "verified_with_trust"
    assert entry["function"] == "entry" and entry["trust"] == worker["trust"]
    assert worker["declaration_file"].endswith("/api.h") and entry["declaration_file"] == str(path)
    assert worker["trust"] == sorted(inventory["trusted_declarations"])

    (directory / "api.h").write_text(api.replace("destroy(CR_MOVE(p));", ""))
    worker, entry = run(1)["functions"]
    assert worker["code"] == "CR004" and entry["status"] == "unsupported"

    (directory / "api.h").write_text(api.replace("CR_VERIFIED static", "static"))
    worker, entry = run(1)["functions"]
    assert worker["status"] == "unverified" and entry["status"] == "unsupported"

    (directory / "api.h").write_text(api)
    path.write_text(source.replace(" worker(); ", " "))
    (directory / "types.h").write_text(types + "\nstatic inline void legacy(void) { CR_VERIFIED void hidden(void); }\n")
    assert "CR904" in run(2)
    path.write_text(source)

    for directive in ["#if 1\n#endif", '#include "../outside.h"', '#include <outside.h>',
                      '#define worker unknown', '%:define worker unknown',
                      '??=define worker unknown', '_Pragma("clang diagnostic pop")',
                      '#include "api.h"', '#include "missing.h"']:
        (directory / "types.h").write_text(types + "\n" + directive + "\n")
        assert "CR901" in run(2)

    guard = "CRUST_PROJECT_TYPES_H"
    body = f"#ifndef {guard}\n#define {guard}\n" + types + "#endif\n"
    (directory / "types.h").write_text(body)
    (directory / "side.h").write_text('#include "types.h"\n')
    path.write_text('#include "side.h"\n' + source)
    assert run(0)["functions"][-1]["status"] == "verified_with_trust"
    for malformed in [body + "extern int after;\n", body.replace("#endif", "#else\n#endif"),
                      body.replace("#define " + guard, "#define CRUST_PROJECT_OTHER_H"),
                      body.replace(guard, "CRUST_H"), body.replace("#endif", ""),
                      body.replace("struct Obj;", '#include "side.h"\nstruct Obj;')]:
        (directory / "types.h").write_text(malformed)
        assert "CR901" in run(2)
    (directory / "types.h").write_text(body)
    (directory / "side.h").write_text(f"#ifndef {guard}\n#define {guard}\n#endif\n")
    assert "duplicate project header guard" in run(2)
    (directory / "types.h").write_text(types)
    path.write_text('/*\n#include "phantom.h"\n*/\n' + source)
    (directory / "phantom.h").write_text("CR_VERIFIED void absent(void);\n")
    assert "multiline comment" in run(2)
    path.write_text(source)
    (directory / "crust.h").write_bytes(Path(header_path).read_bytes())
    assert run(0)["project_headers"] == digests
    (directory / "crust.h").write_text("#define CR_VERIFIED\n")
    assert "local crust.h differs" in run(2)
    (directory / "crust.h").unlink()
    (directory / "types.h").rename(directory / "outside.h")
    (directory / "types.h").symlink_to(directory / "outside.h")
    assert "regular sibling" in run(2)
