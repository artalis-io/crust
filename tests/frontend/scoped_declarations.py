"""Both sides of the declaration-closure and inferred string-array boundaries."""
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/admission"))
from translation import Translation

clang, plugin = map(Path, sys.argv[1:])
enum = "typedef enum { small = 1, wide = 1u << 31 } Flags;\n"
with tempfile.TemporaryDirectory() as work:
    source = Path(work).resolve() / "provider.c"
    for prefix, body, refusal in [
        (enum, "return 1;", None),
        ('#pragma clang diagnostic ignored "-Wc23-extensions"\n' + enum, "return wide != 0;", "wide enumerator"),
        (enum, "return small;", "wide enumerator"),
        (enum, "return sizeof(Flags);", "wide enumerator"),
        (enum + "#define VALUE wide\n", "return VALUE;", "wide enumerator"),
        ("", enum + "return 1;", "wide enumerator"),
        ("", 'static const char lut[] = "0"; return lut[0];', None),
        ("", 'static char lut[] = "0"; return lut[0];', "unsupported type spelling"),
        ("", "static const char lut[] = {1}; return lut[0];", "unsupported type spelling"),
    ]:
        source.write_text(prefix + "int provider(void) {" + body + "}\n")
        tx = Translation(clang, [source], [], [], [], scoped_admission=True)
        try:
            tx.parse(source, plugin, ["provider"], literal_array_bounds=True)
        except ValueError as error:
            assert refusal and refusal in str(error), error
        else:
            assert refusal is None, (prefix, body)
        finally:
            tx.close()
