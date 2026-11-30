"""Exercise the constructor/method/destructor and public-precondition boundaries together."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

launcher, checkout, *system = sys.argv[1:]
root = Path(__file__).resolve().parents[2]
keel = Path(checkout)
client_file = root/"tests/production/mutable_client.c"
factory_file = keel/"src/protocols/http/http_body_reader_buffer.c"
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    reader = tmp/"http_body_reader_buffer.c"
    client = tmp/"client.c"
    source = factory_file.read_text().replace('"../../allocator_validate.h"','"allocator_validate.h"')
    caller = client_file.read_text().replace("    KlHttpBodyReader *reader =", "    if (!(size_t)limit) return;\n    KlHttpBodyReader *reader =")
    checks = [
        ("compatible method replaced", source.replace(
            "static void buf_on_complete", "static int other(KlHttpBodyReader *self, const char *data, size_t len) { return 0; }\nstatic void buf_on_complete"
        ).replace("br->base.on_data = buf_on_data;", "br->base.on_data = other;"),caller,
         "did not install the checked mutable method"),
        ("two live owners with different guards",source,caller.replace("void *limit)", "void *limit, void *other)").replace(
            'reader->on_data(reader, "x", 1);',
            'KlHttpBodyReader *second = kl_http_body_reader_buffer(allocator, request, other); '
            'if (second) { second->on_data(second, "x", 1); second->destroy(second); }'
        ),"positive limit"),
        ("unguarded client", source, caller.replace("if (!(size_t)limit) return;", ""), "positive limit"),
        ("guard checks unrelated argument",source,caller.replace("(size_t)limit","(size_t)(void *)request"),"plain binding"),
        ("span exceeds object",source,caller.replace('"x", 1','"x", 3'),"literal span"),
        ("shared view",source,caller.replace('reader->on_data(reader, "x"', 'const KlHttpBodyReader *early = reader; reader->on_data(reader, "x"').replace('KlHttpBodyReader *last =','(void)early; KlHttpBodyReader *last ='),"unborrowed"),
        ("uninitialized prefix",source.replace("br->len = 0;","br->len = 1;"),caller,"empty initialized prefix"),
        ("unbounded initial capacity",source.replace("init_cap = max_size;","init_cap = 2048;"),caller,"bound constructed"),
        ("destructor depends on old length",source.replace("if (br->data)","if (br->len > 0) return;\n    if (br->data)"),caller,"discharge complete"),
    ]
    for label,f,c,why in checks:
        reader.write_text(f)
        client.write_text(c)
        result=subprocess.run([launcher,"--provider",reader,root/"src/production/keel.json",
            "--client",client,"feed_reader","--allocator-source",keel/"src/allocator.c",
            "--method",root/"src/production/keel-mutation.json","positive-limit",
            "-I",keel/"include","-I",keel/"src",*sum((["--system",s] for s in system),[])],
            capture_output=True,text=True,timeout=60)
        report=json.loads(result.stdout)
        assert result.returncode == 1 and why in report["reason"],(label,report)
print(f"{len(checks)} linked mutation cases passed")
