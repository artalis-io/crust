"""Equivalent inline and external source-parameter bindings and admission limits."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    inline, overlay = sys.argv[1:]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "provider.c"

        def run(driver, args, text):
            source.write_text(text)
            return subprocess.run([driver, *args], text=True, capture_output=True)

        def verify(annotation, declaration, preamble, result):
            prefix = '#include "crust.h"\n' if annotation else ''
            marked = ('CR_VERIFIED CR_BORROW' if annotation else '')
            text = prefix + 'struct node { int value; };\n' + preamble + '\n' + declaration.replace('MARK', marked)
            if annotation:
                out = run(inline, ['coverage', source], text)
                ok = out.returncode == 0 and any(row.get("borrowed_return", {}).get("source_parameter") == 0
                                                 for row in json.loads(out.stdout)["functions"])
            else:
                out = run(overlay, ['--source', source, '--admit-function', 'identity', '--shared-return-from', '0'], text)
                record = json.loads(out.stdout)
                ok = out.returncode == 0 and record.get('status') == 'verified_borrowed_return'
                if ok:
                    assert record['ownership'] == record['arithmetic'] == record['witness'] == 'not_run'
                    assert record['borrowed_return']['requires'] == ['live_shared_permission_for_argument_0']
            assert ok == result, (annotation, declaration, out.stdout, out.stderr)

        direct = 'static MARK struct node *identity(struct node *x) { return ((x)); }'
        for annotation in (False, True):
            verify(annotation, direct, '', True)
            verify(annotation, direct.replace('((x))', 'other'), 'static struct node *other;', False)
            verify(annotation, direct.replace('return', 'x->value++; return'), '', False)
            verify(annotation, direct.replace('*x)', 'x[static 1])'), '', False)
            verify(annotation, direct, 'static struct node *identity(struct node *);', False)
        # Configured headers can define a harmless expression or introduce effects
        # at the exact same return. The resolved body determines this judgment.
        verify(False, direct.replace('((x))', 'VALUE(x)'), '#define VALUE(p) ((p))', True)
        verify(False, direct.replace('((x))', 'VALUE(x)'), '#define VALUE(p) ((p)->value++, (p))', False)
        verify(False, direct.replace('*x)', '*volatile x)'), '', False)
        verify(False, direct.replace('static MARK', '__attribute__((naked)) static MARK'), '', False)
    print("Both frontends checked the same source-parameter relation; effectful and redirected results refused.")


if __name__ == "__main__":
    main()
