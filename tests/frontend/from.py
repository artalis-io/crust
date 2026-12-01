"""Returned permissions must follow the annotated parameter declaration."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


PRELUDE = """#include "crust.h"
struct Item { int x; };
CR_TRUST_CREATE struct Item *make(void);
CR_TRUST_DESTROY void drop(struct Item *);
CR_TRUST_INSPECT void inspect(struct Item *);
"""
SHARED = """CR_TRUST_RETURN_SHARED struct Item *choose(
    CR_BORROW struct Item *first, int tag, CR_LIFETIME_SOURCE struct Item *last);
"""
BODY = """CR_VERIFIED void run(int tag) {
    CR_OWN struct Item *left = make();
    CR_OWN struct Item *right = make();
    CR_BORROW struct Item *held = choose(left,tag,right);
    drop(CR_MOVE(left));
    inspect(held);
    CR_END(held);
    drop(CR_MOVE(right));
}
"""


def main():
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/"unit.c"

        def run(decl, body, expected, code=None):
            source.write_text(PRELUDE+decl+body)
            result = subprocess.run([sys.argv[1],"coverage",source],capture_output=True,text=True)
            data = json.loads(result.stdout)
            row = data["functions"][-1]
            assert row["status"] == expected and result.returncode == int(expected!="verified_with_trust"), (row,result)
            if code:
                assert row.get("code") == code, row
            return data

        def verify(decl, body):
            return run(decl,body,"verified_with_trust")["trusted_borrowed_returns"]["choose"]

        info = verify(SHARED,BODY)
        assert info["source_parameter"] == 2 and info["permission"] == "shared"
        assert info["source_selection"] == "explicit" and info["call_scoped_shared_parameters"] == [0]
        assert verify(SHARED.replace("last","origin").replace("first","context"), BODY) == info
        alias_order = SHARED.replace("CR_BORROW", "SWAP").replace("CR_LIFETIME_SOURCE","CR_BORROW").replace("SWAP","CR_LIFETIME_SOURCE")
        swapped = BODY.replace("choose(left,tag,right)","choose(right,tag,left)")
        assert verify(alias_order,swapped)["source_parameter"] == 0
        run(alias_order,BODY,"rejected","CR003")
        run(SHARED,BODY.replace("choose(left,tag,right)","choose(left,tag,left)"),"rejected","CR003")
        verify(SHARED,BODY.replace("choose(left,tag,right)","choose(right,1,right)"))
        nested = BODY.replace("CR_BORROW struct Item *held = choose(left,tag,right);",
                              "CR_BORROW struct Item *outer = right;\n"
                              "    CR_BORROW struct Item *held = choose(left,tag,outer);").replace(
                                  "CR_END(held);", "CR_END(held); CR_END(outer);")
        verify(SHARED,nested)
        run(SHARED,nested.replace("CR_END(held); CR_END(outer);",
                                  "CR_END(outer); CR_END(held);"),"rejected","CR003")
        mutable = SHARED.replace("RETURN_SHARED","RETURN_MUT")
        mutable_body = BODY.replace("CR_BORROW struct Item *held","CR_MUT struct Item *held")
        verify(mutable,mutable_body)
        run(mutable,mutable_body.replace("choose(left,tag,right)","choose(right,tag,right)"),"rejected","CR003")
        run(SHARED.replace("CR_LIFETIME_SOURCE ",""),BODY,"unsupported")
        run(SHARED.replace("CR_BORROW ", "CR_LIFETIME_SOURCE "),BODY,"unsupported")
        run(SHARED.replace("CR_BORROW ",""),BODY,"unsupported")
        run(SHARED.replace("struct Item *last","struct Item last[static 2]"),BODY,"unsupported")
        run(SHARED.replace("struct Item *first","struct Item first[static 2]"),BODY,"unsupported")
        run(SHARED,BODY.replace("choose(left,tag,right)","choose(left,tag++,right)"),"unsupported")
        legacy = "CR_TRUST_RETURN_SHARED struct Item *choose(struct Item *p);\n"
        assert verify(legacy,BODY.replace("choose(left,tag,right)","choose(right)"))["source_selection"] == "elided"

        provider = SHARED.replace("CR_TRUST_RETURN_SHARED", "static CR_VERIFIED CR_BORROW").replace(
            "*last);", "*last) { return last; }")
        checked = run(provider,BODY,"verified_with_trust")
        assert checked["functions"][0]["borrowed_return"]["evidence"] == "direct_return_of_bound_parameter"
        assert not any(t.startswith("choose=") for t in checked["functions"][-1]["trust"])
        assert "choose" not in checked["trusted_borrowed_returns"]
        assert checked["verified_borrowed_returns"]["choose"]["source_parameter"] == 2
        # Independently identify each actual by its declaration site. Keep this
        # assertion separate from the provider inventory produced by the frontend.
        dumped = subprocess.check_output([sys.argv[1], "dump-ir", source], text=True)
        client_ir = json.loads(dumped)[-1]["ir"]
        operations = [line.split(" @")[0].strip() for line in client_ir.splitlines()]
        allocs = [line.split()[1] for line in operations if line.startswith("alloc ")]
        loans = [line.split()[1:] for line in operations if line.startswith("shared ")]
        consumed = [line.split()[1] for line in operations if line.startswith("destroy ")]
        reads = [line.split()[1] for line in operations if line.startswith("read ")]
        ends = [line.split()[1] for line in operations if line.startswith("end ")]
        assert len(allocs) == len(loans) == 2 and consumed == allocs
        assert [owner for owner, _ in loans] == allocs
        assert ends == [binding for _, binding in loans] and reads == [loans[1][1]]
        checked_mut = provider.replace("CR_VERIFIED CR_BORROW", "CR_VERIFIED CR_MUT")
        run(checked_mut, mutable_body,"verified_with_trust")
        wrong = run(provider.replace("return last;", "return first;"),BODY,"unsupported")
        assert wrong["functions"][0]["status"] == "rejected" and wrong["functions"][0]["code"] == "CR007"
        extra = run(provider.replace("return last;", "inspect(first); return last;"),BODY,"unsupported")
        assert extra["functions"][0]["status"] == "unsupported"

        for invalid in ("CR_LIFETIME_SOURCE int global;",
                        "void unrelated(CR_LIFETIME_SOURCE struct Item *item);"):
            source.write_text(PRELUDE+invalid)
            refusal=subprocess.run([sys.argv[1],"check",source],text=True,capture_output=True)
            assert refusal.returncode==2 and "CR904" in refusal.stderr, refusal
        print("Explicit, elided, checked and assumed borrowed-return cases passed")


if __name__ == "__main__":
    main()
