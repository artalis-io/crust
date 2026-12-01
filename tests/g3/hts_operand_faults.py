"""Alter both the emitted effect and its trace, retaining the native AST."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/contracts"))
from check import check
from schema import Unsupported
from view_source import ByteLower


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("kernel","audit","clang","system"):
        parser.add_argument("--"+name,required=True,type=Path)
    args=parser.parse_args()
    fixture=ROOT/"tests/g3/hts"
    args.include=[fixture/"upstream"]
    args.source=fixture/"upstream/kstring.h"
    args.client=fixture/"client.c"
    args.contracts=fixture/"contract.json"
    args.system=[args.system]
    args.dump_dir=args.lean=None

    original=ByteLower.emit
    for operation,diagnostic in (("view_bind","lowered view backing differs from source"),
                                 ("try_replace","source call differs from lowered operation")):
        injections=[]
        def change_operand(lower,state,effect,node):
            words=effect.split()
            if words[0]==operation:
                injections.append((lower.source_stack[-1],words[1],lower.root))
                words[1]=str(lower.root)
                effect=" ".join(words)
            return original(lower,state,effect,node)
        with patch.object(ByteLower,"emit",change_operand):
            try:
                check(args)
            except Unsupported as exc:
                if diagnostic not in str(exc):
                    raise
            else:
                raise AssertionError(f"source checking accepted altered {operation}")
        assert injections
        print(json.dumps({"altered":operation,"effects":len(injections),"detected":diagnostic}))


if __name__=="__main__":
    main()
