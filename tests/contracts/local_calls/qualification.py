"""Differential replay of local call CFGs. Run with native crust-ir and optional Lean runner."""
import argparse
import subprocess
import tempfile
from pathlib import Path


def cases():
    snapshots = """crust-ir 1
scalar_function int 32
local_entry 3
size_bits 64
extent_literal 2 8
slot 0 owner
slot 1 allocator
slot 2 symbol
block 0
try_alloc_sized 0 1 2 @1 1 2
block 1
define_int 8 @2
call_local 3 1 0 @3
define_int 4 @4
call_local 3 1 2 @5
destroy_sized_value 0 1 1 1 @6
return_value 1 3
block 2
return_int 0
block 3
argument_int @7
return_value 3 0
"""
    yield "repeated identity calls preserve first result through release", snapshots, True
    yield "substituted later snapshot has wrong release extent", snapshots.replace(
        "destroy_sized_value 0 1 1 1", "destroy_sized_value 0 1 1 3"), False
    yield "argument from unexecuted path", snapshots.replace("return_int 0", "call_local 3 1 0 @8\nreturn_int 0"), False
    yield "callee cannot read caller definition", snapshots.replace("return_value 3 0", "return_value 1 1"), False
    yield "undeclared provider", snapshots.replace("call_local 3", "call_local 4"), False
    yield "ordinary edge cannot enter provider", snapshots.replace("@1 1 2","@1 1 3"), False
    yield "recursive invocation unsupported", snapshots.replace("argument_int @7","argument_int @7\ncall_local 3 3 0 @8"), False
    yield "wrong return conversion unsupported", snapshots.replace("return_value 3 0","return_int 2147483648"), False
    many = snapshots.replace("block 3\nargument_int @7\nreturn_value 3 0",
                             "block 3\nedges 4 5\nblock 4\nargument_int @7\nreturn_value 4 0\nblock 5\nreturn_int 8")
    yield "both returned values satisfy continuation", many, True
    yield "only favorable return satisfies continuation", many.replace("block 5\nreturn_int 8","block 5\nreturn_int 7"), False
    yield "missing return on feasible path", many.replace("block 5\nreturn_int 8","block 5\nreturn"), False
    yield "unsupported possible nonreturning outcome", many.replace("block 5\nreturn_int 8","block 5\nedges 5"), False

    allocation = """crust-ir 1
scalar_function int 32
local_entry 3 3
size_bits 64
extent_literal 2 8
slot 0 owner
slot 1 allocator
slot 2 symbol
slot 3 owner
block 0
define_int 8 @1
call_local 3 0 0 0 @2
present 0 @3 1 2
block 1
destroy_sized_value 0 1 0 1 @4
return_value 0 1
block 2
return_value 0 1
block 3
try_alloc_sized 3 1 2 @5 4 5
block 4
argument_int @6
return_value 4 0
block 5
return_int 0
"""
    yield "conditional allocation with result correlated to owner", allocation, True
    yield "swapped return and ownership correlation", allocation.replace("return_value 4 0","return_int 0"), False
    yield "omitted cleanup on allocating branch", allocation.replace("destroy_sized_value 0 1 0 1 @4\n",""), False
    yield "provider targets unrelated resource", allocation.replace("try_alloc_sized 3","try_alloc_sized 0"), False
    yield "wrong actual resource", allocation.replace("3 0 0 0 @2","3 0 0 3 @2"), False
    yield "wrong formal kind", allocation.replace("local_entry 3 3","local_entry 3 1"), False
    yield "fresh allocation conflicts with live caller owner", allocation.replace("present 0 @3 1 2",
        "call_local 3 0 0 0 @2\npresent 0 @3 1 2"), False

    reader = """crust-ir 1
scalar_function int 32
local_entry 3 4
integer_record 0 8 4 4 0 4
allocator_alignment 1 4
size_bits 64
extent_literal 2 8
slot 0 owner
slot 1 allocator
slot 2 symbol
slot 3 loan
slot 4 loan
block 0
try_alloc_sized 0 1 2 @1 1 2
block 1
define_int 8 @2
store_member 0 0 0 int 32 0 1 0 @3
shared 0 3 @4
shared 0 4 @5
call_local 3 1 0 3 @6
end 3 @7
call_local 3 1 0 4 @8
end 4 @9
destroy_sized_value 0 1 1 4 @10
return_value 1 6
block 2
return_int 0
block 3
load_member 4 0 0 int 32 0 @11
return_value 3 0
"""
    yield "read through remapped shared permissions and preserve both snapshots", reader, True
    only = reader.replace("local_entry 3 4", "local_entry 3 params place 4")
    only = only.replace("call_local 3 1 0 ", "call_local 3 args place ")
    yield "resource-only call checks both live readers", only, True
    yield "fabricated scalar for resource-only prototype", only.replace(
        "call_local 3 args place", "call_local 3 args int 1 0 place"), False
    yield "scalar parameter read in resource-only provider", only.replace(
        "load_member 4 0 0 int 32 0 @11", "argument_int @11"), False
    mixed = only.replace("params place 4", "params place 4 int").replace(
        "place 3 @6", "place 3 int 1 0 @6").replace("place 4 @8", "place 4 int 1 0 @8")
    yield "resource followed by scalar formal", mixed, True
    yield "mixed argument kinds swapped", mixed.replace("place 3 int 1 0", "int 1 0 place 3"), False
    yield "read scalar at formal position one", mixed.replace(
        "load_member 4 0 0 int 32 0 @11", "argument_int 1 @11"), True
    yield "read scalar at resource position", mixed.replace(
        "load_member 4 0 0 int 32 0 @11", "argument_int 0 @11"), False
    permission = """crust-ir 1
scalar_function int 32
local_entry 1 params nullable_shared 0
slot 0 loan
block 0
set_null 0 @1
call_local 1 args place 0 @2
return_value 0 1
block 1
return_int 0
"""
    yield "explicit null satisfies nullable provider", permission, True
    yield "vacant loan cannot supply nullable provider", permission.replace("set_null 0 @1\n","").replace(
        "return_value 0 1","return_value 0 0"), False
    yield "null does not grant active shared permission", permission.replace("params nullable_shared","params shared"), False
    yield "exclusive permission cannot be supplied by a shared loan", only.replace(
        "params place 4","params exclusive 4"), False
    yield "eager shared precondition on ignored argument", only.replace(
        "params place 4","params shared 4").replace("load_member 4 0 0 int 32 0 @11","define_int 8 @11").replace(
        "args place 4 @8","args place 3 @8"), False
    exclusive = only.replace("params place 4","params exclusive 4").replace(
        "shared 0 3 @4\nshared 0 4 @5", "exclusive 0 3 @4").replace(
        "end 3 @7\ncall_local 3 args place 4 @8\nend 4 @9", "end 3 @7").replace(
        "destroy_sized_value 0 1 1 4","destroy_sized_value 0 1 1 3").replace(
        "return_value 1 6","return_value 1 3").replace("load_member 4 0 0 int 32 0 @11","define_int 8 @11")
    yield "exclusive actual supplied to exclusive formal", exclusive, True
    scalars = snapshots.replace("local_entry 3","local_entry 3 params int int").replace(
        "call_local 3 1 0 @3","call_local 3 args int 1 0 int 1 0 @3").replace(
        "call_local 3 1 2 @5","call_local 3 args int 1 0 int 1 2 @5").replace(
        "argument_int @7","argument_int 1 @7")
    yield "independently evaluated multiple scalar arguments", scalars, True
    yield "retired actual reader", reader.replace("1 0 4 @8","1 0 3 @8"), False
    yield "missing initialization premise", reader.replace(
        "store_member 0 0 0 int 32 0 1 0 @3","define_int 8 @3"), False
    yield "provider incorrectly consumes active caller reader", reader.replace(
        "return_value 3 0","end 4 @12\nreturn_value 3 0"), False
    yield "over-budget repeated branching calls", many.replace("destroy_sized_value 0 1 1 1 @6",
        "call_local 3 1 0 @3\n"*20+"destroy_sized_value 0 1 1 1 @6"), False

    for policy in ("preserve", "consume"):
        release = "destroy_with 0 1 @6\n" if policy == "preserve" else ""
        resized = f"""crust-ir 1
scalar_function int 32
local_entry 5 0 3
size_bits 64
extent_literal 2 8
slot 0 owner
slot 1 allocator
slot 2 symbol
slot 3 owner
block 0
try_alloc_sized 0 1 2 @1 1 4
block 1
define_int 8 @2
call_local 5 1 0 0 3 @3
present 3 @4 2 3
block 2
destroy_sized_value 3 1 1 1 @5
return_value 1 1
block 3
{release}return_value 1 1
block 4
return_int 0
block 5
try_resize 0 3 1 2 {policy} @7 6 7
block 6
argument_int @8
return_value 6 0
block 7
return_int 0
"""
        yield f"{policy} resize failure", resized, True
        opposite = "consume" if policy == "preserve" else "preserve"
        yield f"{policy} caller uses wrong failure policy", resized.replace(f" {policy} @7",f" {opposite} @7"), False
        yield f"{policy} aliasing actuals", resized.replace("1 0 0 3 @3","1 0 0 0 @3"), False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--lean", help="Lean executable with ResourceCFG on LEAN_PATH")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        graph = Path(tmp, "call.ir")
        runner = Path(tmp, "Run.lean")
        runner.write_text("import ResourceCFG\n")
        for label, src, ok in cases():
            graph.write_text(src)
            commands = [[args.kernel]]
            if args.lean:
                commands.append([args.lean,"--run",str(runner),"invocation",str(graph)])
            statuses = []
            for cmd in commands:
                r = subprocess.run(cmd, input=src, text=True, capture_output=True)
                statuses.append(r.returncode)
                if r.returncode not in ((0,) if ok else (1, 2)):
                    raise SystemExit(f"{label}: {cmd}: {r.returncode}: {r.stdout}{r.stderr}")
                if cmd != commands[0] and r.stdout.strip() not in ("accepted","rejected","unsupported"):
                    raise SystemExit(f"{label}: invalid replay verdict: {r.stdout}{r.stderr}")
            if len(set(statuses)) != 1:
                raise SystemExit(f"{label}: disagreement on outcome class {statuses}")
            if ok:
                dumped = subprocess.run([args.kernel,"--dump"],input=src,text=True,capture_output=True,check=True)
                subprocess.run([args.kernel],input=dumped.stdout,text=True,capture_output=True,check=True)
            print(label)


if __name__ == "__main__":
    main()
