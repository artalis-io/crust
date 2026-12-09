"""Textual graphs of record providers with path arithmetic (M2c), shared by the qualification
scripts in this directory."""

MAX64 = 2 ** 64 - 1

# LimitBuf (tests/contracts/entry_scalars/include/limited.h): len 2, cap 3, max_size 4 with entry symbols
# 4, 5, 6; the size formal (ordinal 2) is local 7 with symbol 8; slot 9 holds the path facts.
RECORD = ("typed_record 0 72 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8 "
          "uint:32:56:4 long:64:64:8")
SYMBOL = {2: 4, 3: 5, 4: 6}
OFFSET = {2: 256, 3: 320, 4: 384}
FREE = list(range(20, 100, 2))  # extent locals 20, 22, ...; their result symbols 21, 23, ...


RECORD32 = "typed_record 0 36 4 32 desc:32:8:4 own:32:12:4 uint:32:16:4 uint:32:20:4 uint:32:24:4 uint:32:28:4 int:32:32:4"


def header(bits=64, relations=("le 2 3", "le_if_positive 4 2 4"), mode="exclusive", facts=True):
    rows = ["crust-ir 1", "scalar_function int 32", RECORD if bits == 64 else RECORD32, "aggregate_borrow 1 0 3", "owned_field 3 0 1",
            f"entry_record 1 0 2 {8 if bits == 64 else 4}", "entry_descriptor 0 0", "entry_child 3 3 nullable", f"receiver {mode}",
            "entry_scalar 2 4", "entry_scalar 3 5", "entry_scalar 4 6", *[f"entry_relation {r}" for r in relations],
            "provider_input 1 byte_source", "provider_input 2 size"]
    rows += ["path_facts 9", "input_value 2 7 8"] if facts else []
    rows += ["allocator_instance 0", f"size_bits {bits}", f"extent_literal 2 {72 if bits == 64 else 36}", "slot 0 allocator", "slot 1 owner",
             "slot 2 symbol", "slot 3 owner", "slot 4 symbol", "slot 5 symbol", "slot 6 symbol", "slot 7 extent",
             "slot 8 symbol", "slot 9 facts", "slot 10 loan", "slot 11 extent", "slot 12 extent", "slot 13 extent"]
    for k in range(14, 100):
        rows.append(f"slot {k} {'extent' if k % 2 == 0 else 'symbol'}" if k >= 20 else f"slot {k} extent")
    return "\n".join(rows) + "\n"


def load(member, local, at=10, claim=None, bits=64):
    offset = OFFSET[member] if bits == 64 else {2: 128, 3: 160, 4: 192}[member]
    return [f"shared 1 10 @{at}", f"load_value 10 0 {member} {offset} {local} "
                                  f"{SYMBOL[member] if claim is None else claim} @{at}", f"end 10 @{at}"]


def block(n, lines, term):
    return f"block {n}\n" + "".join(f"  {x}\n" for x in list(lines) + [term])


L, C, X, N = "v:11", "v:12", "v:13", "v:7"   # len, cap, max_size (once loaded), the size formal
LOADS = load(2, 11) + load(3, 12) + load(4, 13)


def loads(bits):
    return load(2, 11, bits=bits) + load(3, 12, bits=bits) + load(4, 13, bits=bits)


def straight(ops, bits=64, **kw):
    """Loads, then the operations, then return 1."""
    return header(bits, **kw) + block(0, loads(bits) + ops, "return_int 1")


def guarded(cond, ops, other=("return_int 0",), bits=64, **kw):
    """Loads; if cond then ops (return 1) else return 0."""
    op, a, b = cond
    return (header(bits, **kw) + block(0, loads(bits), f"compare_branch {op} {a} {b} @11 1 2") +
            block(1, ops, "return_int 1") + block(2, [], other[0]))


def add(a, b, k=0):
    return f"value_add {FREE[k]} {a} {b} {FREE[k] + 1} @12"


def sub(a, b, k=0):
    return f"value_sub {FREE[k]} {a} {b} {FREE[k] + 1} @12"


M = f"c:{MAX64}"
