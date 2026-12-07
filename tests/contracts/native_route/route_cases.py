"""The configured cases of the native route (N2), shared by its differential and
the N4 standalone qualification.

`CASES` are single-function verifications: (label, source, function, rows,
includes). `COMPOSE` are same-unit producer and consumer pairs: (label, source,
producer, consumer, interface, producer spec, consumer spec).
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[3]
typed = root / "tests/contracts/typed_instances"
records = root / "tests/contracts/exported_records"
interfaces = json.loads((typed / "interfaces.json").read_text())
ALIGN = {"pool": 16, "arena": 8}
QUERY = {"pool": "pool_valid", "arena": "arena_valid"}
POOL = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
            descriptor="alloc", owned="data", extent="cap")
FIXED = dict(POOL, discarded=[1, 2], input=-1)
ARENA = dict(allocator=0, discarded=[], input=1, container="arena_buf", first_member="base", alignment=8,
             descriptor="arena", owned="bytes", extent="size")
POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
ARENA_IN = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="bytes",
                nullable=True, extent="size")


def base_rows(interface, alignment="default"):
    rows = json.loads(json.dumps(interfaces[interface]))
    acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
    alignment = ALIGN[interface] if alignment == "default" else alignment
    if alignment is None:
        acquire["parameter"].pop("alignment", None)
    else:
        acquire["parameter"]["alignment"] = alignment
    return rows


def instance_rows(name, interface, formals, alignment="default"):
    return base_rows(interface, alignment) + [{"function": name, "linkage": "external", "effect": "scalar_function",
                                               "evidence": "definition",
                                               "parameter": [{"allocator": i} for i in range(formals)]}]


def factory_rows(name, interface, spec, alignment="default"):
    return base_rows(interface, alignment) + [
        {"function": QUERY[interface], "linkage": "internal", "effect": "descriptor_query", "evidence": "definition",
         "parameter": {"descriptor": 0}},
        {"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition", "parameter": spec}]


def provider_rows(name, interface, entry):
    return base_rows(interface) + [{"function": name, "linkage": "external", "evidence": "definition",
                                    "permissions": [{"parameter": 0, "permission": "owned"}],
                                    "effects": [{"consume": 0}], "result": {"void": True}, "entry": entry}]


TYPED_INC = [typed / "include"]
RECORD_INC = [records / "include", typed / "include"]
CASES = []  # (label, source, function, rows, includes)
for name, (interface, formals) in {
        "pool_mixed": ("pool", 1), "pool_pointer": ("pool", 1), "pool_siblings": ("pool", 1), "pool_reacquire": ("pool", 1),
        "two_pools": ("pool", 2), "arena_mixed": ("arena", 1), "arena_pointer": ("arena", 1),
        "uninitialized_read": ("pool", 1), "read_after_release": ("pool", 1), "stale_reacquire": ("pool", 1),
        "wrong_instance": ("pool", 2), "wrong_size": ("pool", 1), "short_extent": ("pool", 1), "two_records": ("pool", 1)}.items():
    CASES.append((f"instance {name}", typed / "fixtures" / f"{name}.c", name, instance_rows(name, interface, formals), TYPED_INC))
CASES.append(("instance no_alignment", typed / "fixtures/no_alignment.c", "no_alignment",
              instance_rows("no_alignment", "pool", 1, None), TYPED_INC))
CASES.append(("instance weak_alignment", typed / "fixtures/weak_alignment.c", "weak_alignment",
              instance_rows("weak_alignment", "pool", 1, 4), TYPED_INC))
for name, (interface, spec) in {
        "pool_factory": ("pool", POOL), "arena_factory": ("arena", ARENA), "pool_fixed": ("pool", FIXED),
        "leak_partial": ("pool", POOL), "wrong_cleanup_size": ("pool", POOL), "unchecked_limit": ("pool", POOL),
        "zero_capacity": ("pool", POOL), "cap_from_limit": ("pool", POOL), "cap_constant": ("pool", POOL),
        "reassigned_size": ("pool", POOL), "cap_before_data": ("pool", POOL), "descriptor_unset": ("pool", POOL),
        "child_extracted": ("pool", POOL), "null_after_success": ("pool", POOL), "convert_discarded": ("pool", POOL),
        "null_callback": ("pool", POOL), "capacity_read": ("pool", POOL), "no_validity_check": ("pool", POOL),
        "validity_voided": ("pool", POOL)}.items():
    CASES.append((f"factory {name}", records / "fixtures" / f"{name}.c", name, factory_rows(name, interface, spec), RECORD_INC))
CASES += [
    ("factory extent member substituted", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", dict(POOL, extent="max_size")), RECORD_INC),
    ("factory owned member substituted", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", dict(POOL, owned="alloc")), RECORD_INC),
    ("factory exit alignment above the guarantee", records / "fixtures/arena_factory.c", "arena_factory",
     factory_rows("arena_factory", "arena", dict(ARENA, alignment=16)), RECORD_INC),
    ("factory without a declared alignment", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", POOL, None), RECORD_INC),
    ("factory pool_pair_make", records / "fixtures/pool_pair.c", "pool_pair_make",
     factory_rows("pool_pair_make", "pool", POOL), RECORD_INC),
    ("factory arena_pair_make", records / "fixtures/arena_pair.c", "arena_pair_make",
     factory_rows("arena_pair_make", "arena", ARENA), RECORD_INC),
]
for name, interface, entry, source in (
        ("pool_dispose", "pool", POOL_IN, "pool_dispose"), ("arena_dispose", "arena", ARENA_IN, "arena_dispose"),
        ("pool_dispose_len", "pool", dict(POOL_IN, extent="len"), "pool_dispose_len"),
        ("pool_twin", "pool", POOL_IN, "pool_twin"), ("pool_inspect", "pool", POOL_IN, "pool_inspect"),
        ("pool_pair_dispose", "pool", POOL_IN, "pool_pair"), ("arena_pair_dispose", "arena", ARENA_IN, "arena_pair"),
        ("pool_pair_dispose_len", "pool", dict(POOL_IN, extent="len"), "pool_pair")):
    CASES.append((f"provider {name}", records / "fixtures" / f"{source}.c", name, provider_rows(name, interface, entry), RECORD_INC))
COMPOSE = [("pool pair", records / "fixtures/pool_pair.c", "pool_pair_make", "pool_pair_dispose", "pool", POOL, POOL_IN),
           ("arena pair", records / "fixtures/arena_pair.c", "arena_pair_make", "arena_pair_dispose", "arena", ARENA, ARENA_IN),
           ("pool pair, len consumer", records / "fixtures/pool_pair.c", "pool_pair_make", "pool_pair_dispose_len", "pool",
            POOL, dict(POOL_IN, extent="len"))]

