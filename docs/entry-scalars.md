# Symbolic scalar entry values and relations (M2b)

Status: **implemented and qualified locally (2026-12-08); uncommitted, for
review.** The second of the three M2 increments
([production/buf-on-data-m2-assessment.md](production/buf-on-data-m2-assessment.md)).
It is general: nothing in it names Keel or a particular container. It adds no
arithmetic decision procedure, comparison, reallocation or memory-access
semantics.

## 1. The contract form

A record provider's `entry` object (consumed or borrowed) may add:

```json
"scalars": ["len", "cap", "max_size"],
"relations": [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
```

- **`scalars`** names distinct members whose entry values are symbolic. Each
  must be an unqualified `size_t` member of the container. It may not be the
  first, descriptor or owned member.
- **`relations`** are `a <= b`, or `x > 0 => a <= b`, over declared scalars:
  - `a != b`;
  - no repetition;
  - not without `scalars`.
- **Anything else is refused**, by both normalizers and by lowering against
  the declaration:
  - another relation form, or an undeclared or repeated member;
  - a 32-bit or signed member;
  - a missing member.
- Contracts without `scalars` normalize and lower exactly as before.

## 2. Representation

| Quantity | Representation | What it is not |
|---|---|---|
| A declared member's entry value | A fresh **symbol slot** (`entry_scalar MEMBER SYMBOL`). The member's cell holds `sym:SYMBOL`, and the symbol ranges over the member's type (`0 … 2^64−1` on the target). Lean: cell `.symbol k`, store `k ↦ .range 0 (2^bits − 1)`. Native: `symbols[member]`, `ranges[symbol]`. | Not an allocation extent, not an initialized-memory extent, not a resource identity |
| `len`, `max_size` | Each its own symbol | Never equal to another symbol unless a relation says so, and relations state only `<=` |
| `cap` (the extent member) | Its own symbol, which **is** the child's captured extent K by the existing E6 extent relation (`related(child) = (record, cap)`) | No second symbol is introduced for K, so no equality between independently introduced symbols is manufactured. With a null child, the symbol is only a `size_t` value. |
| A declared relation | A static entry premise over symbols (`entry_relation le A B`, `entry_relation le_if_positive X A B`), in the program, not in the state | Not a fact about the members; not an exit guarantee |
| A `size_t` local read from a member | `load_value LOAN REC MEMBER OFFSET LOCAL SYMBOL`: the local denotes the symbol the load **claims** the member holds. Both engines check the claim against the member's current cell. | A load never invents a value or reuses a stale one |

**The incoming `size_t` formal (assessment only).** M2a declares it and
leaves it unbound. When M2c needs it, the natural representation is the
factory's input token: a fresh symbol spanning `size_t`, produced once at
entry. It establishes only the scalar's type range. It never establishes that
the accompanying byte-source pointer refers to a readable region of that size:
the byte source stays without extent, as in M2a.

## 3. Entry and exit semantics

- **At entry,** each declared member holds its own fresh symbol (E8). Each
  declared relation is a **trusted entry premise** about those symbols (E9).
- **E8 and E9 are explicit receipt premises.** Their keys
  (`E8 scalars=len,cap,max_size`, `E9 len<=cap`,
  `E9 max_size>0=>len<=max_size`) are derived from the contract and must equal
  what lowering reports. Their text states, for E9:

  > at entry, R->len <= R->cap; a trusted entry premise about the entry
  > values, not established here and not an exit guarantee; it says nothing of
  > later contents of these members
- **No exit guarantee about scalars is established.** The exit invariant is
  unchanged from M1 (record identity, evidence, descriptor, child, permissions;
  for shared, every cell unchanged). In particular, a borrowed provider is not
  shown to return `len <= cap`.

## 4. Evidence invalidation

Relations are about **symbols**, which are immutable. Members are rebound by
stores. So **no relation can go stale, and none is carried across a write**:

| Operation | Effect |
|---|---|
| Literal store `r->len = 0` (`store_member`) | The cell becomes an integer. The entry symbol, and every relation naming it, no longer describes `len`. |
| Value store `r->max_size = c` (`store_value`, exclusive only) | The cell holds `c`'s symbol. Relations about `max_size`'s entry symbol no longer describe the member. |
| Any store to the extent member while the child is live | Ends the child's extent relation (existing E6 rule). A return then fails (`CR008`). |
| A later load of a rewritten member | Its claim (the entry symbol) fails: `CR008 value load requires a symbolic member` / `… claims another symbol`. The entry value is never assumed to survive. |

**An entry relation is not an invariant at later program points.** In M2b no
check consumes a relation: they are recorded premises. Their use in
comparisons and checked arithmetic, path by path and only for symbols still
held where they are used, is M2c.

**Authority is unchanged:**

- a shared receiver may load values, but not store them;
- an exclusive receiver may load values and store them;
- release, transfer and re-pointing remain outside both.

## 5. Formal model and soundness

`formal/lean/ResourceCFG.lean`:

- `EntryRelation`, plus `EntryRecord.scalars` and `.relations`, decoded from
  `entry_scalar` / `entry_relation`.
- `entryRoot` places each entry symbol in its member's cell. `entryStarts` gives
  each symbol its type range, applied last, so that `entry_inventory`
  (statement unchanged) still holds, through the new lemma
  `ranges_keep_owners`: a range binding never makes a slot an owner.
- `entryComposes` validates scalars and relations, and the operands of value
  loads and stores. The shared operation list admits `loadValue`; the exclusive
  list admits `loadValue` and `storeValue`.
- The effect `loadValue`, with `checkValueLoad`, and theorem
  `checkValueLoad_claim`: a checked value load reads through a shared loan of the
  record, whose member holds exactly the claimed symbol.
- `storeValue` is admitted in record providers with declared scalars.
  Re-relation of an extent stays creation-only: `relatesTo` requires the
  factory's `ownedExtents`.

**Soundness.** The invocation checks are unchanged. `borrowedProviderInvocation_sound`,
`borrowedScalarProviderInvocation_sound`, `safeProviderInvocation_sound` and
`safeScalarProviderInvocation_sound` cover the extended semantics: they hold
for any program the decoder admits, now including value loads and stores.

**No new axioms.** `#print axioms` for these and `checkValueLoad_claim` gives
`propext` and `Quot.sound`. No existing theorem statement changed.

**Native.** The native implementation matches:

- `EntryScalar` / `EntryRelation`;
- `Op::LoadValue`;
- `entryState` seeding;
- form checks (`invalid entry scalar`, `invalid entry relation`, `invalid
  load_value operands`);
- the authority lists.

## 6. Correspondence

Both checkers (Python and native), with identical traces:

- **Graph headers.** The `entry_scalar` rows name exactly the contract's
  members, in order, each with its own fresh symbol slot (no extent literal).
  The `entry_relation` rows are exactly the contract's relations.
- **Source loads.** `size_t x = r->m;`, with `m` a declared scalar and `r` the
  downcast record, corresponds to the graph's `shared` / `load_value` / `end`
  (event `vload`).
- **Value stores.** `r->m = x;` corresponds to `store_value` (event `vstore`).
- **Refused:** a load of an undeclared member, or any other `size_t`
  initializer: `unsupported size_t local initializer`.

## 7. Qualification

### `contracts/entry-scalars-graphs` (27 graphs)

Kernel and Lean verdicts agree on all 27. For the 11 borrowed graphs that are
not refused, their return states agree.

| Group | Result |
|---|---|
| Valid entry values: none read; all read; `cap`'s value stored into `max_size`; `len` rebound by a literal; a consumed record with scalars | accepted |
| Missing initialization: load of an undeclared member | `CR008` |
| Value load or store without declared scalars | unsupported |
| Incorrect types: 32-bit, signed, descriptor and owned members as scalars | unsupported |
| Inconsistent relations: an undeclared member, a member with itself, a repetition, a conditional on an undeclared member | unsupported |
| Distinct symbols as equal: two members sharing one symbol | unsupported |
| Distinct symbols as equal: a load claiming another member's symbol, or an unrelated symbol | `CR008` |
| `cap` and the child extent: `cap`'s symbol the record key | unsupported |
| `cap` and the child extent: relation through `len`, release through `cap` | `CR008` |
| Writes: a load of `len` after a literal store, and after a value store | `CR008` |
| Writes: `cap` rebound while the child is live | `CR008` |
| Shared value store; shared literal store; exclusive record release | unsupported |

### `contracts/entry-scalars` (18 cases, 5 corruptions)

Every case goes through both routes, which agree on the status and the
refusal. The verified cases also require:

- identical graphs, premises, guarantees and correspondence records;
- Lean replay accepted;
- a native AddressSanitizer run (child live, and null).

| Group | Result |
|---|---|
| Scalars declared; all read; `cap` → `max_size`; `len` rebound | verified, both routes |
| A load after a write; `cap` rebound while the child is live | rejected `CR008` |
| Shared value store | unsupported (authority) |
| Load of an undeclared member | unsupported |
| A comparison of entry values | unsupported in M2b; verified since M2c ([checked-arithmetic.md](checked-arithmetic.md)) |
| Signed, 32-bit or missing member | unsupported: `entry scalar member differs from its contract` |
| Owned member as a scalar; relation on an undeclared member; with itself; repeated; relations without scalars; another relation form | refused at the contract |

Corruptions refused by **both** correspondence checkers, with identical
traces, after both engines accept the corrupted graph:

- a declared relation dropped;
- a different member loaded;
- a different member stored;
- an entry scalar and its load dropped;
- `max_size` undeclared in contract **and** graph, with its load dropped.

### Unchanged

- M1 (38 graphs; 21 fixtures, 6 corruptions);
- M2a (18 graphs; 26 cases, 6 corruptions);
- consumed records (26) and exported records (36).

## 8. Production assessment: `buf_on_data`

Under the M2a signature with E8/E9 declared (`len`, `cap`, `max_size`;
`len <= cap`; `max_size > 0 => len <= max_size`), both routes refuse
identically, at the same point as under M2a:

```
CR851: provider formal len outside its admitted use (line 11) on buf_on_data
```

**Line 11** is
`if (br->max_size > 0 && len > br->max_size - br->len)`. Every operation on it
is M2c:

- a comparison of a member value with a constant;
- a comparison of the `size_t` formal with a difference of two entry values;
- the checked subtraction `max_size − len`.

Entry-value admission is not production verification. The inventory is
unchanged.

## 9. The M2b / M2c boundary

| M2b (this increment) | M2c (since implemented: [checked-arithmetic.md](checked-arithmetic.md)) |
|---|---|
| Entry symbols for declared `size_t` members; type ranges | The `size_t` formal as a token symbol |
| Declared relations, recorded as trusted entry premises (E9) | Their use: comparisons and path facts over symbols, with an exact decision procedure implemented natively and in Lean |
| Value loads (claim-checked) and value stores | Checked `+`, `−` and `× constant` over symbols, with representability obligations |
| Invalidation by rebinding: no relation describes a rewritten member | Relations surviving or re-established across writes (relational mutation) |
| No exit guarantee about scalars | Any scalar exit guarantee |

The `max_size == 0` addition `len + n` stays an obligation CRust refuses to
discharge without a source guard or an independently established contract
([production/buf-on-data-addition-bound.md](production/buf-on-data-addition-bound.md)).
