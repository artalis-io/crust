# Borrowed-receiver providers

Status: **M1. Accepted.** Local release qualification 86/86; hosted run 48096856698 at `8f11583` passed; production inventory admitted ([qualification.md](qualification.md)). The M2 assessment is [production/buf-on-data-m2-assessment.md](production/buf-on-data-m2-assessment.md). This is the first of the five increments proposed in
[production/buffer-reader-lifecycle-assessment.md](production/buffer-reader-lifecycle-assessment.md) §4.
It is generic: nothing in the effect, the kernel, the Lean model or the
correspondence names Keel.

## 1. The contract form

A provider whose receiver the caller **lends** (keeps ownership of) has the
consumed-record contract's `entry` object, with a loan permission instead of
`owned` and no effect:

```json
{"function": "F", "linkage": "internal", "evidence": "definition",
 "permissions": [{"parameter": 0, "permission": "shared" | "exclusive"}],
 "effects": [], "result": {"void": true},
 "entry": {"container": ..., "first_member": ..., "alignment": ..., "descriptor": ...,
           "owned": ..., "nullable": ..., "extent": ...}}
```

Both normalizers (`function_effects.normalize` and its native port in
`native_route.cpp`) produce `effect: "borrowed_record"`, parameter
`{receiver: 0, mode, ...entry}`. Any other permission or effect, a second
formal, or a non-void result is refused (`unsupported borrowed-receiver entry
contract`). The consumed-record form (`owned` + `consume`) is unchanged.

Lowering emits the consumed-record entry inventory with two differences:

| | Consumed record | Borrowed receiver |
|---|---|---|
| Shape header | `aggregate_drop` | `aggregate_borrow` |
| Mode header | none | `receiver shared` or `receiver exclusive` |
| E3 premise key | `E3 transfer` | `E3 loan mode=<mode>` |
| Obligation at return | the record and its child discharged | the record and its child given back, invariant re-established |

## 2. Authority and permissions

**The caller's authority.** The caller owns R and its child C, and keeps that
ownership throughout. It alone may release R, transfer R, or change R's
allocator designation. It lends R for the duration of the call, in the
declared mode.

**What the provider may do.** Its authority is an explicit operation list,
checked on every instruction by both engines (kernel `checkInstructionForms`,
Lean `entryComposes`) before any path is explored. An operation outside the
list is refused as `unsupported` (`CR900`), whatever any later return would
look like. **No restriction rests on the exit check alone.**

| Operation | Shared | Exclusive |
|---|---|---|
| Shared loans of R or C, their end | yes | yes |
| Exclusive loans | no | yes |
| Member loads, pointer tests, descriptor loads, scalar literals | yes | yes |
| Integer member stores | no | yes |
| Release of C through its member (descriptor instance, related extent member) | no | only if the entry admits a null child |
| Nulling C's member | no | the same condition |
| Release, move or export of R | no | no |
| Move of C | no | no |
| Descriptor or pointer stores | no | no |
| Acquisition | no | no |

- **Why a shared receiver cannot mutate or consume:** no write, release, move
  or store is on its list (allow-list). In addition, the Lean exit predicate
  requires every cell of R to equal its entry value (exit invariant). Both.
- **Why an exclusive receiver cannot consume or transfer R:** no release, move
  or export of R is on its list, so the operation is refused where it occurs
  (allow-list). The exit invariant would also reject it (R must be live in its
  entry lifetime), but it is not what excludes it.
- **Child operations of an exclusive receiver:** releasing C through its
  member and nulling the member, when the entry admits a null child
  (allow-list). Whether the record is left in a valid state (the member nulled
  after the release; the extent member not overwritten while C is live) is the
  exit invariant's.
- **Reusing the consumed-provider entry state** grants no ownership authority:
  the entry state is only the premised starting store. What a provider may do
  with it is the operation list, and the shape `aggregate_borrow`, which both
  engines require together with the declared mode.

## 3. Entry and exit invariants

The **entry** invariant is the consumed-record provider's (E1–E7), except that
E3 is a loan:

> E3 loan (*mode*): the caller lends R and every child R owns for the call and
> keeps their ownership; [shared: the call may read R and its child, and
> writes, releases, moves or replaces none of them (every cell of R is
> unchanged at every return) | exclusive: the call may write R's members and
> its child within the admitted record operations]; at every normal return R is
> given back in its entry lifetime with E1 and E4–E6 re-established, checked at
> every return on the actual exit state; no other place owns R or its child,
> and none holds an outstanding loan of either.

`entry_premises` (Python) and `entryPremises` (native) derive the text from
the contract and refuse any omission of a required element, as for E1–E7.

The **exit** invariant is checked at **every** return, on the **actual** exit
state. It is the same predicate in both engines (Lean `borrowHolds`, kernel
`borrowedReturn`):

| Preserved | How it is checked |
|---|---|
| Allocation identity and lifetime | R is live in its entry lifetime: Lean `live.identity = .incoming root`; native the entry incarnation |
| Allocator provenance and extent evidence | R's binding is from instance I with the entry key; Lean `live.evidence` equals the entry evidence; native extent, alignment and instance equal the entry's |
| Declaration | Lean: the object's declaration is the configured layout's |
| Descriptor storage identity and designation | the descriptor cell still references D, and D still designates I (`designated`) |
| The child (installed or empty state, §3.1) | as below |
| Outstanding obligations | nothing other than R and C is live (`CR004` scan over every other slot) |
| Caller-visible permissions | R and C are unlent at return (`CR003` otherwise) |
| Field values (shared only) | every cell of R equals its entry value |

### 3.1 The child resource invariant

The record's identity is fixed: R is the same allocation, in the same
lifetime, at every return. The child slot has exactly two permitted states at
a return:

- **Installed:** the entry child itself (Lean `.incoming child`; native the
  entry incarnation), from I, installed in R's entry lifetime through its
  member, related to the extent member in that lifetime, and unlent.
- **Empty:** the member is null. Permitted only when the entry admits a null
  child (`nullable`).

**Installed to empty** is the only transition: an exclusive receiver, with a
nullable entry, releases C through its member and then nulls the member. The
release discharges C's ownership obligation: it names C's live base, the
instance designated by R's descriptor member, and the captured extent through
the related extent member, all checked by the engines. The caller then holds a
record in the empty state, which its own entry premises already admit.

What looks like a conflict, "the entry child's identity is preserved" next to
"the child may be released", is this disjunction: a return gives back either
that same child or no child. It never gives back another one.

**Unsupported:**

- empty to installed (no acquisition);
- replacing C (no acquisition or resize);
- moving C;
- any release of C under a live-only entry.

**Rejected by the exit invariant:**

- releasing C without nulling the member (`CR007`);
- overwriting the extent member while C is live (`CR008`).

**Reallocation (M3) assessment.** The receiver part of the invariant (R's
identity, lifetime, evidence and designation) needs no change for
reallocation, since realloc replaces only the child. The child part does
change. A successful realloc gives the member a **new** child identity, so
"installed" would generalize from *the entry child* to *a live child from I,
installed in R's entry lifetime and related to the extent member*: the
exported-record exit's child condition (`exportChild` / `MeetsEntry`). The
failure edge keeps the entry child. That generalization relaxes only the
child's identity, never R's, and needs the success edge to re-relate the
extent member (today `store_value` re-relates only at creation). It is not
implemented here.

**Preserving the invariant is not preserving every field value.** An exclusive
receiver may change members no premise relates (`b->len = 0` verifies), and
may empty the child where admitted (`pool_clear_child` verifies).

**Field initialization.** No admitted operation de-initializes a cell; the
descriptor cell is checked explicitly; a shared receiver's cells are checked
equal. Members the entry does not establish (for example a length member) are
not initialized cells at entry, and a typed load of them is rejected (`CR008`).
The extent member holds K by E6, but the instance route carries it as the
relation, not as an initialized typed cell, so a typed load of it is also
rejected: an incompleteness (M2, entry scalar cells), not an unsoundness.

## 4. Lean model and soundness

`formal/lean/ResourceCFG.lean` adds, without changing any existing statement:

- `ReceiverMode`, and `Program.borrowShape` / `Program.receiver`, decoded from
  `aggregate_borrow` and `receiver`;
- in `entryComposes`, the shape and the mode declared together, and the shared
  operation list;
- `borrowChild`, `borrowHolds` (the exit predicate of §3), and
  `borrowedProviderInvocation := checkOutcomes .void p [] (fun f _ => borrowHolds p f)`;
- `borrowOutcomes` / `borrowExitsReport` and the runner command
  `borrow-exits` (every reached return state, canonically, with whether
  `borrowHolds` holds of it);
- `main invocation` dispatches a borrowed receiver to
  `borrowedProviderInvocation`.

Theorems (no new axioms; `#print axioms` gives `propext` and `Quot.sound`,
as for `checkOutcomes_sound`):

```lean
theorem borrowedProviderInvocation_sound (ok : borrowedProviderInvocation p fuel q = true) :
    OutcomePath .void p [] (fun _ => True) (fun f _ => borrowHolds p f = true) q

theorem borrowHolds_receiver (ok : borrowHolds p f = true) :
    ∃ e layout mode a k z live object, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      p.receiver = some mode ∧ f.store[e.root]? = some (.bytes (some a) k z) ∧ a = e.inst ∧ k = e.key ∧
      f.history.live e.root = some live ∧ live.identity = .incoming e.root ∧
      live.evidence = (entryRoot e layout).evidence ∧ live.fields = some object ∧
      object.declaration = layout.declaration ∧ permitted f.store e.root false = true ∧
      borrowChild p f e = true

theorem borrowHolds_shared_unchanged (ok : borrowHolds p f = true) (shared : p.receiver = some .shared) :
    ∃ e layout live object initial, p.entryRecord = some e ∧ p.integerRecord = some layout ∧
      f.history.live e.root = some live ∧ live.fields = some object ∧
      (entryRoot e layout).fields = some initial ∧ object.cells = initial.cells
```

The first says every path of a checked borrowed provider, from a premised entry
state, ends in a normal return whose actual state satisfies the exit invariant.
The other two unfold what that gives the caller. As for consumed providers,
the invocation is checked from every state of `entryStarts` (live child and,
when nullable, null child).

## 5. Native implementation

The native verification does not use Python or Lean:

- `reader.cpp` parses `aggregate_borrow` and `receiver`;
- `checkInstructionForms` requires the shape and the mode together, and
  enforces the shared and exclusive operation lists (§2);
- at each return, `borrowedReturn` checks §3 against the entry state built by
  `entryState(p)`, then the `CR004` scan runs over every other slot;
- `crust-ir --borrow-exits` prints the state at every reached return in the
  canonical form shared with Lean (`canonical`, as for `compose-exits`).

## 6. Correspondence

Both checkers (`allocator_correspondence.py`, `src/correspondence`) accept
`borrowed_record` on the provider path, with these differences:

- the shape header must be `aggregate_borrow`, and the `receiver` header must
  equal the contract's mode (otherwise refused);
- the receiver formal may be downcast once (as before), or **unnamed**: unused,
  or only discarded by `(void)self`. A discard is no operation;
- for an unnamed receiver, the record layout is still checked against the
  contract's container, and the premised child state (null or live) is chosen
  at entry, as the graph side chooses it, not at a downcast;
- the result record is `borrowed_record` (container, first member, size,
  alignment, nullability, mode).

Lowering admits `(void)receiver` for a borrowed receiver only. The consumed
route's refusal of a discarded receiver is unchanged.

## 7. Qualification

### Graphs: `contracts/borrowed-receivers-graphs` (38 cases, 3 move-guard graphs)

The native kernel and Lean replay agree on every verdict. For the 18 cases
that are not refused, their **return states** are compared through
`borrow-exits`:

- an accepted provider's return states are identical in both engines, and the
  check holds of each;
- a rejected provider's native return states (native stops at its first
  violation) are among Lean's, with the same check result.

| Group | Cases | Result, both engines |
|---|---|---|
| Read-only preservation (`(void)self`, descriptor read, null test, live-only premise) | 5 | accepted |
| Authorized mutation (exclusive integer stores; child released and member nulled under a nullable entry) | 4 | accepted |
| Unauthorized mutation through a shared receiver (store, child release, exclusive loan, descriptor write) | 4 | unsupported |
| Outside an exclusive receiver's authority (receiver released, also on one of two returns; receiver moved; child moved out, and out and back; child released under a live-only entry; descriptor rewritten to other or the same storage; pointer store into the owned member) | 9 | unsupported |
| Missing field initialization (a member the entry does not establish; the extent member as a typed load) | 3 | rejected (`CR008`) |
| Child released without restoration | 1 | `CR007` |
| Invalidated extent relation | 1 | `CR008` |
| Outstanding loans at return (record, child) | 2 | `CR003` |
| Multiple returns where one violates (child released; loan left) | 2 | `CR007`, `CR003` |
| Incorrect receiver identity, instance substitution, foreign descriptor premise, shape and mode mismatches, acquisition, scalar result | 7 | unsupported |

**Representation review: the installed record after a move.** After a
`move`, the native record of the moved allocation keeps its `installed`
relation (it resets only `related`); Lean clears it. Findings:

- **Within the admitted profiles, both engines refuse every graph that
  moves a child:**
  - in the borrowed profile, a move is outside both receivers' authority
    (unsupported);
  - in the local-call (owned-children) profile, the move-guard graphs (the
    `two_children` lifecycle, with the first child moved into the second
    member's slot before `release_first`, with and without nulling the first
    member) are refused by both engines (`CR902` natively, `unsupported` in
    Lean). Their unmodified baseline is accepted by both.
- **No accepted execution depends on it.** Natively, every other use of
  `installed` looks the allocation up by its slot. A moved allocation is either
  absent there, or (moved back) sits in the same member of the same lifetime.
  The one scan over member slots (local-call child selection) is in the
  local-call profile, which admits no move.
- **It cannot be inherited silently.** It is a permanent control: every graph
  case containing a move must be refused, and so must the move-guard graphs.
  A profile expansion admitting a move fails this harness until the difference
  is resolved explicitly.
- Neither engine was changed to normalize it.

Separately, an allocator slot with no established instance is rendered `n`
natively and `-` (unbound) by Lean: the same fact, normalized in the
comparison for allocator slots only.

### Source: `contracts/borrowed-receivers` (21 fixtures, 6 corruptions)

Synthetic fixtures over the D3a `pool` and `arena` interfaces. Every fixture
runs through both routes, which must agree on the status and the refusal; a
verified fixture must also have identical graphs, premises, guarantees and
correspondence records, Lean replay accepted, and pass a native
AddressSanitizer run. That run calls the provider through the base pointer
(child live, and null) and checks what the caller observes: the record and the
child still releasable with their sizes, the descriptor and extent unchanged,
and for a shared receiver every byte unchanged.

| Fixture (mode) | Result |
|---|---|
| `pool_on_complete` (shared, exclusive), `pool_unused`, `pool_peek`, `arena_on_complete` (shared) | verified, both routes; caller observation intact |
| `pool_reset` (`b->len = 0`), `pool_clear_child` (release and null) (exclusive) | verified, both routes; caller observation intact |
| `pool_reset`, `pool_clear_child` (shared) | unsupported: outside a shared receiver's permission |
| `pool_release_record`, `pool_one_return` (the record released on one of two returns) | unsupported: outside an exclusive receiver's authority |
| `pool_clear_child` under a live-only entry | unsupported: outside an exclusive receiver's authority |
| `pool_release_child` (released, member not nulled) | rejected `CR007` |
| `pool_cap_overwritten` | rejected `CR008` |
| `pool_len_read`, `pool_descriptor_swap`, `pool_descriptor_null`, `pool_escape`, `pool_child_escape`, `pool_acquire` | unsupported (scalar condition operands; descriptor member operand; destination place; no acquisition) |
| `pool_reset` with another container in the contract | unsupported |

Corruptions that both engines accept, refused by **both** correspondence
checkers with **identical traces**:

- receiver mode widened to exclusive in the graph;
- the nullable child premise narrowed to live;
- the entry alignment premise strengthened;
- the source's member store dropped from the graph;
- contract **and** graph both claiming a shared receiver, with the store
  dropped (coordinated);
- the stored value changed.

### Production: `platform/production-keel-borrowed` (Keel `e987b54d`)

| Check | Result |
|---|---|
| `buf_on_complete`, `buf_on_error` (shared): Python/Lean | `verified_with_trust`, Lean replay accepted |
| Same: native | `native_verified` |
| Graphs, premises, guarantees, correspondence records | identical between the routes |
| Return states | identical in both engines (2 each: child null, child live); the check holds of each |
| Control: exclusive receiver | verifies, both routes (a control only; not counted as additional production functions) |
| Control: consumed-record contract on the same functions | unsupported, identically (a consumed receiver's discard is not an admitted statement) |
| Control: the same graph read as consuming | unsupported in both engines (a consumed provider that releases nothing is outside the instance profile) |
| Control: `buf_destroy` under a borrowed contract | unsupported by both routes: releasing the lent record is outside an exclusive receiver's authority |
| Receipts | `tests/ownership_adoption/keel/borrowed/*.receipt.json`, reproduced on rerun |

The **shared** contracts are the production evidence: they establish the
stronger restriction on permitted effects.

**Trusted premises** of the two receipts: `kl_malloc` and `kl_free` (the
allocator interface rows), E1 (including the explicit entry alignment premise 8), E2 (receiver identity: that `self` is the base of a live `KlHttpBufReader`, an assumption), E3 loan (shared), E4–E7 as derived from
`buf_destroy`'s frozen entry contract, and *no external interference with
tracked allocations*. No alignment binding: the entry alignment 8 is an entry
premise (E1), not an allocator guarantee.

**What the receipts establish:** that, under those premises, every return of
each function gives the lent record back in its entry lifetime with the entry
invariant re-established, and every cell unchanged. They discharge none of the
19 buffer-reader obligations (the inventory lists these functions as having no
effect). They are not a call sequence, dispatch or lifecycle, and make no
composition claim.

## 8. `buf_on_data` against the new effect

Refused before lowering by both routes, identically:

| Contract form | Refusal |
|---|---|
| Exclusive borrowed receiver, declared void result | `CR851 malformed consumed-record contract on buf_on_data` (the source returns `int` and has three formals) |
| Exclusive borrowed receiver, declared int result | `unsupported borrowed-receiver entry contract` (the form admits one formal and a void result) |

Beyond the contract form, the existing refusals would apply in order, each
outside this increment:

1. `br->max_size`, `br->len`, `br->cap` are not entry cells: typed loads are
   rejected (`CR008`, graph controls above) and scalar conditions over members
   are unsupported (`pool_len_read`). Increment 2.
2. Unchecked `size_t` arithmetic and token comparisons. Increment 2.
3. `kl_realloc` has no instance-bound resize row. Increment 3.
4. The `len ≤ cap` relation across the stores. Increment 4.
5. `memcpy` is not lowered; no borrowed byte-source formal. Increment 5.

## 9. Not established

- That any caller establishes the entry premises, or that Keel's dispatch
  passes the factory's result as `self` (receiver identity is E2, premised).
- Anything about `buf_on_data`, or about call order (C1–C3).
- Allocator compliance: the allocator rows are trusted behavioural premises.
