# Contract closure (L1): the buffered reader's providers composed by contract

Status: **implemented and qualified locally (for review; uncommitted).** Keel
`ee63966`. The proposal is
[production/lifecycle-assessment.md](production/lifecycle-assessment.md) §3 (L1).

**The result.** For every return a producer can actually reach, the return
state is checked against a consumer's entry premises, member by member,
through the configured layouts. The producer is a factory or a borrowed
provider. The consumer is another provider, or the producer itself. For the
append provider `buf_on_data`, a Lean theorem lifts the per-return check to
arbitrary finite sequences of invocations.

**What is not added.** No resource transition, effect, operation, axiom or
simulation theory. The consumer is not re-run from a transported state, unlike
[composition.md](composition.md). Every check reads only the producer's own
return state and path facts.

**What it is.** Abstract contract composition. It does not establish:

- that Keel makes these calls, with the factory's record as the receiver and
  nothing intervening;
- dispatch through the vtable;
- any ordering, or a lifecycle;
- any external premise about an actual caller, such as the byte-source
  premises at the callback sites.

## 1. The check

`closureAt p c f` (Lean, `section ContractClosure`; native `crust-ir --closure`)
checks, at the producer `p`'s return state `f` and over `p`'s own path facts
there (`pathContext`), the values premises of the consumer `c`. Each consumer
member is read at the producer member with the same offset and kind
(`layoutMember`). The source binding (§4) pins every such member to its
declaration.

| Premise | Check at the return |
|---|---|
| E8 scalars | Each scalar the consumer premises has a value: a symbol or integer cell. `0 ≤ v ≤ SIZE_MAX` is entailed. |
| E9 relations | `a ≤ b` is entailed. `x > 0 ⇒ a ≤ b` holds when `x ≤ 0` is entailed, or when `a ≤ b` is entailed with `x ≥ 1` added. |
| E10 initialized prefix | The initialized member's value is entailed `≤ 0`, so no byte is claimed. Otherwise it is entailed at most every M4 prefix bound of the producer's current child. |
| E5 child | A null child only where the consumer admits one (`nullable`). A live child's captured extent must be positive, in one of three ways: (1) a factory's or a replacement's captured symbol, positive by its range or entailed `≥ 1`; (2) the producer's **own entry child in its entry lifetime**, whose `K > 0` is that entry's premise, carried along and **not** re-established; (3) nothing else. |

The structural premises E1–E7 are the producer's own exit check: `checkExport`
for a factory, `borrowedExit` for a borrowed provider. That check covers the
record in its lifetime, its evidence, the descriptor designating the instance,
the child installed and related, nothing else live, and no loans. The consumer's
declarations must sit at the same offsets. For a factory that is the existing
`exitMatchesEntry`. For a borrowed producer it is `entryMatchesEntry`, which
requires:

- the same record size and alignment;
- a premised alignment that is a multiple of the consumer's;
- every consumer-modelled member present, with the same kind;
- the descriptor, owned and extent members at the same offsets.

**Verdicts.**

- `borrowedClosureVerdict p c`: `borrowedExit p f && closureAt p c f` at every
  return, from every premised entry state, with the declarations matching.
- `factoryClosureVerdict p c`: at every return, either NULL with nothing live,
  or an export that passes `checkExport p f r && closureAt p c f`.

Neither engine re-runs the consumer.

## 2. Formal results (Lean, `formal/lean/ResourceCFG.lean`)

All 16 new theorems depend on `[propext, Quot.sound]` only. No historical
theorem's statement or axiom set changed. The statement audit against M5
reports 428 → 444 theorems: 0 changed, 0 removed, 16 added.

| Theorem | Statement |
|---|---|
| `closureAt_meets` | If `closureAt p c f` holds, then under every valuation satisfying `p`'s path premises at `f` (`ExitPremises`), the return's member values (`viewAt`) meet `c`'s E8–E10 (`ViewMeets`). |
| `closureAt_child` | E5 at the return, case by case (null and admitted; positive captured symbol; or the producer's own entry child in its entry lifetime). |
| `closureScalar_sound`, `closureRelation_sound`, `closurePrefix_sound`, `childPositive_sound` | The individual parts. |
| `OutcomePath.returns`, `FactoryPath.returns` | A checked path's guarantee holds at every one of its modelled returns (`Returns`, `FactoryReturns`). |
| `borrowedClosureVerdict_returns`, `factoryClosureVerdict_returns` | An accepted verdict gives, at every modelled return: the declarations matching, the producer's own exit check, and the closure. For a factory export it also gives `MeetsEntry`, which is E1–E7 in the export's own state. |
| `Chain.steps`, `ProviderStep.closes` | Every invocation of a chain is one modelled invocation from the view before it, and its return closes for each accepted consumer. |
| **`append_closure`** | **Inductive append closure** (§3). |

## 3. Inductive append closure

`append_closure`:

- **Hypotheses.**
  - The factory's closure into the append provider `a` is accepted.
  - The append provider's closure into itself is accepted.
  - The closure into each consumer listed in `next` (completion, error,
    destruction) is accepted.
- **Conclusion.** Take any finite chain of modelled invocations of `a` that
  starts from a factory export (`FactoryView`), with each invocation from the
  previous one's view (`Chain`):
  - the view before **every** invocation meets `a`'s entry values premises, so
    every invocation is inside `a`'s verified contract;
  - at **every** return in the chain, `a`'s exit check holds, each listed
    consumer's declarations match, and its values premises are met.
- **What a step is.** `ProviderStep` is one premised entry state, one modelled
  return with its return evidence, and a valuation satisfying the path premises
  there whose entry symbols are the previous view's values. For an `int`
  result the return evidence is the returned value, so `0` and `-1` are
  distinct steps.
- **Proof.** By induction on the chain. The factory's export meets the
  premises by its closure. Each return meets them by the self-closure, which
  holds at every return of `a`.
- **Length.** The result covers chains of every finite length. It is not tied
  to a fixed number of calls.

**Successful and failed appends.** The closure holds at all 52 return states
of `buf_on_data`: 26 return `0` and 26 return `-1`. Both outcomes preserve the
resource contract. This is resource-contract closure, not protocol validity.

- A failed append preserving the invariant **does not** mean Keel calls
  `on_data` again after a `-1`.
- At `ee63966`, a `-1` from `on_data` makes llhttp abort the parse
  (`http1_parser_llhttp.c:163`) or puts the chunked decoder in its error
  state (`http1_chunked.c:138`). Which callback follows is Keel's lifecycle
  protocol: §7 and [production/lifecycle-ordering-assessment.md](production/lifecycle-ordering-assessment.md).

**The modelling boundary.**

- **Each call as a modelled invocation.** The chain treats each call as a
  modelled invocation from the caller's view. This is the same symbolic-model
  adequacy every provider result rests on.
- **The link between consecutive calls.** The record's values at the next call
  are the previous return's, so nothing writes the record, its child or the
  descriptor storage in between. That is an assumption of abstract
  composition.
- **No synthetic driver.** None was built: the inductive theorem covers every
  finite sequence, which a fixed driver would not.

## 4. Source binding

Each edge is source-bound by `closure_correspondence.check` (Python) and the
native `closureBinding` (`correspondence.cpp`). The native binding is the
composition binding run in closure mode; without that mode it is unchanged.
The binding requires:

- a factory or borrowed-record producer, and a borrowed-record or
  consumed-record consumer;
- one configured translation unit;
- the same container declaration;
- the producer's result or receiver, and the consumer's receiver (each by its
  declared formal), being pointers to the container's first member;
- the descriptor, owned and extent members being the same named members, with
  each graph's ordinal designating that declaration;
- **each scalar the consumer premises bound to its declaration**: the
  consumer's `entry_scalar` ordinals in contract order, each modelled in the
  producer's layout;
- every relation and initialized member is a premised scalar;
- a producer alignment that is a multiple of the consumer's.

Equal offsets or spellings alone are never accepted.

**No identity is manufactured.**

- **Receivers.** Equal only by the abstract chain: each call passes the
  previous return's record, which the binding only types.
- **Allocator instances.** The premised instance, carried by each exit check;
  no equality is formed between distinct premised instances.
- **Member symbols.** A consumer's entry symbol is never equated with a
  producer symbol. Values are compared under a valuation (`EntryAgrees`).
- **Resource lifetimes.** A replaced child is a new lifetime. The consumer's
  E5 premises a child, not the same one.

## 5. Production: Keel `ee63966` (`tests/ownership_adoption/keel_closure.py`)

Each provider is verified by the reference route under its published contract
(`verified_with_trust`, Lean replay accepted). For each edge:

- `crust closure` is `native_verified`, kind "source-bound abstract contract
  closure";
- the native route's graphs are the reference route's;
- the native binding equals the reference binding;
- Lean `closure-exits` on the reference graphs is accepted, and identical to
  the native report at every return.

| Edge | Returns checked | Verdict |
|---|---|---|
| factory → `buf_on_data` | 3 distinct exports (5 NULL exits) | accepted |
| `buf_on_data` → `buf_on_data` (append closure) | 52 (26 × `0`, 26 × `-1`) | accepted |
| `buf_on_data` → `buf_on_complete`, `buf_on_error`, `buf_destroy` | 52 each | accepted |
| factory → `buf_on_complete`, `buf_on_error` | 3 exports each | accepted |
| `buf_on_complete`, `buf_on_error` → `buf_destroy` | 2 each (null and live child) | accepted |

Factory → `buf_destroy` is the existing source-bound composition
(`keel_alignment.py`). That edge is not repeated here.

**Production controls, both engines identical:**

- **`buf_on_complete` → `buf_on_data`: rejected.** A shared provider's return
  establishes no scalar value: E8, E9 and E10 fail, and E5 fails at the null
  child.
- **A consumer premising an unconditional `len ≤ max_size`: rejected (E9).**
  `max_size = 0` means unlimited.
- **A consumer premising the first `cap` bytes initialized: rejected (E10).**
- **A consumer naming another extent member: unsupported.** The binding
  refuses it.
- **A consumer premising a stronger alignment: unsupported.** The binding
  refuses it.

**Graph qualification** (`tests/contracts/contract_closure/graphs.py`, 20 cases)
covers:

- the nine edges;
- the controls above at graph level;
- a producer accepted on its own (limit test and clamp removed, limit exit
  relation undeclared), whose returns do not close (E9);
- a producer rejected on its own;
- declaration mismatches (alignment, extent offset, a factory consumer
  premising another extent member, a consumer without an entry record).

When the producer is rejected, the native exploration stops at its first
violation, so only the producer and closure verdicts are compared.

## 6. Premise-by-premise discharge (the reader's own sequence)

"Discharged" means mechanically, at every return of the producer that the
edge composes, within abstract composition. "External" means not established
here.

| Premise | factory → `on_data` | `on_data` → `on_data` | → `on_complete` / `on_error` | → `buf_destroy` | Remains |
|---|---|---|---|---|---|
| E1 record (live, whole, 72 bytes, alignment ≥ 8) | Discharged: `MeetsEntry` (alignment from the published allocator guarantee) | Discharged: entry lifetime and evidence carried (`borrowedExit`) | Discharged | Discharged | The allocator alignment contract (trusted, published) |
| E2 receiver = `&R->base` | Typed by the binding (first member, offset 0) | As left | As left | As left | **External: the actual call passes that pointer** (L3 dispatch) |
| E3 loan / transfer | The factory exports ownership to its caller | Each borrowed return gives R back | As left | The caller transfers R | **External: that Keel's caller holds and lends R** (lifecycle) |
| E4 descriptor designates the instance | Discharged (`checkExport`) | Discharged (`borrowHolds`) | Discharged | Discharged | **External: descriptor storage unmodified by other agents between and during calls** |
| E5 child live, installed, unlent, K > 0 | Discharged (`positiveKey`) | Discharged: a replacement's `new_cap ≥ 1` is entailed; the unchanged entry child's K > 0 is **carried** from its own entry premise | Discharged (nullable) | Discharged (nullable) | None within the chain |
| E6 extent member holds K | Discharged (related, cell holds the captured symbol) | Discharged (re-related after a resize) | Discharged | Discharged | None within the chain |
| E7 no outstanding loan | Discharged (`exportRest`) | Discharged (vacant at return) | Discharged | Discharged | None within the chain |
| E8 `len`, `cap`, `max_size` in size_t | Discharged (`len = 0`; `init_cap` and `max_size` ranged) | Discharged | n/a | n/a | None |
| E9 `len ≤ cap`; `max_size > 0 ⇒ len ≤ max_size` | Discharged | Discharged | n/a | n/a | None |
| E10 first `len` bytes initialized | Discharged (`len = 0`) | Discharged (M4 bounds; R5 across a resize) | n/a | n/a | R5 is a published allocator premise |
| Byte source: region, initialization, lifetime, non-overlap, non-interference | — | **Not discharged** | — | — | **External at each `on_data` call site** (§7) |
| `kl_realloc` R1–R5 | — | Trusted, published | — | — | Allocator compliance (F1) |

**No premise of the five providers' entry contracts that lies inside the
abstract sequence is left undischarged.** What remains is external: call-site
identity, between-call non-interference, the byte-source premises, the
allocator contracts, and the protocol order.

## 7. External source premises (L2 assessment; nothing implemented)

The premises `buf_on_data` declares for `(data, len)` hold at its two actual
call sites as follows.

| Premise | `http1_parser_llhttp.c:163` (`on_body`) | `http1_chunked.c:138` (chunked decoder) | Provenance and scope |
|---|---|---|---|
| Region: readable for `len` bytes | llhttp's `on_body` callback contract: `[at, at + len)` lies inside the buffer passed to `llhttp_execute` | `data + i`, `forward ≤ len − i`: inside the caller's `(data, len)` by the decoder's own arithmetic | llhttp is an external C library, not verified. The decoder's arithmetic is Keel C, not verified here, though mechanically checkable later. |
| Initialization | Bytes Keel received into its read buffer | Same buffer | Keel's read path writes only received bytes before parsing. A Keel review claim, not verified. |
| Lifetime throughout the call, across the destination's reallocation | The bytes lie in the slot's read buffer, acquired once per connection slot when the pool is created (`http_connection.c:86`) and freed only at pool teardown | Same | `buf_on_data` reallocates its **own** child, never the source. That the read buffer outlives every reader callback is a Keel ownership fact (review), not verified. |
| Non-overlap with the reader's record and child | Separate acquisitions: the read buffer at pool creation (`kl_malloc(alloc, KL_HTTP_CONN_READ_BUF_SIZE)`); the record and child later, by the factory through `c->stream.alloc` (`http_connection.c:1079`). Disjoint if the allocator never hands out overlapping live blocks (its acquire contract) and no reader is created over the read buffer | Same | **Not established.** It would need allocation provenance across `http_connection.c`, or a published Keel ownership contract. Whole-connection tracking is out of scope. |
| No interfering writer during the call | Single-threaded event dispatch per connection | Same | **Single-threaded dispatch does not establish non-overlap, and does not exclude reentrant interference.** A reentrant path from inside `on_data` that writes the read buffer (none exists in `buf_on_data`, which calls only `kl_realloc` and `memcpy`) would need its own exclusion: the allocator's `realloc` must not touch the connection buffer. That is part of R1–R4 for this instance. |

These remain **external contracts**, stated as premise rows with provenance.
None is claimed of Keel's actual call sites.

## 8. Evidence classification

| Kind | Before L1 | After L1 |
|---|---|---|
| Individually verified production providers | 5 | 5 (unchanged) |
| Source-bound abstract compositions (transport and consumer re-run) | 1 (factory → `buf_destroy`) | 1 (unchanged) |
| **Source-bound abstract contract closures** | 0 | **9 edges** (§5) |
| **Inductive contract closure** | 0 | **1** (`append_closure`, instantiated by the accepted factory → `buf_on_data` and `buf_on_data` → `buf_on_data` closures, with `next` = `buf_on_complete`, `buf_on_error`, `buf_destroy`) |
| Verified synthetic drivers | 0 | 0 |
| Actual production call sequences | 0 | 0 |
| Actual indirect dispatch | 0 | 0 |
| Complete production lifecycle verification | 0 | 0 |

**Obligation inventory (19), after L1:**

- **Discharged: 14,** unchanged. These are X1–X3, F2–F6 and D1–D6, with D5
  under explicit trusted caller premises.
- **Partial: F1, F7.**
- **Open: C1–C3.**

L1 discharges inter-provider **entry premises** for the reader's own abstract
sequence, not any of the 19 obligations. Those concern allocator compliance
(F1), dispatch (F7) and the connection's lifecycle (C1–C3), which L1 does not
reach.
