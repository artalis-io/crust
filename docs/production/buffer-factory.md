# Production target: Keel buffer-reader factory

Status: **implemented and qualified locally (2026-12-05); not committed.** See
[../exported-records.md](../exported-records.md).

- **Production result:** the unmodified factory is **refused**, `CR008` at line
  67, for lack of an established Keel allocator alignment guarantee.
- **Conditional assessment:** under a labelled hypothetical alignment premise,
  the factory verifies and its exit is compatible with `buf_destroy`'s entry.
  This is not counted.

- Keel is pinned at `10fad338355998829987d9dd51244799fd4ef087` and unmodified.
- Authorized after the corrected `buf_destroy` baseline (`39fb492`, hosted
  run 47488261865).
- Assessment: [buf-reader-next-target.md](buf-reader-next-target.md).

## 1. Source

`src/protocols/http/http_body_reader_buffer.c`, lines 55–82:

```c
KlHttpBodyReader *kl_http_body_reader_buffer(KlAllocator *alloc, const KlHttpRequest *req, void *user_data) {
    if (!kl_allocator_ops_valid(alloc)) return NULL;
    (void)req;
    KlHttpBufReader *br = kl_malloc(alloc, sizeof(KlHttpBufReader));
    if (!br) return NULL;
    size_t max_size = (size_t)user_data;
    size_t init_cap = KL_BUF_READER_INIT_CAP;          /* 1024 */
    if (max_size > 0 && init_cap > max_size)
        init_cap = max_size;
    br->base.on_data = buf_on_data;   br->base.on_complete = buf_on_complete;
    br->base.on_error = buf_on_error; br->base.destroy = buf_destroy;
    br->alloc = alloc;
    br->data = kl_malloc(alloc, init_cap);
    if (!br->data) { kl_free(alloc, br, sizeof(KlHttpBufReader)); return NULL; }
    br->len = 0;  br->cap = init_cap;  br->max_size = max_size;
    return &br->base;
}
```

`kl_allocator_ops_valid` (`src/allocator_validate.h`) is `static inline` and
returns `a && a->malloc && a->realloc && a->free`.

## 2. Entry contract (frozen)

| # | Premise | Status |
|---|---|---|
| FE1 | `alloc` is a descriptor formal of the declared `KlAllocator` interface. It designates one allocator instance *I* and stays valid and unmodified by other agents during the call (the existing D3a descriptor-formal premise). | Trusted, listed |
| FE2 | `req` is any pointer value. It is only discarded by `(void)req`, and no access, validity or ownership is derived from it. | Checked: the discard is its only use |
| FE3 | `user_data` is any pointer value. `(size_t)user_data` is implementation-defined (C11 6.3.2.3p6). On the configured target (Clang, LP64) it yields some 64-bit `size_t` value, and **every** value in `[0, 2^64 − 1]` is treated as possible. No validity, dereference authority, ownership or provenance is derived from it. | Trusted conversion assumption, listed; conservative over all results |
| FE4 | No outstanding loans. The function holds no resource at entry. | Checked: the entry inventory is empty |

There is **no premise on alignment.** See §5.

## 3. Exit contract (frozen)

There are three outcome classes:

- **Rejected input.** `kl_allocator_ops_valid(alloc)` returns 0. Result
  `NULL`; nothing acquired; nothing live.
- **Failed construction.** Two paths:
  - The record acquisition returns null. Result `NULL`; nothing live (F2).
  - The data acquisition returns null. The record is released exactly once
    through the `alloc` formal, with `sizeof(KlHttpBufReader)`. Result `NULL`;
    nothing live (F3).
- **Successful construction.** The result is `&R->base`, where:
  - *R* is a live allocation captured from *I*, of extent exactly
    `sizeof(KlHttpBufReader)` = 72 (E1, without alignment).
  - The result designates the first member of *R*, at offset 0, and carries
    the ownership of *R*. No other owner or loan exists (E2, E3, E7).
  - `R->alloc` references the storage of the `alloc` formal, designating *I*
    (E4, F5).
  - `R->data` is a live child *C* captured from *I*, installed in *R*'s
    lifetime through `data` (E5, F4).
  - *C*'s captured extent *K* is the value acquired: 1024, or `max_size` when
    0 < `max_size` < 1024. So 0 < *K* ≤ 1024 (E5 with K > 0, F4).
  - `R->cap` holds *K*. The relation between that member, this lifetime and
    *C* is established by the store `br->cap = init_cap` (E6, F4).
  - `R->len` = 0, so `len ≤ cap` (F4).
  - `R->max_size` holds the converted `user_data`.
  - The four `base` members hold the designators of `buf_on_data`,
    `buf_on_complete`, `buf_on_error` and `buf_destroy` (F7, partial).

**What is established, and what is not.**

| Item | Meaning | Status |
|---|---|---|
| Factory body verification | Every path is memory- and ownership-safe, and every outcome meets its exit clause | Target |
| Successful-exit invariant | The successful exit satisfies the clauses above | Target |
| Compatibility with `buf_destroy` entry | The successful exit satisfies E2–E7 and E1 except alignment, mapped member by member through layout offsets | Target. Conditional on alignment (§5). |
| Production call sequence | The connection calls the factory, then (possibly `on_data`) then `destroy` | **Not established** (C1, C2, F7, Keel D3/D4/D6) |
| F1 | `kl_allocator_ops_valid` is a pure query whose 0 result leads to `NULL` with nothing acquired | Partial: the branch and its purity. The dispatch precondition of `kl_malloc` stays trusted. |
| F7 | The four addresses stored | Partial: storage of specific addresses only. Later dispatch is not proved. |

## 4. Semantic additions (A–G)

These are bounded and added to both engines. No general arithmetic, no
mutable size relation, no callback invocation, no new profile.

| | Addition | Representation |
|---|---|---|
| E | Converted scalar input | `token T` slot: an immutable value, initially unbound. `value_input V T` binds it once to the full target range `[0, 2^bits − 1]`. A token produced twice on a path is refused. |
| D | Scalar locals and comparisons | A `value V` slot binds a symbol: an extent literal or a token. `value_set V K` assigns. `compare_branch OP A B yes no` compares unsigned target-width operands (a value slot or `#n`). It refines a token's range on each edge and prunes empty edges. Comparing two distinct tokens is unsupported. |
| B | Runtime-sized acquisition | `try_alloc_sized DST A V …` with a value slot. The allocation is keyed by the immutable symbol V denotes when executed, never by V itself. A token's range must lie in `[1, 2^bits − 1]`. |
| C | Relation establishment | `owned_extent CHILD REC MEMBER` declares the extent member of an owned field. `store_value OWNER REC MEMBER V` writes the symbol into that member's cell. If CHILD is installed in this record lifetime and keyed by the same symbol, the existing relation is created. Existing invalidations are unchanged. |
| F | Validity predicate | `query DESC yes no`: a pure query of a descriptor formal, admitted with both edges. No designation, validity or behavioural compliance is derived from it. Purity is checked against the inline definition by correspondence. |
| G | Write-only designator members | Member kind `fn`, flattening a nested struct whose members are all function pointers. `store_function OWNER REC MEMBER ID` writes a designator cell. No load, call, dispatch or retention exists. |
| A | First-member export | A construct-intent typed-record shape. `exit_record`, `exit_descriptor` and `exit_child` headers mirror the consumed-record entry headers. `return_export ROOT` requires exactly one owned, unlent root plus its declared installed children, with every exit premise holding. Projection creates and drops no ownership. |

**Lean.**

- `factory_exit_satisfies_entry` is the compatibility theorem: the successful
  exit satisfies the formal E1–E7 predicate, except alignment, which needs
  allocation evidence.
- `buf_destroy` is verified from canonical entry states. Equating every state
  that satisfies the predicate with a canonical one (fresh identities,
  unaccessed cells) is stated as a remaining gap, not assumed.

## 5. Alignment

- `kl_malloc` declares no alignment guarantee. Without one, typed access to
  `KlHttpBufReader` through it is refused (`CR008`, as since D3a).
- No Keel allocator alignment guarantee is introduced.
- The Keel factory is therefore **not claimed verified**.
  - It is run unconditionally (expected: refused at the first typed store).
  - It is also run conditionally, with an explicitly labeled, unestablished
    hypothetical premise `crust.dependency.keel-allocator-alignment`.
  - Any composition result states that dependency.
- Synthetic interfaces declare their alignment as before.

## 6. Production outcome targeted

- **Under the alignment dependency:** F2–F6 and the compatibility theorem; F1
  and F7 reported separately as partial.
- **Not counted** as a verified production function or as discharged
  obligations until Keel's allocator alignment contract exists and is assessed
  at the pinned revision and configured target.
