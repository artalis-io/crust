# `buf_on_data`: can `len + n` overflow? A read-only assessment

Status: **read-only assessment (2026-12-08), for review. Nothing
implemented; no premise introduced; Keel unmodified.** This replaces the
universal object-size premise proposed in
[buf-on-data-m2-assessment.md](buf-on-data-m2-assessment.md) §3, which is
withdrawn.

Keel `e987b54d`, `src/protocols/http/http_body_reader_buffer.c:8-35`.
Notation:

- `L = br->len`, `C = br->cap`, `X = br->max_size`;
- `n = len`, the formal.

## 1. The expression in question

```c
if (br->max_size > 0 && len > br->max_size - br->len) return -1;   /* line 11 */
if (len > br->cap - br->len) {                                       /* line 14 */
    size_t need = br->len + len;  /* safe: checked above or cap >= len */   /* line 15 */
```

`need = L + n` is unsigned. Its arithmetic does not overflow in the C sense,
but it **wraps** modulo `SIZE_MAX + 1` if `L + n > SIZE_MAX`.

**If `X > 0`:**

- Line 11 rejects `n > X − L`, so on line 15 `n ≤ X − L`, and `L + n ≤ X ≤
  SIZE_MAX`.
- This needs `L ≤ X`, so that `X − L` does not wrap. The function maintains
  it: `new_cap` is clamped to `X` (line 23–24) and `L ≤ C` (below).
- From a factory state (`len = 0`), `L ≤ X` holds by induction over calls.
- No wrap.

**If `X = 0` (configured "unlimited", the documented `NULL` user_data):**

- Line 11 is skipped.
- Line 14 only establishes `n > C − L`.
- **Nothing in the function bounds `L + n`.** The comment's "cap >= len"
  bounds `L` by `C`, not `L + n`.
- Whether a wrap is possible therefore depends entirely on bounds from outside
  the function: how large `C` (and so `L`) and `n` can be.

**Consequence of a wrap, were one possible:**

- `need` would be small, so `new_cap` could be smaller than `L + n`.
- `kl_realloc` would succeed, and `memcpy(br->data + L, data, n)` would write
  past the buffer.
- The guard that would prevent it is an explicit `n > SIZE_MAX − L` check.

## 2. What C11 guarantees, and what it does not

- `SIZE_MAX ≥ 65535` (7.20.3), and `sizeof` yields `size_t` (6.5.3.4).
  **C11 does not require** that every object's size be at most
  `PTRDIFF_MAX`, nor at most `SIZE_MAX − k` for any `k`.
- **Pointer subtraction** between elements of one object is undefined if the
  result is not representable in `ptrdiff_t` (6.5.6p9). This constrains
  programs that subtract such pointers. It does not bound object sizes, and
  `buf_on_data` subtracts no pointers.
- **Unsigned arithmetic** is modular (6.2.5p9): `L + n` is never undefined,
  it wraps.
- **Implementation behaviour, not C11:**
  - Clang and GCC do not support objects larger than `PTRDIFF_MAX` (GCC
    diagnoses such declarations; `-Walloc-size-larger-than` defaults to
    `PTRDIFF_MAX`).
  - Common `malloc` implementations refuse such sizes.

  These are properties of toolchains and C libraries. They are not
  guarantees the C standard gives, nor ones Keel's allocator interface states.

## 3. The configured target

`arm64-apple-darwin25.6.0` (Clang 22.1.8, the qualified configuration):

| Macro | Value |
|---|---|
| `__SIZE_WIDTH__` | 64 |
| `__SIZE_MAX__` | 18446744073709551615 (2^64 − 1) |
| `__PTRDIFF_MAX__` | 9223372036854775807 (2^63 − 1) |

So `SIZE_MAX = 2·PTRDIFF_MAX + 1`. If both `L ≤ PTRDIFF_MAX` and
`n ≤ PTRDIFF_MAX`, then `L + n ≤ SIZE_MAX − 1` and no wrap occurs. This is
the **mathematically sufficient** premise that was proposed and withdrawn. It
is not established by the sources below.

## 4. What the production program and its contracts establish

### Keel's allocator contract (`include/keel/allocator.h`)

- `kl_malloc` / `kl_realloc` return a pointer "aligned to
  `KL_ALLOC_ALIGNMENT`, or NULL on failure". Realloc's `new_size > 0` is a
  precondition. On failure the original allocation is left intact.
- **No maximum allocation size is stated.**
- The interface is bring-your-own (`KlAllocator` vtable). A custom allocator
  is only required to honour this contract.
- **Conclusion:** the documented contract does **not** bound `C`, and hence
  not `L ≤ C`. The default allocator wraps the C library's `realloc`. Its
  practical limits are a platform property, not a Keel contract.

### The incoming byte region and `n`

There are three callers of `on_data` at `e987b54d`.

| Caller | Source of `data`, `n` | Bound on `n` established by the program |
|---|---|---|
| HTTP/1.1, length-delimited body: `on_body` (`src/protocols/http/http1_parser_llhttp.c:157-166`) | llhttp's `at`, `len`: a span of the connection's input | the bytes parsed from one input buffer: at most `KL_HTTP_CONN_READ_BUF_SIZE` = 8192 (`http_conn_internal.h:37`, allocated at `http_connection.c:82`), **if** every parse call is fed from that buffer. The TLS path (`http_connection.c:1375`) was not traced in this assessment. |
| HTTP/1.1, chunked body (`src/protocols/http/http1_chunked.c:124-133`) | `data + i`, `forward = min(len − i, chunk_remaining)` | at most the decoder's input length `len`, a span of the same input |
| HTTP/2 DATA (`src/protocols/http2/http2_server.c:810-844`) | the framing layer's `data`, `len` | at most one DATA frame's payload: the protocol maximum is 2^24 − 1 octets (RFC 9113 §4.2, `SETTINGS_MAX_FRAME_SIZE`). The framing layer's enforcement was **not traced** in this assessment. |

**The `max_body_size` limit does not bound a reader's input.** It is "the
discard-path body limit" (`include/keel/http_server.h:142`). On HTTP/1.1 it
is enforced only when no body reader is present (`http_connection.c:1116-1140`).
On HTTP/2 it is enforced before `on_data` (`http2_server.c:834-840`, written
without overflow: `len > max - stream->body_received`), but only when it is
nonzero.

**The body-reader interface (`include/keel/http_body_reader.h`)** states no
bound on `len`, and nothing about the byte region beyond "Feed body chunk".

### `L` across calls

- `L` grows by `n` on every accepted call (line 33). With `X = 0`, no
  function in the chain caps the total body a reader accumulates: the HTTP/1
  connection limit applies only to the discard path.
- `L` is bounded only by `L ≤ C`, and `C` only by what the allocator returns.

### Summary

| Fact | Established by |
|---|---|
| `L ≤ C` | the function (`len` grows only after a successful growth to at least `need`; it is never otherwise written) |
| `X > 0 ⇒ L ≤ X`, and no wrap when `X > 0` | the function, by induction from the factory's `len = 0` |
| `n ≤ 8192` (HTTP/1.1, plaintext) | the connection read buffer, if every parse is fed from it (not fully traced) |
| `n ≤ 2^24 − 1` (HTTP/2) | the protocol; implementation enforcement not traced |
| `C` (so `L`) small enough that `L + n ≤ SIZE_MAX` when `X = 0` | **nothing in Keel's documented contracts.** In practice, the platform allocator's limits |

## 5. Is `X = 0` an unchecked arithmetic path?

**Yes, in the sense that the function itself does not check it.** With
`X = 0`, the absence of a wrap on line 15 rests on two things outside the
function:

1. a per-call bound on `n` (supplied by the callers above, at least for
   HTTP/1.1 plaintext);
2. a bound on `C` that leaves room for it (supplied by no documented
   contract).

**It is not a confirmed production defect, and should not be classified as
one.**

- Reaching a wrap requires a successful allocation of more than
  `SIZE_MAX − n` bytes, so `C > 2^64 − 2^24`. That is about 18 EB on the
  configured 64-bit target.
- No allocator on the qualified platform returns such a block (the virtual
  address space is far smaller). That is a platform fact, not something
  established here.
- A custom allocator that falsely reports success for such sizes would
  already violate the allocator's evident intent, though not its literal text.
- On a target with a narrow `size_t` (16- or 32-bit), the margin is much
  smaller and the question deserves separate review. Keel's supported
  targets were not assessed.

## 6. What would justify a premise, and which one

| Candidate | Mathematically sufficient | Established today | Assessment |
|---|---|---|---|
| Every object, including the byte source and each allocation, is at most `PTRDIFF_MAX` (the withdrawn proposal) | yes, on this target (`SIZE_MAX = 2·PTRDIFF_MAX + 1`) | no: not C11, not in Keel's contracts | too broad; withdrawn |
| **Allocator contract:** a successful `kl_malloc`/`kl_realloc` returns a block of at most `PTRDIFF_MAX` bytes (or `SIZE_MAX − B`) | yes, with a bound `B` on `n` | no; it would be a new clause in Keel's allocator contract | narrow, and states what every real allocator does. It would be a trusted premise about the allocator, as alignment is now |
| **Caller contract:** each `on_data` call has `n ≤ B` for a documented `B` (8192 on HTTP/1.1; the frame limit on HTTP/2) | only together with a bound on `C` | partly, by construction of the callers, not documented | needed for any bound-based argument; insufficient alone |
| **The function guards the addition itself:** `if (len > SIZE_MAX - br->len) return -1;` before line 15 | yes, unconditionally | n/a (a Keel change) | removes the dependency on both outside bounds at the cost of one comparison |

## 7. Recommendation for review

1. **Do not adopt a universal object-size premise** (withdrawn).
2. **For verification (M2b/M2c),** treat the `X = 0` addition as an explicit
   obligation. CRust should refuse it unless:
   - a premise discharges it: the narrow allocator-size clause plus a
     documented per-call bound, both as explicit, named receipt premises; or
   - the source guards it.

   CRust should not silently assume either.
3. **For Keel, a hardening suggestion, not a defect report:** an explicit
   `len > SIZE_MAX - br->len` check makes the function's safety independent
   of the allocator and the callers. Alternatively, document a maximum
   allocation size in the allocator contract and a per-call bound in the
   body-reader interface.
4. **Before any premise is adopted,** confirm:
   - the HTTP/2 framing layer's DATA-length enforcement;
   - the TLS input path's buffer bound.

   Neither was traced here.

**Not done here:** Keel's other supported targets, the TLS and HTTP/2
framing internals, and any execution. Keel is unmodified, and nothing has been
added to the production overlay.
