# M10 baseline and deferred multipart consumption

CRust HEAD was `8a37680` with four unsigned local commits after `origin/main` at `a32f27b`. In chronological order they cover model discharge and budget proofs, native release operand validation, nullable multi-field destruction, and streaming qualification. Keel was clean at `290950755af94e1b242147fcb42ac2c5d08716fe`. At inspection GitHub listed one queued run on the published baseline. The local tree has no hosted result.

The M9 certificates cover the public streaming qualification client and the multipart destructor from an assumed valid package. The M9 mutation model distinguishes allocation generations. A multipart slice additionally denotes a particular byte range in a logical input window. Compaction can overwrite those bytes while the backing allocation remains live at the same address. The public header describes a lifetime until the next call. Any admission rule must also account for intervening data delivery, compaction, resize and destruction.

## A production helper

`kl_http_multipart_next` invokes `mp_apply_consume` to apply deferred consumption. The new AST checker verifies the actual helper for zero, partial and complete consumption. It assumes a live exclusive parent, no outstanding view, a valid cursor and a bounded input window with deferred count at most its live length. It proves that the helper clears the pending count, preserves capacity and storage identity, leaves the cursor consistent with the offset, and preserves the exact remaining nonempty suffix. It checks offset additions, subtraction and pointer advancement against the bounded native extent. The caller's duty to end a previously returned loan and establish the entry predicate is still open. No judgment for the full parser or network caller follows from the helper.

The role overlay binds declarations and fields. The verifier evaluates admitted statements over separate path states, and uses M9's affine arithmetic engine for branch feasibility and proof. Its arithmetic and the JSON interpretation share implementation with the existing production frontend. Six wrong-field, wrong-offset and incorrect-consumption source mutations exercise its postconditions.

The Lean model in `formal/lean/View.lean` separates reader identity, backing generation and loan epoch. One active prefix loan excludes mutation. Five theorems cover prefix validity, mutation exclusion, expiration on reborrow, bounded suffix advancement and generation retirement on replacement. Epochs are mathematical, with no runtime ABI effect. This model currently represents one outstanding loan and omits the C event discriminator and output parameters. Connecting concrete Keel call sites to the model remains open.

## Reproduce

Use the same pinned Clang, sanitizer flags and Keel checkout as M9. In a build called `build-m10`, run the production helper check on the qualified Darwin profile:

```sh
python3 -B src/production/window.py \
  --source ../keel/src/protocols/http/http_body_reader_multipart.c \
  --overlay src/production/keel-window.json \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m10/src/production/libcrust-production-audit.so \
  -I ../keel/include -I ../keel/src --headers ../keel/src \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

The clean baseline passed 34 CTest groups. Lean rechecked the five M9-era modules; the old differential suites agreed on 86 sequential fixtures, 120 construction path outcomes, 66,430 public client traces, 512 private witnesses and 7,486 mutation traces. The source smoke campaign completed 128 mutations. The SDK-header ASan/UBSan IR fuzzer completed 5,000 iterations. TLC exhausted the eight-state good retirement model and produced the expected violations in the broken and reachability configurations. See [the independent review](m10-review.md).

With the new helper and review regressions, the full local suite passed 35/35. The final stricter dead-code syntax check was also exercised by rerunning the entire helper regression group.
