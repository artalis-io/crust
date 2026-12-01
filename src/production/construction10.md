# Establishing the multipart destructor predicate

The checked unit is a straight-line constructor suffix with local branches, starting at the final span-length guard in the unmodified factory. The certificate includes its expansion byte offset. The interpreter identifies the fresh root by its allocation initializer and validates the immediately preceding range guard. On the rejected-length and allocation-failure branches no allocation is live. On success it follows the root binding through the zero-fill, allocator store, callback stores, writes to the fixed byte array, bounded copy, optional scalar-only configuration assignment and first-member return. The same translation supplies the destructor and field-clearing helper; their empty-slot release witness consumes precisely the parent.

The parser prefix remains an open predecessor. Its header lookup must establish a live source span, its search helpers must return pointers in the correct array, pointer differences must be representable in ptrdiff_t, and its loops must justify each read and computed length. Prior guards and helper calls have no verdict from this suffix. Entry requires a valid nonreentrant allocator, no undisclosed construction obligations, a readable independent boundary span and a valid options object if present. Success enters parser code with five empty owner slots. Functional delimiter semantics and later transitions that populate those slots are separate obligations.

On the pinned Darwin ABI, zero-filled object pointer fields denote null. This appears as an explicit machine-readable assumption; C11 alone does not establish it. The typed callback stores overwrite the initially zeroed callback representations before publication. The proof checks the target destructor declaration identity; judgments about other callback bodies require separate checks. Checked-copy intrinsic operands are decoded including the actual object-size expression. This interpreter and the destructor checker share Clang's AST and type information.

Run `construction10.py` with the arguments below, adjusting local paths.

```sh
python3 -B src/production/construction10.py \
  --source ../keel/src/protocols/http/http_body_reader_multipart.c \
  --inventory src/production/multipart.json --roles src/production/construction10.json \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m10/src/production/libcrust-production-audit.so \
  -I ../keel/src -I ../keel/include --headers ../keel/src \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```
