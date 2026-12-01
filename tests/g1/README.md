# G1 qualification fixtures

`json-c-0.18/arraylist.c` and `arraylist.h` are complete upstream files. The designated definition is `array_list_new2`. `client.c` is a separate translation unit written for the qualification. There are zero annotations or edits in upstream C. The overlay supplies local symbol bindings and effect declarations. [Source provenance and license](json-c-0.18/PROVENANCE.md)

The constructor tests require a null-or-valid closed result. A successful construction has a fresh parent allocation, a separate unique child allocation large enough for the recorded pointer count, zero live elements and the supplied callback stored in the recorded field. The failure paths must retain neither allocation. A request for zero child bytes may return null or an independently releasable zero-sized allocation. Access to an element requires its own nonzero extent and initialization proof.

The client requests and conditionally consumes one package. Its destructor is a trusted external summary here. An implementation satisfying that summary must release the correct child and parent exactly once through the same family. The empty-list precondition gives it no live elements to visit. A destructor for a nonempty list would additionally need initialized live element slots, a valid element callback, its discharge/retention effects and loop preservation. The test client performs no insertions or reads. The behavior of that destructor, allocator internals and element processing remain external to a successful factory/client verdict.

The metamorphic suite exercises alpha-renaming, alternative initialization order, helper extraction and inlining, a second guarded return, redundant parentheses or equivalent null tests, a scalar temporary, and an alternative allocation implementation behind the same header and client. Negative trials include missing failure cleanup, double destruction, wrong family, child/parent substitution, lost child ownership, short allocations, mismatched capacity, incompatible public ABI, declaration-side effects and attempts to bypass verification by adding a trusted factory postcondition. The harness independently syntax-checks each generated C program before asking CRust for a verdict. A malformed source cannot count as a rejected ownership mutation.

Use the same native LP64 compilation profile for reproduction. The script reports exit status through its own exit code and emits per-case JSON records. Use `--case NAME` to isolate a verdict, or `--syntax-only` to test the mutation generator and source provenance alone.

```sh
python3 -B tests/g1/qualification.py \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --kernel build-g1-core/src/kernel/crust-ir \
  --audit build-g1-core/src/admission/libcrust-admission-audit.so \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

Source digests identify the unmodified upstream sample. No verdict is obtained from a digest match. Valid transformed sources have different digests and must independently pass the same contract checker.
