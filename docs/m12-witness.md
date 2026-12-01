# Multipart credit and lifetime witness

The independent checker reads two files. The IR supplies the entry, retirement exit and every directed edge, including back edges. The witness supplies an invariant schema and parser owner for each program point, plus the guard and primitive contract selected at each edge. The checker verifies a single entry from the zero-initialized state, complete edge coverage, identical source/destination owners, legal transfer, agreement with every successor invariant, and the consumed exit. The current schema supports one parser and one backing generation per execution. Effects on independently owned metadata fields have a separate source judgment.

The five nodes distinguish a loop head with applied consumption, a published shared prefix, an ended prefix awaiting consumption, a logically cancelled reader, and a destroyed reader. Both publication sites appear in the graph. The 22 edges admit repeated append, replacement, frame-preserving operations, both forms of consumption, new-part reset, and both forms of termination. Publication produces a ticket identified by the parser, allocation generation, epoch and count. End and cancellation advance the epoch. Successful replacement advances the allocation generation even when a numerical address is reused.

Let P denote the current part’s published byte count, L the initialized live length, D the deferred prefix and T total accepted input. Every node carries P + (L - D) ≤ T, D ≤ L, L ≤ T and T ≤ SIZE_MAX. The subtraction is natural-number subtraction under its established bound. Append needs T + n ≤ SIZE_MAX on its admitted success edge. Publication at D = 0 needs 0 < n ≤ L. Its part increment is representable even when the configured part limit is zero. After publishing, D = n accounts for the bytes credited to P while those bytes remain in L. End, append with pending consumption, and the consume back edge preserve the relation. The proof is quantified over every natural maximum and run length.

Lean checks nine theorems covering operation preservation, edge safety, reachability, safety at every reachable application, the retired exit, monotone epochs, invalidity of old tickets, generation changes and the outstanding-capability guard. Logical cancellation retains the live owner and invalidates tickets. Destruction requires zero external capabilities. A caller must establish that count before applying this contract. The witness checker does not infer a scheduler's outstanding-capability count from a cancellation event.

The source driver projects its checked effects into the conservative graph. Each untrusted witness boundary is checked against the independently supplied graph and Lean semantics. The scope of the judgment is preservation over that projection. The effect extraction, its connection to each source cut, native arithmetic semantics, storage range derivations and the initial factory binding remain separate correspondence obligations. The checker cannot detect an omitted source effect when the compiler that supplies its IR omits the corresponding edge. The receipt binds the source judgment, model, IR and witness with SHA-256 digests.

The regression command accepted the 5-block graph and rejected 20 corrupted witnesses or graphs, including a forgotten deferred count, a wrong owner, a changed join, a missing edge application, an unchecked append, an invalidated live view, and cancellation followed by unguarded destruction.

```sh
python3 tests/differential/parser_cfg_witness.py /tmp/crust-lean-419/bin/lean
```

# Production Lua copy boundary

The checker compares the bound and typed expanded operations of six actual Lua definitions to a reviewed copy rule. On a nonempty string, lua_pushlstring passes the original pointer and length to luaS_newlstr. On the short path luaS_hash reads descending valid indices until the remaining length is zero. A table hit returns a Lua-owned string after comparing the length and bytes. A miss creates an object, copies exactly the supplied bytes into its tail, links it into the table, and returns it. The long path checks its size guard, allocates a string with the recorded extent, copies the positive-length span, and returns that string. The API stores the returned object and tag in the current stack slot, advances the top, then performs its optional GC step and returns the internal data address.

The fresh object originates in luaC_newobj. Its normal-return contract requires fresh aligned storage of the requested size in the independent VM heap. The selected primitive is trusted along with collector behavior, string-table validity, stack capacity, bounded memcpy and memcmp, the oversized-allocation nonlocal exit, and absence of mutation or reclamation of the parser backing before the last byte read. Hashing and all return paths are checked in source. The root and copy conclusions require a valid Lua VM with a consistent layout and object tagging scheme. An error that exits nonlocally supplies no successful copied result.

The pinned source declares TString.contents as a trailing char[1]. The checker requires this exact last field and independently reads the record and field IDs and byte layout at the Clang OffsetOfExpr used to size the allocation. Here the offset is 24 bytes and sizeof(TString) is 32. The source stores a trailing zero at contents[len]. Access throughout this allocated tail requires the implementation's trailing-array convention. A claim of general strict ISO C11 spatial validity for this operation remains unsupported.

Ten mutations of private copies of the actual C sources rejected, including a retained parser pointer, a returned source pointer, incomplete copy, short allocation, wrong string-table comparator, missing GC root and the wrong member in offsetof. The Lua and Hull checkouts were read-only throughout.

```sh
python3 src/production/lua_copy12.py --hull ../hull --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m12/src/production/libcrust-production-audit.so \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```
