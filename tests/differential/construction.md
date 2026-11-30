# Allocator and field differential check

From the repository root run `python3 tests/differential/construction.py lean build/src/kernel/crust-ir` with Lean 4.19.0 and a current kernel binary.

The generator runs forty small programs for two immutable allocator parameters. It enumerates all four choices of parent and child allocator, including a shared allocator. Each program has three feasible paths: parent allocation fails, child allocation fails, or both succeed. A Python interpreter represents each successful allocation with a fresh object address and retains its allocator in a heap. A Lean adapter executes the project’s Construction.install, Construction.shallow and Construction.deep on the corresponding successful allocations, checks the destruction order, and checks discharge of the local allocations at return. The third comparison executes the actual C++ verifier on a serialized CFG with nullable allocation edges and the field’s parent loan.

The tested mutations omit cleanup on the second allocation failure, substitute the wrong allocator on either release, omit installation, choose shallow release, omit final cleanup or attempt a repeated coupled release. On the local sanitizer build all 120 concrete and Lean path results agreed. All 40 C++ decisions matched the conjunction of the corresponding path results, including four accepted baselines.

The adapter supplies allocation outcomes, object identities and normal-return checks because Construction.lean specifies single-object operations. The fixture compares modeled effects and CFG decisions. It does not execute the linked C destructor or establish that Clang generated these CFGs. Concurrent mutation, borrowing through a local field loan and arbitrary multi-field records require separate evidence.
