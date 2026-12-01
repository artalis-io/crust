# Offline json-c source fixture

The following three files are verbatim from upstream json-c tag `json-c-0.18`, commit `05180c1fa385eb39274cf0a17223da1b82832773`. The two regression drivers use temporary copies for all transformations. The original factory contains no CRust annotations. [Upstream tree](https://github.com/json-c/json-c/tree/05180c1fa385eb39274cf0a17223da1b82832773)

| File | SHA-256 |
|---|---|
| arraylist.c | 71527ce16c73bb8e1e2641ed821126e7635ccf71b616ef7d5806c9d9f8ba0a53 |
| arraylist.h | 87fca0c05be03dd60a9615b0ea5807f8d646cf0081bdd20fecd5c814d3f1cd4e |
| COPYING | 74c1e6ca5eba76b54d0ad00d4815c8315c1b3bc45ff99de61d103dc92486284c |

`config.h` supplies the five build configuration definitions for the tested native LP64 data model and standard C headers. It was generated for the audit. `../client.c` is CRust's separate test client. The compiler, target, include namespace, linked allocator and deallocator contracts also determine the scope of any judgment.

The source hashes establish the identity of the upstream files. Each qualification run must still verify the designated definition. See [upstream licensing terms](COPYING).
