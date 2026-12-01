# Language inventory

Counts are distinct source sites in error-free native-survey TUs. A repeated header definition is counted once per profile. All five columns use the same observer. **Sites / functions / files**, including global declarations in the site and file counts. Function attribution is unavailable for preprocessing callbacks (shown as a dash). Details include canonical scalar types, conversion pairs and operator spellings. Configuration-specific sites and representative paths are in the [matrix](data/matrix.json).

| Construct | keel | hull | bitnet.c | inkleberry | otto |
|---|---:|---:|---:|---:|---:|
| scalar_decl | 3783 / 956 / 138 | 10753 / 2857 / 287 | 8651 / 1493 / 145 | 1529 / 337 / 50 | 21767 / 3313 / 257 |
| integer_conversion | 5690 / 878 / 89 | 19568 / 2668 / 262 | 5747 / 729 / 125 | 4902 / 385 / 34 | 27538 / 2672 / 233 |
| arithmetic | 1170 / 294 / 63 | 5385 / 1380 / 224 | 6334 / 565 / 132 | 881 / 164 / 34 | 14039 / 1799 / 208 |
| bitwise | 653 / 182 / 46 | 1877 / 515 / 129 | 1104 / 208 / 55 | 177 / 55 / 18 | 991 / 184 / 69 |
| compound_assignment | 227 / 124 / 35 | 610 / 330 / 106 | 819 / 280 / 114 | 107 / 52 / 18 | 2183 / 592 / 129 |
| pointer_decl | 5034 / 1480 / 151 | 13423 / 4184 / 320 | 7668 / 2492 / 144 | 1756 / 429 / 49 | 12246 / 4055 / 261 |
| address_of | 1456 / 519 / 71 | 6870 / 1687 / 237 | 2344 / 492 / 109 | 927 / 208 / 32 | 5502 / 1123 / 189 |
| dereference | 711 / 261 / 71 | 2542 / 925 / 196 | 308 / 132 / 41 | 364 / 117 / 27 | 2758 / 760 / 168 |
| member | 12514 / 1161 / 85 | 22915 / 2538 / 253 | 12107 / 1054 / 131 | 5857 / 346 / 32 | 48380 / 3233 / 218 |
| struct | 114 / 0 / 54 | 292 / 11 / 131 | 96 / 1 / 17 | 51 / 5 / 26 | 226 / 4 / 109 |
| aggregate_field | 86 / 1 / 24 | 129 / 0 / 50 | 22 / 0 / 5 | 69 / 0 / 13 | 87 / 0 / 39 |
| assignment | 4382 / 803 / 86 | 10758 / 2156 / 244 | 4751 / 680 / 133 | 1589 / 261 / 34 | 25591 / 2568 / 223 |
| InitListExpr | 146 / 56 / 32 | 2494 / 658 / 183 | 605 / 245 / 71 | 263 / 105 / 31 | 1138 / 180 / 109 |
| DesignatedInitExpr | 280 / 23 / 19 | 2298 / 409 / 98 | 302 / 35 / 14 | 23 / 2 / 2 | 1620 / 73 / 54 |
| CompoundLiteralExpr | 71 / 9 / 4 | 1097 / 347 / 50 | 81 / 38 / 15 | 61 / 40 / 18 | 250 / 50 / 26 |
| ArraySubscriptExpr | 1109 / 303 / 57 | 5646 / 1301 / 215 | 3415 / 479 / 123 | 943 / 170 / 31 | 14631 / 1686 / 185 |
| pointer_arithmetic | 292 / 134 / 42 | 1181 / 496 / 149 | 1416 / 264 / 106 | 126 / 69 / 25 | 933 / 255 / 88 |
| ConditionalOperator | 537 / 335 / 74 | 2737 / 1275 / 230 | 846 / 365 / 69 | 512 / 154 / 32 | 2197 / 1038 / 191 |
| short_circuit | 2108 / 743 / 92 | 6797 / 2024 / 253 | 3521 / 940 / 73 | 1476 / 255 / 35 | 9828 / 2195 / 219 |
| ForStmt | 325 / 234 / 56 | 1266 / 800 / 189 | 1296 / 414 / 124 | 199 / 109 / 28 | 3375 / 1106 / 173 |
| WhileStmt | 140 / 92 / 41 | 367 / 280 / 120 | 51 / 39 / 25 | 49 / 31 / 14 | 528 / 355 / 114 |
| DoStmt | 24 / 20 / 11 | 304 / 75 / 35 | 210 / 33 / 25 | 209 / 24 / 14 | 576 / 139 / 38 |
| SwitchStmt | 33 / 33 / 20 | 89 / 86 / 52 | 31 / 31 / 18 | 0 / 0 / 0 | 197 / 180 / 83 |
| GotoStmt | 63 / 16 / 13 | 589 / 72 / 34 | 136 / 13 / 8 | 77 / 7 / 6 | 381 / 56 / 31 |
| LabelStmt | 26 / 16 / 13 | 77 / 72 / 34 | 17 / 13 / 8 | 8 / 7 / 6 | 69 / 56 / 31 |
| inc_dec | 614 / 306 / 62 | 2136 / 962 / 205 | 1355 / 432 / 124 | 324 / 144 / 28 | 5830 / 1567 / 189 |
| nested_assignment | 19 / 15 / 9 | 73 / 47 / 21 | 6 / 5 / 2 | 25 / 16 / 10 | 20 / 9 / 7 |
| direct_call | 5007 / 1203 / 91 | 33989 / 3892 / 289 | 13226 / 2436 / 141 | 3133 / 354 / 33 | 26421 / 3449 / 232 |
| indirect_call | 548 / 313 / 51 | 512 / 340 / 83 | 73 / 43 / 13 | 193 / 97 / 17 | 109 / 64 / 33 |
| pointer_cast | 1553 / 605 / 74 | 5982 / 2194 / 247 | 2688 / 487 / 129 | 800 / 201 / 31 | 7803 / 1504 / 195 |
| pointer_integer | 41 / 30 / 8 | 94 / 57 / 30 | 7 / 4 / 4 | 1 / 1 / 1 | 8 / 7 / 7 |
| union | 5 / 1 / 5 | 1 / 0 / 1 | 5 / 3 / 2 | 1 / 0 / 1 | 3 / 0 / 3 |
| union_member | 41 / 25 / 9 | 468 / 141 / 58 | 44 / 15 / 5 | 2 / 2 / 1 | 269 / 116 / 15 |
| variadic | 2 / 1 / 2 | 8 / 8 / 7 | 2 / 2 / 1 | 1 / 1 / 1 | 22 / 20 / 15 |
| builtin | 823 / 262 / 58 | 6178 / 1371 / 223 | 3067 / 443 / 112 | 686 / 135 / 26 | 10244 / 1692 / 207 |
| attribute | 4 / 2 / 4 | 54 / 54 / 22 | 0 / 0 / 0 | 1 / 1 / 1 | 18 / 5 / 6 |
| GCCAsmStmt | 0 / 0 / 0 | 0 / 0 / 0 | 2 / 2 / 2 | 0 / 0 / 0 | 0 / 0 / 0 |
| MSAsmStmt | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| vector_type | 0 / 0 / 0 | 26 / 1 / 1 | 1537 / 96 / 44 | 0 / 0 / 0 | 22 / 2 / 1 |
| AtomicExpr | 17 / 10 / 2 | 141 / 83 / 20 | 13 / 3 / 1 | 135 / 56 / 8 | 21 / 19 / 5 |
| atomic_type | 8 / 0 / 2 | 13 / 0 / 11 | 4 / 0 / 1 | 19 / 0 / 4 | 6 / 0 / 3 |
| thread_local | 0 / 0 / 0 | 7 / 0 / 4 | 1 / 0 / 1 | 2 / 0 / 1 | 15 / 2 / 6 |
| volatile_read | 3 / 3 / 1 | 30 / 17 / 8 | 1 / 1 / 1 | 0 / 0 / 0 | 2 / 2 / 2 |
| volatile_write | 5 / 5 / 2 | 45 / 35 / 18 | 2 / 1 / 1 | 0 / 0 / 0 | 4 / 4 / 2 |
| flexible_array | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 2 / 0 / 2 | 0 / 0 / 0 |
| macro_expansion | 3912 / – / 93 | 23038 / – / 274 | 5399 / – / 130 | 3209 / – / 46 | 17065 / – / 228 |
| other_binary | 3759 / 861 / 87 | 14728 / 2789 / 259 | 4807 / 953 / 137 | 2073 / 300 / 35 | 22070 / 2951 / 231 |

## Interpretation

AST union-member accesses do not reveal the active member or prove type punning. Function-pointer declarations are distinguished in pointer_decl.details. The compiler also classifies ordinary library calls as builtins. The integer_conversion bucket includes integral/float conversion boundaries; exact pairs are in the data. A field declared at file scope ordinarily has no enclosing function. Initializer-list sites and designator sites overlap. Pointer arithmetic includes pointer increments and compound additions; one operation can belong to multiple categories. An inline asm statement in an unavailable target contributes zero to that profile. Zero is not evidence that the whole repository avoids the feature.

The PP manifests list #define, #include, #if, #ifdef, #ifndef, #elif and #pragma line numbers over first-party source, including inactive branches. These are line-oriented directive candidates, unlike native macro expansion records. Macro expansions with identical kind/detail at the same expansion location can coalesce. Counts measure sites, not executed instructions or exact multiplicity in expanded code.

## Configurations

| Project | Profile | Successful / attempted primary TUs |
|---|---|---:|
| keel | mingw-x64 | 1 / 1 |
| keel | native-survey | 96 / 129 |
| hull | HL_ENABLE_WASM | 1 / 1 |
| hull | native-survey | 356 / 359 |
| bitnet.c | BN_FORCE_SCALAR | 1 / 1 |
| bitnet.c | native-survey | 153 / 212 |
| bitnet.c | x86-avx2-darwin | 41 / 41 |
| inkleberry | native-survey | 35 / 35 |
| otto | SG_HAS_THREADS | 22 / 22 |
| otto | mingw-x64 | 2 / 2 |
| otto | native-survey | 236 / 238 |
