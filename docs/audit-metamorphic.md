# Source transformation experiments

The normal annotated C frontend preserved the ownership judgment through every tested transformation admitted by its published profile. Hull's cancellation check lost its local judgment after changing one automatic variable's name. Keel's multipart loop check lost its conditional judgment after the same class of edit. No types, arithmetic, call targets, aliases or control edges changed in either rename.

The experiments ran against local M12 binaries on native arm64 macOS, Keel `10fad338355998829987d9dd51244799fd4ef087` and Hull `7a2f9e9ab7c2756e3d50443c830ed36aba6d0161`. Every altered TU was a temporary copy. Tests held the corresponding entry contracts, target and compiler fixed. Acceptance in the two consumer profiles has its original scope. The Hull profile returns a local dispatch judgment with physical retirement still open. The Keel profile returns a conditional parser judgment. “Unsupported” in those two rows means the requested certificate could not be issued. See the [experiment](../tests/generality/metamorphic.py).

| Starting example and transformation | Observed judgment | Explanation |
|---|---|---|
| Generic lifecycle, simultaneous rename of record, functions, parameters and owner places | Preserved | The annotations follow the declarations. The three trusted create, inspect and destroy effects remained in every accepted lifecycle result. |
| Generic deep destruction, rename concrete record and its owning field | Preserved | The generic frontend uses the annotated field declaration. |
| Generic lifecycle, reorder independent prototypes | Preserved | All callees remain declared before use. |
| Extract the complete lifecycle into a preceding verified static helper with an integer argument and inline it again | Both passed | Both definitions report the transitive trust inventory in the extracted version. The inlined source is the inverse transformation. |
| Extract destruction into a preceding verified static helper with an owning pointer parameter | Unsupported | The verified helper signature is rejected. The verification profile documents ordinary verified helper composition for plain integer arguments. The trusted external primitive already has the desired destructor effect, but a user-defined verified helper cannot declare it for this definition. |
| Generic lifecycle, replace an early return and trailing fallthrough with an explicit else | Preserved | Both branches discharge exactly one owner. |
| Generic lifecycle, insert an explicit owner temporary and a second move | Preserved | The same resource passes through three tracked places. |
| Replace private provider A with B behind the same external factory symbol, byte-identical public header and client | Both passed | Different private type, destructor, extent, field order, member names and extra scalar initialization. Each provider has its own role overlay. The public contract and three client exit paths agree. Both implementations have the same one-child representation pattern. |
| Hull `mp_fire_park`, parenthesize its guard | Preserved | The expression reader erases parentheses. |
| Hull, rename the saved context `ctx` to `saved_context` | Unsupported | The declaration has a stable resolved identity, but the expression reader emits its source spelling. The driver requires a literal term containing `ctx`. The diagnostic incorrectly suggests a registration-order problem. |
| Hull, swap the two independent initial callback and context reads | Unsupported | Both reads precede any mutation under the same exclusive access premise. The driver requires one exact ordered statement list. |
| Hull, extract the two ordered slot clears into a static helper | Unsupported | The term reader refuses the new callee as an unknown reference. Inlining restores the baseline. |
| Hull, write `fn == NULL` in place of `!fn` | Unsupported | C gives the same null branch for this scalar function pointer. The driver compares syntax for unary negation. |
| Keel `mp_on_complete`, rename local `mr` to `reader` | Unsupported | `Structure.bind` uses the written name to key locals. Comparison with the stored parser IR fails at instruction 161. |
| Keel, initialize a local integer to one and store it into the completion flag | Unsupported | The value and observable store are unchanged. The additional declaration changes the stored structured premise at instruction 162. |
| Keel, reorder two independent static callback definitions in the TU | Preserved | The verifier gathers the named functions in role order. |

Three deliberately nonequivalent controls failed. Generic cleanup omitted on one branch produced an ownership violation with a path. Hull retaining its callback and Keel clearing the completion flag both lost their source judgment. The latter diagnostics established a source-premise mismatch. They supplied no independent proof of the particular violated invariant. No false acceptance appeared among these three controls. Coverage of three controls cannot establish a false-acceptance rate.

The supported generic transformations have stable trust effects. The main expressiveness gap in that profile is verified ownership-bearing helper signatures. The overlay-driven implementation substitution shows some genuine representation independence. The Keel and Hull profile failures show that consumers cannot generally perform ordinary local refactoring while using those drivers. Alpha-normalizing locals removes only the first obstacle. Helper effects need verified summaries. Independent operations need an admission judgment that derives the same postcondition across both orders. [Generic frontend profile](frontend.md) · [Hull term generation](../src/production/terms12.py) · [Hull admission rules](../src/production/retirement12.py) · [Keel source premise](../src/production/loop12.ir)

Single-run wall times in seconds were generic 0.235–0.261, substitute 0.718–0.737, hull 0.545–0.692, keel 0.218–1.496. These 25 observations include baselines and three negative controls. Generic and provider timings include process startup. Consumer timings start after freezing the shared header namespace.

## Reproduction

```sh
python3 -B tests/generality/metamorphic.py \
  --crust build-m12/src/frontend/crust \
  --production build-m12/src/production/crust-production \
  --clang /opt/homebrew/opt/llvm/bin/clang \
  --audit build-m12/src/production/libcrust-production-audit.so \
  --keel ../keel --hull ../hull \
  --system /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/include
```

The script emits one JSON record per case with elapsed wall time and the first diagnostic or established judgment. Its historical expectations allow future acceptance of currently unsupported equivalences while requiring harmful controls to continue to fail.
