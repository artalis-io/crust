# Independent 100-function selection

Membership was sealed before candidate outcomes were inspected. The selector used the earlier Core C11 census and its versioned production sources. It consumed only membership from earlier experiments to avoid repeat selections. It did not load CRust, parse admission results, time functions or use ease of contracting as an eligibility test. The complete [manifest](manifest.json) has SHA-256 `9bcba280027fb6f557be57ed8d14ee7899b6fdf3fd65d1141bf584e3070dac68`.

| Sampling frame | Primary-TU definitions eligible | Selected |
|---|---:|---:|
| Keel | 1,526 | 20 |
| Hull | 3,981 | 20 |
| bitnet.c | 2,610 | 20 |
| Inkleberry | 459 | 20 |
| OTTO | 4,785 | 20 |
| Total | 13,361 | 100 |

Eligibility requires a first-party production .c file, an observed definition in a successfully compiled primary translation unit in the native survey, agreement between the current file, census digest and pinned Git revision, and exclusion of named prior cases. This deliberately excludes header-only functions, platform configurations absent from the host survey, vendors, and unpinned local edits. Header files included by a selected production TU can still affect its outcome. The admission experiment should record its own compiler flags and dependency digests; the flags in the manifest identify the source census configuration.

Within each project, the selector ranks eligible functions by a fixed SHA-256 key for each stratum. It assigns three transfer, three conditional-cleanup, three borrowing, four allocation, four destruction and three field-access cases in that order. A function selected for a scarce category is unavailable to later categories. Source path, starting line and function name disambiguate internal linkage and duplicate names. Each project contributes equally. The resulting rates describe this stratified cohort; they cannot be extrapolated to all observed production definitions.

Categories use reproducible source signals and may overlap. For example, an identifier containing “release” can concern a software release instead of deallocation, and const input syntax alone cannot establish a loan. The post-selection [source obligation inventory](obligations.json) records a concrete verification requirement for every selected definition. Hull's hl_embed_platform returns a platform string, and lua_crypto_secretbox_open publishes a VM-managed decryption result. Both remain in their original sampling slots. An obligation entry describes work to establish, not a trusted contract or evidence of a violation. Parent-level reporting must distinguish an actual checker refusal from missing full-function contracts and proof stages that were never attempted.

Reproduce selection from the CRust root in the matching five-checkout workspace:

~~~sh
python3 tests/ownership_adoption/scoped/cohort100/select_cohort.py --output /tmp/crust-cohort.json
shasum -a 256 /tmp/crust-cohort.json
~~~
