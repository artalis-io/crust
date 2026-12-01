# Primary Keel benchmark

An independent selector sealed 100 definitions before consulting this candidate's verdicts. The [manifest](manifest.json) has SHA-256 `c81ba61ee860e9bb6d0b3aacc8d11133016afde084d953ab733a53d1eda7c46a`. All 46 source files containing the 100 definitions match the census and Git object bytes at the recorded Keel revision. Membership excludes previous designated functions and the entire independent five-project sample. Exclusion by function name can remove more than one internal definition.

The frame contains 1,504 first-party .c definitions observed in successful primary host survey TUs. Ten meet the constructor/transfer signal after exclusions. All ten enter the sample. Five further groups of 18 use conditional cleanup, borrowing, allocation, destruction and field access signals. Each group uses a fixed hash ordering after excluding already assigned members. The [shared selector methodology](../cohort100/selection.md) gives limitations. In particular, lexical names and body features describe strata, not resource contracts. The frame excludes code inactive on this host. The 100 cases give neither prevalence nor an estimate for all Keel functions.

The [source-obligation review](obligations.json) identifies a concrete requirement for each selected body. Review against the existing standalone contract route found **0/100** whole effects represented by direct shared identity or unconditional default-family base consumption. For example, kl_http_router_free retains the router and releases three nullable child tables, kl_dgram_close_hold increments a hold when present, and kl_http_server_event_ctx projects an embedded member. Even the single scalar field in kl_http_client_pool_idle_count needs an inspect/read permission with a scalar result. No overlay is supplied merely to pass a weaker judgment. A function's row can have further obligations beyond the one recorded. Admission and eligibility for individual package/block engines are separate questions. The benchmark cannot measure ownership rejection or Lean rejection where the corresponding judgments were never attempted.

Reproduce the selection with the pinned local checkouts:

~~~sh
python3 tests/ownership_adoption/scoped/keel100/select_keel.py --output /tmp/crust-keel100.json
shasum -a 256 /tmp/crust-keel100.json
~~~
