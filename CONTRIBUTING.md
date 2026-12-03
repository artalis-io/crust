# Contributing to CRust

CRust is a research preview. Contributions are welcome when they keep the
properties that make its judgments meaningful. This document collects the
policies the repository already applies. The [README](README.md) explains the
project's purpose and guarantees.

## Principles

- **General semantics.** The verifier reasons about general resource
  abstractions: owners, loans, allocator instances, extents, typed places and
  contracts. Do not add rules that recognize particular projects, function
  names, record layouts or source locations.
  [`ci/general_boundary.py`](ci/general_boundary.py) enforces this for the
  general pipeline. The specialized engines in `src/production/` exist only
  to reproduce historical receipts and must not grow.
- **Refuse rather than assume.** A construct the profile cannot model is
  refused with an `unsupported` verdict. Never treat an unknown effect, an
  uninspectable permission or a failed parse as safe.
- **Explicit trust.** Every assumption a judgment depends on appears in its
  trust inventory or receipt. A conditional result is never reported as an
  unconditional proof.
- **Independent checking.** New judgment kinds are replayed by the Lean
  checker against the formal model, or are reported as native-only. Do not
  cache verdicts, and never weaken the replay to make a check pass.
- **Adversarial qualification.** Every capability comes with fixtures that
  must be rejected for the right reason, including coordinated corruptions,
  not only with examples that must be accepted.
- **Production-driven evolution.** Grow the admitted C profile in response to
  measured needs of real components, and show that each improvement applies
  to at least one independent component or project. Prefer exposing
  already-qualified semantics through the source pipeline over adding new
  formal primitives.

## Qualification

- [`ci/qualification.py`](ci/qualification.py) is the single inventory of
  mandatory checks, used by hosted CI and by frozen release qualification.
  Add new checks there, never to a separate list. A check whose inputs are
  missing is reported *blocked*, never passed.
- New CTest cases must be self-contained or classified in
  [`ci/ctest-classes.json`](ci/ctest-classes.json). The runner fails on an
  unclassified configuration.
- Historical receipts, manifests and qualification records are evidence.
  Record corrections in a new document or addendum; do not rewrite them.
- Configured admission or refusal of unsupported source is never counted as
  successful verification.
- Production evidence is reported separately as production function
  receipts, production-interface callers, or complete production lifecycles.
  A historical specialized receipt is never presented as evidence from the
  general pipeline.

See [docs/qualification.md](docs/qualification.md) for the tiers, platform
requirements and how to run frozen qualification.

## Changes

- Keep implementation, formal semantics, qualification evidence and
  documentation in separately identifiable commits.
- Do not modify external production repositories (Keel, Hull, bitnet.c,
  Inkleberry, OTTO) from this repository. They are pinned by revision.
- Commits to this repository are signed.

## License

By contributing, you agree that your contributions are licensed under the
[MIT License](LICENSE).
