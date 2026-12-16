Increment 2 gate (frozen sources, 0 changed; compiled model = sources)
- Theorem statements, source text: all 668 identical to the corrected baseline (3a17bd6).
- Elaborated #check (584 audited declarations): 583 identical; nullable_failure_discharges's statement
  `close {p with shape := some g} ...` prints its expanded structure update, which now lists the new
  `directTargets := p.directTargets` field. Same source text, same meaning (p with only shape replaced).
- Axiom sets of all previously audited theorems unchanged (77 historical Classical.choice uses identical).
- New theorems (14): propext, Quot.sound only.
- Graph suite native vs Lean: 54/54 (9 M1 call cases).
- Non-vacuity: holds; M1 kernel witnesses w_call_resolves (no axioms), w_call_admitted, w_call_successors,
  w_call_needs_direct (propext, Quot.sound).
- Kernel ctest: 2/2. Printer round trip of a call graph stable.
