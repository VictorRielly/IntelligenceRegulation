# D26 continuous mask, regular opening and frame closure

The accepted M state now feeds the regular checks directly. Every
regular opening takes the preceding check's returned transcript state.
The claim guard runs on a clone and does not become the next live state.
The reader advances the frame only after all openings pass and the live
end tag matches the trailer.
[Lean proof](D26ContinuousClose693.lean) · [Formal certificate](D26_CONTINUOUS_CLOSE_693.json)

Nine Lean declarations cover the continuous close. The block theorem
starts at the corrected decoder and follows
verified slots to the sourced M ledger. It binds each subsequent job to
the matching decoded opening, emitted claims and owner root. Boundary
jobs read the prior accepted owner's root. An accepted block stages the
exact input bytes and carries the new owner only after the complete
opening trail and trailer checks pass. Claims and field evaluators
are still the ones supplied by the checked source schedule.

The continuous replay uses the completed M check from 692 and fresh
regular field checks built from the source recipes in 579 and 640. It
does not substitute a saved transcript state at any opening boundary.
It recomputes the source claims, reserved-row and challenge guards,
weighted group equations, all queried Merkle paths, and group and
proximity equations on the sampled columns. The preceding accepted
frame feeds all 33 boundary seams, and OUT opens the sealed input
owner with the token half first and the selector half second.
[Continuous replay](D26_CONTINUOUS_CLOSE_694.json) · [Sourced M ledger](D26_MASK_LEDGER_691_692.md)

All 34 retained frames closed on this path. The 103 regular openings
consumed 5,934 ungrouped claims, checked 1,511 clear-vector group
equations and 450,888 sampled field equations over 28,696 ordered
regular column occurrences. The same replay also recomputed the
692 M checks and their 8,704 column occurrences. The controls alter
a terminal value, reuse the clone's post-state as a live entry,
substitute the current boundary root for its predecessor, and reverse
the sealed input halves.

This is a source-shaped replay of the retained receipt and a Lean
trace theorem for the compiled reader. It is not a fresh Rust prover
or verifier process. It does not yet establish private transport across
distinct admitted receipts, actual mint and service query histories,
the deployed publication boundary, or a concrete BLAKE3 comparison.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_continuous_close693.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_continuous_close694.py
```
