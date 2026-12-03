# Lib/Honest: lane record (Lean lane, 2026-12-03)

Branch `claude/lib-honest` from `22154b9b6`. D102 step 1, `IOPComponent`'s honest side: the honest prover,
completeness and refusals, beside the soundness core so `seq`, `fork` and the soundness theorems stay unchanged.

## What is proved (`formal/ZK60Formal/Lib/Honest.lean`)

- **Uniform challenges.** `chOfW n wd W v`: round `i`'s challenge read off a uniform draw of `W` digests per round
  (the first `min (width i) W`; all of them when `width i ≤ W`). `cutCh`, `shiftCh` split a schedule's challenges.
  `cutCh_chOfW_append`, `shiftCh_chOfW_append`: a draw for two schedules in a row (`Fin.append`) splits into the two
  schedules' draws.
- **Probability lemmas.** `prob_or_prod_le`: on a uniform pair, `Pr[A ∨ B] ≤ e₁ + e₂` when `Pr[A] ≤ e₁` and, at every
  first value where `A` fails, `Pr[B] ≤ e₂`. `prob_coord`: one coordinate of a uniform draw is uniform.
- **`IOPHonest c Wit Θ`**: the witness relation, the honest messages, the refusal predicate and its kind, parameters
  `param` with the symbolic bound `refuseErr`. `refuse_le`: for every draw width `W` at least every round's width, the
  refusal probability over uniform challenges is at most `refuseErr param`. `complete`: a true instance's honest
  transcript is accepted or the run refuses.
- **`IOPHonest.complete_prob`**: a true instance's honest transcript is rejected with probability at most
  `refuseErr param`.
- **`IOPHonest.seq`**: the honest side along `IOPComponent.seq`. The first side reads only its rounds' challenges,
  the second the rest; completeness composes (`passes`: an accepted first transcript makes the second statement true
  with the handed-down witness); the refusal bound is the sum, proved on the uniform draw (`Fin.appendEquiv`,
  `prob_or_prod_le`). The parked draft's free `refuseProb` field is gone: the bound is about the actual probability.
- **Witnesses** (Sol's strict rule: the main theorems applied on a fixture). `zeroDrawIOP`: one round, one Boolean
  challenge, the verifier rejects the draw `false` (a "zero draw"). `zeroDrawHonest`: refuses exactly on `false`;
  `refuse_le` at `1/2` from the exact probability of one coordinate. `zeroDraw_complete_prob` applies `complete_prob`
  (rejection at most `1/2`); `zeroDrawSeqHonest` and `zeroDraw_seq_complete_prob` apply `seq` and `complete_prob` to
  the component composed with itself (at most `1/2 + 1/2`). `Honest.nonVacuity`: the fixture `true`, a true instance,
  its honest transcript at the non-refusing draw accepted, and the rejection bound.

## Gates

`cargo zk lean` (D103 v4 checker) PASS: source 819 modules, no placeholders; build `ce4ca810f4b2`; NONVACUITY OK
`793b95db627a` (7 owned, typed witnesses, `Honest` included); AXIOMS OK `cb0366c7bb6b` (574 modules, 23,860
declarations, only `propext`, `Classical.choice`, `Quot.sound`); J4 `dbb6f699bd47`, J5 `fe70da9a220f`. No `sorry`; no
warnings in the new module. Name scan: 0 duplicates. No `rfl` closes an equality between two different fold functions.
