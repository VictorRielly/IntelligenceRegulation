# D102 library, step 1, sub-step 1c: `CommitComponent`, `par`, `fork` (2026-12-03, D103)

Branch `claude/lean-lib-s1c`, base `465aa107b` (perf/zk-batch-optimizations, after step 1a/1b's merge). Additive only.

## Files

- `formal/ZK60Formal/Lib/CommitComponent.lean`
- `formal/ZK60Formal/Lib/Fork.lean`
- two import lines in `formal/ZK60Formal.lean`

## What is proved, with its non-vacuity witness

**`CommitComponent`.** The structure has these fields:
- the executable verifier and its model (`verify`, `accepts`, `verify_iff`);
- the failure probability at the parameters, `failProb θ`, which each instance defines concretely, for example
  `extract_fail_run` for the salted Merkle commitment in step 2;
- its SYMBOLIC bound `failErr : Θ → ℝ≥0∞` (D103) and `fail_le`;
- the hiding: `view`, `pub`, and `hides : CoinShift view pub`.

Theorems:
- `CoinShift.comap`: a coin shift read through a map on the data.
- `budget`: the failure bound as a one-term `Budget Θ`.
- `hide_law_eq`.
- **`CommitComponent.par`**: pairs of messages, coins, roots, claims, proofs, views and public parts.
  - The verifier is the conjunction.
  - The failure bound is the SUM of the two, by a union bound (`par_failErr`).
  - Hiding is `CoinShift.prod` on the projections.
  - `par_budget_total`: the parallel budget is the two budgets appended.
- Witnesses:
  - `padCommit`: the one-time pad, with an executable check `r = m + p`, failure 0, nothing public.
  - `padCommit_rejects`: a wrong opening is refused, so the acceptance predicate has content.
  - `padCommit_accepts`: the honest opening is accepted.
  - `padCommit_par_hides`: the law equality of the parallel composite at an instance.

**`Fork`.**
- `IOPComponent.toRbrWide`: a component with every round error within `ε` is `RbrWide` with `ε`.
- **`fork_sound`**: components on `FSTreeRbr`'s tree of chains, one per branch. The bound is
  `(q + ℓT)·ε + coll`, the tree theorem's coarse count; a path-wise tree theorem does not exist yet. The join's `hfinal`
  premise is DISCHARGED from the join component's `final`.
- `forkErr` and `fork_budget`: the tree's term as a function of `(q, ε)` (D103).
- Witnesses: `trivial_toRbrWide`, and `forkErr_mono` (the term grows with `q`, so it is not a constant).

## Not yet in step 1

- `IOPComponent`'s completeness, honest-prover and refusal fields: the next sub-step.
- A path-wise tree theorem, so that `fork` charges each verifier round its own error the way `seq` does.

## Gates

- **`cargo zk lean` PASS.** The build is guard run `f5f313cddffc` (4156 jobs).
- **Axioms** `6126ec14f8d4`: 568 modules, 23,629 declarations, only `propext`, `Classical.choice`, `Quot.sound`. The six
  Lib modules are in it: CommitComponent 35 declarations, Fork 6. J5 is `f3347532295b` and J4 is `b624edd716ff`.
- No `sorry`.
- **Name scan:** 28 new declarations, 0 duplicates by fully qualified name. Two base names also occur elsewhere:
  `budget` (`IOPComponent.budget`) and `comap` (`RbrWide.comap`). Both are namespaced and are referred to qualified.
- `rfl` closes: `par_failErr` (a structure field). None is between different fold functions.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read both modules' declarations and `fork_sound`'s statement. `fork_sound` is a corollary of the existing
  `fs_tree_sound`; one `rfl` (`par_failErr`) unfolds `par`'s own definition. No `sorry`, no `native_decide`.
- Limit to keep in view: `fork_sound` carries the tree theorem's coarse `(q + ℓT)·ε` bound. D55 fork-tree runs that
  need the path-wise charge (Audit M's single-doomed-fork zone on `FSTreeRbr`) need a path-wise tree theorem, which
  does not exist yet; it belongs with step 3 (FS unification).

## Witness wrappers (D103 convention), 2026-12-03

- Each of the six `Lib/` modules declares `nonVacuitySpec : NonVacuitySpec` and `nonVacuity : NonVacuityWitness
  nonVacuitySpec` over witnesses it already had (no new proofs). `Lib/NonVacuity.lean` is Sol's draft, byte-identical
  (SHA-256 prefix `02febf6c4400`), so Sol's gate pin merges on top.
- Coordinator's note: the gate can check that the pair exists and type-checks, not that `premises` and `honestAccepts`
  carry meaning; Sol's review reads each against the component's real premises and acceptance. Flags for that review:
  `Fork`'s fixture is a single branch, not a tree run; `CommitComponent`'s premises are `True`; `Budget` has no
  acceptance predicate, so its "honest acceptance" is a computed total.
