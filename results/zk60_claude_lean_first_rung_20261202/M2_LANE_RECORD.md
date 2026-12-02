# D98 Lean lane, milestone 2: the executable first rung (2026-12-02)

Branch `claude/lean-first-rung-m2`, base `83ef401a6`. Rust read at that base (paths under `ops/zkp-mvp/gpu-metal/`); the
citations are in the file headers.

## Piece 1 (done): J5's executable first rung, both forms

**Files**
- `formal/ZK60Formal/B6bFirstExec.lean`. It defines:
  - `claimBatch` (`from_weighted`);
  - `addTerms` (`add_terms`);
  - `srcCol` (`fold_source_column` plus U's two lanes);
  - `firstBatchW` (`batch_next_with` / `batch_from_source`);
  - `firstJoint`, J's first rung, an instance of `FirstJoint`;
  - `jointVerifyX`: J's whole tower verifier with nothing abstract;
  - `firstBlockReplay` and `firstBlock`, the block's first rung, an instance of `FirstBlock`. Its one abstract part is
    `FirstWire::decode`'s multiproof expansion. Soundness does not rely on it, because every expanded column is
    authenticated again, as the Rust does.
- `formal/ZK60Formal/B6bFirstExecSpec.lean`. Its theorems:
  - `firstJoint_eq_some_iff`, `firstBlockReplay_eq_some_iff`, `srcCols_isSome_iff` and `jointVerifyX_ok_iff`: what each
    form accepts.
  - Agreement with the milestone-1 model: `claimBatch_target_toK` (the batched target is `firstTarget`);
    `foldRounds_toK` (the rounds' final target is `quadRound` iterated); `eqW_toK` (the row weight is the `bitW`
    product, the model's `L`); `srcCol_toK` (a column's folded value is `Σ rowW·row`, and U is its last two lanes).
- `formal/ZK60Formal/J5CorpusCheck.lean`, with new flags `--first` and `--first-mutant`:
  - J's small proofs run with the executable first rung.
  - Every honest proof's W2 batch is compared with the Rust's (`firstAgrees`, `firstAgreesBlock`).
  - The installed geometry `JI` keeps the stand-in. Its direct generator weights are about 1.4·10^8 list cells, too
    many for the interpreter.
- `ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower/j5_tower_export.rs` (test-only):
  - `source_damages`: 9 damaged J source-rung cases.
  - The block's first-rung data: `a`/`h` shapes, `BTERMS`, `BFOLD`, `BCOL`.

**Agreement corpus, regenerated at this branch.** Rust export guard run `29b1d0d26c1b`:
- 36,201,031 bytes, SHA-256 `d302cb5747692ebe93bac990e7f3090e47edb7b6f063521b229b0c3543fc98e6`, kept outside the
  repository.
- 183 cases. 19 of them are new damaged source-rung cases on J1, J2 and JI.

Lean `--first` run (guard `b55959507ef7`, 472 s): 5 proofs, 192 checks, 0 failed. These are 183 case verdicts and new
outer states, 5 bind comparisons, and 4 first-rung batch comparisons (J1, J2, T1, T2).
- J1 and J2 ran end to end with the executable first rung (`jointVerifyX`).
- JI kept the stand-in first rung (too large for the interpreter, see above), so its 3 source-rung damage cases are
  not covered by the executable first rung.
- T1 and T2 ran the executable block first rung from the bound batch.

**Negative control** (`--first-mutant`, guard `9c35761e23fb`): 6 failed, as it must. The mutant changes two things:
J's source columns go unauthenticated, and the block's columns are authenticated under a wrong tag. The 6 cases that
disagree with the Rust are exactly the expected ones:
- J1 and J2 `src_salt_flip` and `src_path_flip`: the Rust refuses (VER), the mutant accepts;
- T1 and T2 `honest`: the Rust accepts (OK), the mutant refuses.

**Not proved: the outgoing W2 weights.** That the weights equal the model's `LaterRung.nextVal` is still open, the
same gap as for the later rungs.

## Pieces 2 and 3 (not done)

There is no Fiat–Shamir lift of the first rung's rounds, and no Merkle extraction tied to `csX`. So none of
`hFirst` (J6: `JBlockSound`, `JBlockFS`, `JBlockRel`, `JBlockM`, `JBlockDec`; J7: `JRunSound`, `JRunBridge`,
`JRunHdr`, `JRunInst`, `JRunProf`, `JRunWide`) or `hFirstJ` (J7) is discharged.

What the lift needs:
- an `RbrWide` instance with the first rung's challenge schedule:
  - the bind's draws (one per claim, on the outer clone);
  - `ε` and the `k` fold points (child transcript);
  - `t` position indices;
  - `1 + 2t` BAT draws;
- each round's bound carried from `B6bFirstSound.lean` through `prob_fp2_vec_le`'s bias factor;
- the nested-transcript composition (outer clone, then child), which is not yet modelled for the later rungs either;
- the L8-5 transfer from `Tr` to the chain.

## Also

- `JGeom.lean`'s stale `installed_tower` citation is fixed (now `:552-568`).

## Gates

- **Whole-tree build:** `cargo zk lean` passed. The build is guard run `72f2639ef49a`; the axioms checks are
  `959f805dbd38`, `beabf7e18f69` (J4) and `92cd3a013159` (J5). An earlier run, `98aa9bed18fb`, failed on one proof
  step, which was then fixed.
- **Axioms:** `#print axioms` on the 11 new theorems (guard `8764d79b2530`) shows only standard axioms. Four of them
  use only `propext` and `Quot.sound`. There is no `sorry`.
- **Name scan:** 46 new names, no duplicates. Before this scan, `eqFactor` was renamed to `eqWFactor`, because
  `ZK60.Exec.eqFactor` exists and the TowerExec files open `ZK60.Exec`. Likewise `openingProfile` became
  `firstOpeningProfile`, because it clashed with J5CorpusCheck's.
- **`rfl` closes:** only definitional unfoldings of the same fold:
  - `eqW_toK`'s `h1`: `eqW` restated with a named step;
  - one `foldl` cons step in `foldRounds_toK`.

  No equality between different fold functions is closed by `rfl`.
