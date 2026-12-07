# Tower-completeness lane (seal): record

Ruling D108 (2026-12-07): profile J (`w16b6j-dev-v1`) is not sealed; the premises of its conditional assembly must be
discharged. Coordinator ruling on J8 FINDING 4, option (a): this lane proves the B6b tower complete at J (block tower
and OUT-C joint tower): on true claims the honest tower prover returns `some`, and the verifier accepts the honest
rungs. A witness fact that the claims about the source are true may be a premise; the prover's success or the
verifier's acceptance may not. Final deliverable: a theorem discharging the J8 lane's temporary input `hTowerOk`.
Branch `claude/seal-tow` (from `claude/seal-j8` at `9c8fea55e`), gates `stow-g*`, files `JHonest/Tower*.lean`
(new names only; `TowerBackend.lean` and `TowerTotal.lean` already exist and are not ours).

## Session 1: inventory

### The objects (all executable, `B6bTowerExec.lean`, `B6bFirstExec.lean`, `JHonest/Prover*.lean`)

- Joint prover `ProverTower.produceJointTower`: `bindJoint`, `claimBatch`, `initialWeights`, `proveMaskedFold`,
  `afterSwitch` (`switchPack` then `commitSource`), positions after the W2 root, `openAt`, then **`firstJoint`** (the
  verifier's first rung, run by the prover on its own rung), `proveSuffix` (two `proveLater`, each ending in the
  verifier's **`replay`**, and `proveBaseLine`, ending in **`verifyBase`**), `encodeJointTower`, then the full verifier
  **`jointVerifyX`** on the encoded bytes.
- Block prover `ProverBlockTower.produceBlockTower`: the same shape with `bindBlock`, `unionWitness`, the A/H openings,
  **`firstBlockReplay`**, `proveSuffix`, `BlockFirstWire.encode`, then **`towerVerify`** with `firstBlock`.
- So "the honest prover returns `some`" already contains every verifier check. Completeness = every guard inside the
  prover (its own and the verifier's) passes on honest data, plus the decode/encode round trip of the final re-check.

### Refusal sites and whether they can fire on honest data at J

| site | where | at J |
|---|---|---|
| zero draw (`drawField _ false`) | every rung | never: `allowZero = true` (joint: literal `true`; block: `jCfgV2 = ⟨laterV2, true, _, _⟩`) |
| `canon` of a challenge (`advance`, block `ε`) | fold rounds, block start | never: `TowerTotal.challengeFp2_canon` |
| `challengeIndices` | positions | total on a power-of-two domain (`TowerTotal.challengeIndices_pow2_total`) |
| `makeRound` cube-sum check | prover fold | passes iff the incoming target is the true inner product (`FoldTotal.proveMaskedFold_total`) |
| `authenticate` | opened columns | `ProverCommit.committed_column_verifies` (honest tree) |
| `genTarget` / `srcCol` word counts | opened columns | shape facts (lanes) |
| `generatorWeights` guards | BAT | public: `codeLog ≤ nttLog`, carry fits, positions in domain |
| `switchPack`, `commitSource`, `sourceRowsOk` | switches | coin shape and canonicity (sampler facts), public geometry |
| `proveBaseLine`'s `dot w data = target` | BASE | **the propagated true-claims identity** (below) |
| `verifyBase` claim check, `generatorAt` check | BASE | linearity of `dot` and of the RS encoding |
| `jointVerifyX` / `towerVerify` re-check | end | decode/encode round trip, then the same deterministic computations |

No refusal site at J has a positive-probability failure on honest data that this inventory found: with `allowZero =
true` and canonical challenges the tower is expected to be perfectly complete (no probability term), given true
claims. (To be confirmed as each rung is proved.)

### The mathematical core (what is missing)

The next rung's fold succeeds only if its incoming batch is TRUE for the next committed data:
`dot b'.weights next.data = b'.target`. The verifier builds `b'` from the opened columns; the prover builds `next.data
= fold.data ++ fold.pads ++ oldU ++ unused` (`switchPack`). The identity needs:

1. **RS encoding** (missing): an opened column word is the row's codeword at `z = evalPt codeLog pos`:
   `m(z) + (z^n − 1)·p(z)`. The prover commits through the radix-two NTT `ProverCommit.evalRadix` /
   `encodeCoeffRow`; the verifier's weights use powers of `z` (`generatorWeights`, `powSeq`) and BASE uses Horner
   (`generatorAt`). The NTT/Horner agreement is not in the tree ("no general fast/slow equivalence is assumed").
2. **Fold linearity** (missing): the iterated `shrink` of the padded row-major data by the fold point equals
   `Σ_i eq(ρ, i)·row_i` (the `eqW` order: point[0] is the top bit, `shrink` folds the top half first).
3. **Fold end** (in `FoldTotal`, private): the final sum is `ε·⟨coeff', data'⟩ + uPrefix(u, ρ)`
   (`RoundInv.sumEq` at `point.length = k`).
4. **BAT identity** (missing): `dot (generatorWeights pairs) carry = Σ a·fs(z) + u·U(z)`, `maskTargetAdd` against U is
   `sc·uPrefix`, the `ε`-scaled coefficient prefix (`laterWeights` dense; `firstBatchW` sparse via `addTerms`, which
   needs the sparse/dense coefficient-fold agreement for `initialWeights`).
5. **Transcript agreement** (partly in the tree): `makeRounds_replays` (prover fold = verifier `foldRounds`), the
   later rung's `laterT0` reads only `maskSum`, the positions use the same absorbs.
6. **Round trips** (missing): `decodeJoint (encodeJointTower first tail) = some (first, tail)` and the block's
   `decodeTower` with `BlockFirstWire.decode ∘ encode` (multiproof expansion).

### The true-claims premise (allowed by the ruling)

Joint: each site's value is the claimed linear form of the committed packed words (`Σ_terms coef · Σ_j eq(pt, j) ·
data[row·width + column + j]`). Block: the same for A's and H's claims on the union. Stated per claim, about the source
only; it implies `claimBatch`'s target `= ⟨initialWeights terms, data⟩`, the hypothesis `FoldTotal` needs.

### Draft `hTowerOk` seen in the J8 worktree (uncommitted, not yet posted)

`HonestTowerInput.TowerOkJ` (`BlkTowerOk`, `JointTowerOk`). Note for the J8 lane: `JointTowerOk` quantifies `∀ ending`
(the outer transcript) and `BlkTowerOk` `∀ afterMask`; `bindJoint` / `bindBlock` refuse an unkeyed transcript
(`outer.key = none`), so the clauses must be restricted to keyed transcripts (or the reachable one) to be true. The
claims (`cur1.census`, the block's `openingInput`) must be true about the committed source; that is the witness fact
this lane takes as a premise.

### Pieces (session 1)

| commit | file | gate | content |
|---|---|---|---|
| `43a9ba504` | `JHonest/TowerNtt.lean` | stow-g1 PASSED (1,310 modules, 496 witnesses, 1,227 modules / 45,566 declarations, standard axioms) | `twoAdicRoot_toGF` (= `rootGF k`, k ≤ 32), `rootGF_half`, `evalPt_toGF`; `powPushRun_spec`; **`evalRadix_spec`** (the radix-two transform); **`encodeCoeffRow_at`**: the committed word at a position is `m(z) + (z^n − 1)·p(z)` at `z = evalPt codeLog pos` |
| `04f97703f` | `JHonest/TowerColumn.lean` | stow-g2 PASSED (1,311 modules, 497 witnesses, standard axioms) | `honest_opening` (exists, authenticated, words = encoded lanes); `codeK` (a row's codeword in `K`); **`lanePair_toK`**; **`extColumn_genTarget`** (W2/W3: `genTarget` returns `Σ_i g_i·codeK(row_i)` and U's codeword); `physicalRows_baseU`, `physicalRows_a`, **`laneBase_toK`**, **`srcCol_rows`** (base-field sources) |
| `c51de2f4b` | `JHonest/TowerFoldEnd.lean` | stow-g3 PASSED (1,312 modules, 498 witnesses, 1,229 modules / 45,602 declarations, standard axioms) | `makeRounds_shrink`, `foldRounds_coeff_free`, `uPrefix_toK` (prover U prefix = model `uPre`), **`proveMaskedFold_end`**: on a true target the fold returns, the verifier's `foldRounds` replays it from the padded coefficients, data/pads/coeff are the iterated `shrink`, final sum `= ε·⟨coeff', data'⟩ + uPre` in every `K` |

Root import lines are in separate commits (`55f3c7c39`, `e9ee57f24`, `fa9a8856d`).

### What J8 must supply at reachable states (posted to the coordination log)

1. Keyed transcripts: `bindJoint` / `bindBlock` refuse `outer.key = none`; `JointTowerOk`'s `∀ ending` and `BlkTowerOk`'s
   `∀ afterMask` must be narrowed to keyed (or the reachable) transcripts.
2. True claims (the ruling's witness fact), per claim, executable form: joint `∀ c ∈ claims, ∃ w, initialWeights
   g.src (claimTerms 0 Fp2.one c.terms) = some w ∧ dot w src.source.data = c.value`; block the same on the union
   shape and data, A's claims at row base 0 and H's at `G.a.rows`.
3. Claim well-formedness (guards of `claimBatch` / `bindJoint`): site count `= evalSites`, `layoutOk`, `kind = some o`,
   canonical values, every term inside the row width with a point of its span's log (canonical).
4. Tower coin shapes (sampler facts, like `CommitTotal.JointCoinsOk`): per switch `unusedWords`, `freshPads`, `freshU`
   lengths and canonicity for W2, W3, W4 (W4: `freshU = []`); BASE message `= w4.width`, pads `= w4.pads`, canonical.

### Pieces (session 2)

| commit | file | gate | content |
|---|---|---|---|
| `574a9b842` | `JHonest/TowerLaterK.lean` | stow-g4 PASSED (1,314 modules, 500 witnesses, 1,231 modules / 45,685 declarations, standard axioms) | `encCo_sum`, `encCo_congrL`, `encCo_tail` (encoder linear, zero tail droppable); `rowOf_getD`, `uMsg_getD`, `drop_getD`; `rows_code`, `u_code` (the opened readings as encoder values); `sum_zip_gens`; **`later_next_K`**: the outgoing weights' claim on the honest next message `data' ++ pads' ++ u ++ unused` equals the `draws` target, in `K` |
| `574a9b842` | `JHonest/TowerLater.lean` | stow-g4 | `commitRowsWith_ok`, `foldl_drawStep_true`, **`draws_true`** (batching never refuses at allowZero = true), `SrcFacts`, `later_col`, `later_cols` (honest columns pass `laterCols` with the readings), `LaterGeoOk` (public transition geometry), `SwitchCoinsOk` (coin shapes), `switch_rowsOk`, `TrueBatch`, **`proveLater_complete`**: on a true batch over an honest W2/W3 commit, `proveLater` returns, the next source is honestly committed, `replay` accepts with the handed-on batch, which is TRUE for the next committed data; fixture: a concrete W2 to W3 rung |
| `c0cd4ad64` | `JHonest/TowerBase.lean` | stow-g5 PASSED (1,315 modules, 501 witnesses, 1,232 modules / 45,730 declarations) | `physicalRows_w4`, `BaseFacts`, **`generatorAt_encCo`**, `generatorAt_some`, `resp`, **`dot_response`**, `BaseCoinsOk`, `mask_rowsOk`, `encCo_lin`, `w4_word`, `auth_canon`, `base_col(s)`, **`proveBaseLine_complete`**: on a true batch over an honest one-row W4 commit with shaped BASE coins, `proveBaseLine` returns and `verifyBase` accepts with the returned terminal transcript; fixture: a concrete BASE |
| `b8f2d1f47` | `JHonest/TowerDense.lean` | stow-g6 PASSED (1,316 modules, 502 witnesses, 1,233 modules / 45,748 declarations) | `spanStep`, `termStep`, `dotK_modify`, `foldl_spanStep`, `foldl_termStep`, **`dotK_initialWeights`** (the dense weights' claim is the sum of the terms' span contributions), `sum_rows_cols`, **`dense_fold`** (row-weighted dense columns = terms weighted by `eqP` at their rows), **`sparse_span`** |

Root imports in separate commits (`e3d2e60d9`, `ad09e2415`, `b6d66fe2d`).

J8's final form (coordination log 07:05:47Z; branch `claude/seal-j8` commit `8e0246425`, file
`JHonest/HonestTowerInputK.lean`): `TowerOkJK P t0 s` with fields `blk : BlkTowerOkK`, `joint : JointTowerOkK`; keyed
transcripts; premises `TowerClaimsTrue` (a), `SitesWellFormed` / `BlockClaimsWellFormed` (b), `TowerCoinsOk` (c, their
`SwitchCoinsOk old next uLen` and `BaseCoinsOk w4`, not the tower lane's same-named structures: convert in step 5). Not
yet merged into `claude/seal-tow` (merge when composing).

## Plan

Done: 1 (TowerLater), 2 (TowerBase); the dense half of 3 (TowerDense). Remaining, in order:

3. First rungs.
   - Joint (`TowerFirstJoint.lean`): `claimBatch`'s target is TRUE for the dense weights (from `TowerClaimsTrue`:
     `dotK_initialWeights` on each claim, `claimTerms` scales amounts by the draw, `dot` linear over the flattened
     terms); `proveMaskedFold_end` with `coeff = initialWeights`; the verifier's `foldRounds` with `[]` coefficients
     (`TowerFoldEnd.foldRounds_coeff_free`); base-field source columns (`TowerColumn.srcCol_rows`, `laneBase_toK`,
     `physicalRows_baseU`); the BAT identity with sparse terms: `FirstW.dotK_firstW` + `sparse_span` + `dense_fold`
     (+ `FirstW.termAmt_toK` for `amtF`'s amount `sc·eps·eqW(point,row)·coef`) against `later_next_K`'s pattern;
     `bindJoint` (`TowerTotal.bindJoint_total`, keyed transcript), `firstJoint` acceptance; then the first switch is
     `proveLater`'s switch (`switch_rowsOk`). Output: `TrueBatch G.w2 w2.source.data b2`.
   - Block (`TowerFirstBlock.lean`): the same on `ProverBlockTower.unionShape` with `unionWitness`, A and H openings
     (`physicalRows_a`, `physicalRows_baseU`), `oldCols`, `firstBlockReplay`, `bindBlock_true_total`.
4. Round trips: `decodeJoint (encodeJointTower first tail) = some (first, tail)` (`rdLater`/`rdBase` on the encoders,
   lengths from `replay_eq_some_iff` / `verifyBase_eq_some_iff`); block `decodeTower` with
   `BlockFirstWire.decode ∘ encode` (multiproof expansion).
5. Composition: `proveSuffix` from `proveLater_complete` twice + `proveBaseLine_complete`; `produceJointTower`,
   `produceBlockTower`; convert J8's `TowerCoinsOk` to `SwitchCoinsOk`/`BaseCoinsOk` here; `LaterGeoOk` at J's
   shapes by closed evaluation (`attachmentCfg`, `jCfgV2`, `laterV2`); the honest commitment of `jointCommit`'s and
   `blockSourceA/H`'s sources (`commitSource` = `commitRows`); discharge `TowerOkJK`.

## Log

- Session 1: `43a9ba504` TowerNtt + record (stow-g1), `55f3c7c39` root import; `04f97703f` TowerColumn (stow-g2),
  `e9ee57f24` root import; `c51de2f4b` TowerFoldEnd (stow-g3), `fa9a8856d` root import.
- Session 2: `574a9b842` TowerLaterK + TowerLater (stow-g4), `e3d2e60d9` root imports; `c0cd4ad64` TowerBase
  (stow-g5), `ad09e2415` root import; `b8f2d1f47` TowerDense (stow-g6), `b6d66fe2d` root import.
