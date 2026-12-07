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

### Pieces (session 3)

Merged `claude/seal-j8` at `1846047fc` (merge `879cefec8`; root-import conflict, both sides kept).

| commit | file | gate | content |
|---|---|---|---|
| `5bddf3aa8` | `JHonest/TowerFirstK.lean` | stow-g7 PASSED (1,338 modules, 524 witnesses, 1,255 modules / 46,085 declarations, standard axioms) | `termAmt_scale`, `claimTerms_sum`, `claim_true_K`, `claimBatch_eq`, **`claimBatch_true`** (on `TowerClaimsTrue` groups the batched target is `dot (initialWeights ts) data`), **`dotK_firstW_later`** (the sparse first-rung weights read the later form on the folded dense weights) |
| `5bddf3aa8` | `JHonest/TowerFirstJCol.lean` | stow-g7 | `jsrcFacts_of`, `joint_col`, **`joint_cols`** (honest J columns pass `srcCols`), `FirstSwitchOk`, `first_switch_rowsOk`, `firstBatchW_some`, `firstSwitchOk_joint` |
| `5bddf3aa8` | `JHonest/TowerFirstJoint.lean` | stow-g7 | `batch_terms_ok`, `jointStart`, `JointFirstGeoOk`, **`jointFirst_complete`** (keyed outer, honest J commit, `SitesWellFormed` + `TowerClaimsTrue`, shaped first-switch coins: every prover step up to `firstJoint` returns, W2 honestly committed, the W2 batch TRUE), `jointFirstGeoOk_installed` |
| `392519ff8` | `JHonest/TowerWire.lean` | stow-g8 PASSED (1,340 modules, 526 witnesses, 1,257 modules / 46,155 declarations, standard axioms) | readers on encodings (`rdManyO_enc`, `rdLater_enc`, `rdBase_enc`, `rdTail_enc`), `encLater_length`, `encBase_length`, **`decodeJoint_encode`**; shapes from acceptance: **`laterOk_of_replay`**, **`laterOk_of_firstJoint`**, **`baseOk_of_verifyBase`** (the round trip needs no fact beyond the rungs' acceptance) |
| `392519ff8` | `JHonest/TowerJointTower.lean` | stow-g8 | `SuffixGeoOk`, **`proveSuffix_complete`**, `JointGeoOkJ`, **`produceJointTower_complete`** (incl. the final `jointVerifyX` on the encoded bytes), `switchCoins_of_J8`, `baseCoins_of_J8`, `jointGeoOkJ_installed` (closed arithmetic), **`jointTowerOkK_holds : ∀ P t0 s, JointTowerOkK P t0 s`** (no premise) |

Root imports in separate commits (`01c009ccc`, `350a3ca13`).

### Pieces (session 4)

Merged `claude/seal-j8` at `0c486eea3` (merge `26f590284`).

| commit | file | gate | content |
|---|---|---|---|
| `709754692` | `JHonest/TowerBlockCol.lean` | stow-g9 PASSED (1,346 modules, 532 witnesses, 1,263 modules / 46,269 declarations, standard axioms) | `rowOf_append_left/right` (union rows), `BaseSrc`, `baseSrc_a/h`, `codeK_congr`, `openAH` (the prover's openings), `AHGeoOk`, **`block_cols`** (honest A/H columns open, authenticate, `oldCols` reads the union rows' codewords and U's) |
| `709754692` | `JHonest/TowerFirstBlock.lean` | stow-g9 | `blockStart`, `BlockFirstGeoOk`, **`blockFirst_complete`** (keyed outer, honest A/H, `BlockClaimsWellFormed` + `TowerClaimsTrue` at bases 0 and A.rows, shaped first-switch coins: every prover step to `firstBlockReplay` returns, W2 batch TRUE), `blockFirstGeoOk_installed` |
| `3b6a9201b` | `JHonest/TowerBlockTree.lean` | stow-g10 PASSED (1,350 modules, 536 witnesses, 1,267 modules / 46,364 declarations, standard axioms) | `upA`, `levels_get/last`, `mapM_zipIdx_some`, **`honest_tree`** (an honest `commitRowsWith` oracle is a `PackTotal.ConsistentTree`, top = root, columns = honest openings), **`honest_pack`** (`pack` on honest openings = header ++ tail, expand restores) |
| `3b6a9201b` | `JHonest/TowerBlockExtent.lean` | stow-g10 | `nodup_eraseDups`, `peMiss`, `payloadExtent_eq`, `peMiss_selectedAt` (eraseDups chain ~ `selectedAt`), **`payloadExtent_tail`** |
| `3b6a9201b` | `JHonest/TowerBlockWire.lean` | stow-g10 | `cols_of_openAH`, `BlockWireGeoOk`, **`blockWire_complete`** (`BlockFirstWire.encode` returns bytes < 2^32 that `decode` reads back to the same rung) |
| `3b6a9201b` | `JHonest/TowerBlockTower.lean` | stow-g10 | `decodeTower_encode`, `BlockGeoOkJ`, **`produceBlockTower_complete`**, `blockGeoOkJ_installed`, `commitA_rows`, `commitH_rows`, `openingInput_ok`, **`blkTowerOkK_holds`**, **`towerOkJK_holds : ∀ P t0 s, TowerOkJK P t0 s`** |

## Plan

Done: `TowerOkJK` is discharged (`towerOkJK_holds`, `JHonest/TowerBlockTower.lean`), no premise beyond the
instance, start transcript and sample: J8's `hTowerOk` can be replaced by it.

Remaining (D109 genericity, NOT done): the pack proof is stated for the v1 leaf only. `PackTotal.pack_total` (used via
`honest_pack`) is generic in the hash `H` and the tags, but `RetainedFrontier.pack`/`expand` hash the payload with the
v1 leaf (`saltLeaf (H ⟨tag.col, bytes⟩) salt`). The privacy lane's `LeafRuleProver.packR lr` (branch `claude/seal-priv`)
is the leaf-generic twin. Plan: a twin `TowerPackLeaf*.lean` of `PackTotal` over a leaf function
`lf : (HIn → Dig) → MTag → Dig → List UInt8 → Dig` (= `LeafRule.leaf`), with `ConsistentTree.leaf_eq` stated as
`treeOf 0 i = lf H tag salt (colBytes col)`; its body is `PackTotal` with `payloadLeaf`/`readInitialLevel`/`expand`/
`nativeRoot`/`pack` replaced by leaf-generic twins (definitionally `packR lr` at `lf := lr.leaf`); then `honest_tree`
for `ProverCommitSalted`'s v2 oracle. The rest of the tower lane's proofs are generic in `H` and tags but use the v1
`ProverCommit`/`authenticate`; a v2 tower completeness needs the same twins of `TowerColumn.honest_opening` and
`TowerBlockTree.honest_tree` (the leaf appears only there and in `committed_column_verifies`).

## Log

- Session 1: `43a9ba504` TowerNtt + record (stow-g1), `55f3c7c39` root import; `04f97703f` TowerColumn (stow-g2),
  `e9ee57f24` root import; `c51de2f4b` TowerFoldEnd (stow-g3), `fa9a8856d` root import.
- Session 2: `574a9b842` TowerLaterK + TowerLater (stow-g4), `e3d2e60d9` root imports; `c0cd4ad64` TowerBase
  (stow-g5), `ad09e2415` root import; `b8f2d1f47` TowerDense (stow-g6), `b6d66fe2d` root import.
- Session 3: merge `879cefec8`; `5bddf3aa8` TowerFirstK + TowerFirstJCol + TowerFirstJoint (stow-g7), `01c009ccc` root
  imports; `392519ff8` TowerWire + TowerJointTower (stow-g8), `350a3ca13` root imports.
- Session 4: merge `26f590284`; `709754692` TowerBlockCol + TowerFirstBlock (stow-g9), `1918d7fae` root imports;
  `3b6a9201b` TowerBlockTree + TowerBlockExtent + TowerBlockWire + TowerBlockTower (stow-g10), `98fdf6384` root imports.

## Session 5: tower completeness at J v2 (D109), any leaf rule

Merged `claude/seal-priv` at `e134b44c3` (merge `c416f4bde`, clean) and again at `d8b4811c5` (merge `abfa03222`,
clean; S fixes: pinned v2 keys `DeployedV2Keys.JV2KeysPinned`, source pads as coins; the `LeafRule` spine files
`LeafRuleExec` / `LeafRuleProver` / `LeafRuleRun` unchanged).

Method. The privacy lane's twins (`authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, `verifyBaseR lr`,
`firstJointR lr`, `firstBlockReplayR lr`, `towerVerifyR lr`, `proveLaterR lr`, `produceJointTowerR lr`,
`produceBlockTowerR lr`, `packR lr` / `expandR lr`, `towerStepR lr`, `algorithmsR lr`) differ from v1 only in the leaf.
Every tower-lane lemma whose statement mentions one of them was restated with the twin and the original proof (a
mechanical substitution, checked module by module); lemmas that do not mention the leaf are reused unchanged. The
leaf genuinely enters only in four places, each proved generically: the tree's `leaf_eq` (`ConsistentTreeR`), the
payload reader (`payloadLeafR_enc`), the commitment's nodes (`commitRowsWith_totalR`,
`committed_column_verifiesR`), and `honest_treeR`'s leaf level.

### Pieces (session 5)

| commit | file | gate | content |
|---|---|---|---|
| `b61791b52` | `JHonest/TowerPackR.lean` | stow-g11 PASSED (1,366 modules, 549 witnesses, 47,083 declarations, standard axioms) | **`ConsistentTreeR lr H tag D`** (leaf `lr.leaf H tag salt (colBytes col)`), the leaf-free half of `PackTotal` on it (`packCandidate_totalR`, sibling / parent readers); fixture: a depth-two tree at `lrV2` whose leaf differs from v1's |
| `b61791b52` | `JHonest/TowerPackR2.lean` | stow-g11 | `payloadLeafR_enc`, `readInitialLevel_okR`, `expand_expectedCompactR`, `expand_within_native_extentR`, `expandR_of_packR`, **`pack_totalR`** (`LeafRuleProver.packR lr` total, within the extent, `expandR lr` restores); fixture + wrong-root negative control at `lrV2` |
| `53c920deb` | `JHonest/TowerSpecR.lean` | stow-g12 (PASSED, 1,389 modules, 572 witnesses, 47,610 declarations, standard axioms) | acceptance conditions of the twins: `replay_eq_some_iffR`, `verifyBase_eq_some_iffR`, `towerVerify_ok_iffR`, `jointVerify_ok_iffR`, `laterChain_eq_some_iffR`, `firstJoint_eq_some_iffR`, `firstBlockReplay_eq_some_iffR`, `jointVerifyX_ok_iffR`, `laterCols` / `srcCols_isSome_iffR`, `authenticate_canonR` |
| `53c920deb` | `JHonest/TowerCommitR.lean` | stow-g12 | `commitRowsWithR_v1`, **`commitRowsWithR_v2`** (= `ProverCommitSalted.commitRowsWithS`), **`authenticateR_v2`** (= `authenticateSalted`), `commitRowsWith_totalR`, **`committed_column_verifiesR`** (+ `committed_column_verifies_v2`), `commitRowsWith_rowsR`, **`honest_openingR`** (+ `honest_opening_salted`); fixture: a concrete v2 commitment whose opening authenticates |
| `53c920deb` | `TowerLaterR`, `TowerBaseR`, `TowerFirstJColR`, `TowerFirstJointR`, `TowerWireR`, `TowerJointTowerR` | stow-g12 | twins: `proveLater_completeR`, `proveBaseLine_completeR`, `joint_colsR`, `jointFirst_completeR`, `laterOk_of_replayR` / `laterOk_of_firstJointR` / `baseOk_of_verifyBaseR`, `proveSuffix_completeR`, **`produceJointTower_completeR`** |
| `53c920deb` | `TowerBlockColR`, `TowerFirstBlockR`, `TowerBlockTreeR`, `TowerBlockExtentR`, `TowerBlockWireR`, `TowerBlockTowerR` | stow-g12 | twins: `block_colsR`, `blockFirst_completeR`, **`honest_treeR`** (+ `honest_tree_salted` over `commitRowsWithS`), `honest_packR`, `payloadExtent_tailR`, `blockWire_completeR`, **`produceBlockTower_completeR`** |
| `53c920deb` | `JHonest/TowerOkR.lean` | stow-g12 | `cfgAlgsR lr P` (= `LeafRuleRun.algorithmsR lr (shieldConfigR lr P) shdP_U shdP_hbij`), `BlkTowerOkKR`, `JointTowerOkKR`, **`TowerOkJKR lr P t0 s`**, `blkTowerOkK_holdsR`, `jointTowerOkK_holdsR`, **`towerOkJK_holdsR : ∀ lr P t0 s, TowerOkJKR lr P t0 s`**, **`towerOkJK_holds_v2`**, `towerOkJK_holds_v2_pinned` |

Root imports in separate commits (`17c138c2e`, `a2099ae60`).

### Status (session 5)

Done: tower completeness at any `LeafRule` and any tags (`P.towerTags` arbitrary; the pinned v2 keys are an instance),
with no premise beyond J8's own (a)-(c), instantiated at `lrV2`. Generic where the privacy lane's pending fixes act:
pads and the sample are universally quantified (`s`), tags through `P`. `TowerOkJKR` mirrors `TowerOkJK` exactly with
the leaf-generic producer; a J v2 assembly can take `towerOkJK_holdsR lrV2` as its `hTowerOk`. If the privacy lane
changes `LeafRule`'s shape or the twins' argument order, the twins here are regenerated mechanically (the leaf-free
lemmas are reused, so only statements mentioning the spine move).

Not done (not in scope): `packOutR` totality (OUT-C retained groups, not used by the tower); `TowerOkJKR lrV1 ↔ TowerOkJK`
(definitional in principle, not stated, to avoid a large kernel unfolding).

- Session 5: merge `c416f4bde`; `b61791b52` TowerPackR + TowerPackR2 (stow-g11), `17c138c2e` root imports; merge
  `abfa03222`; `53c920deb` 15 twin files + TowerOkR (stow-g12), `a2099ae60` root imports.

### Session 6: NV hygiene (pre-merge clean-up)

The merge audit `zk60_j10_audit.py` fails closed on `premises _ := True` (NV_TRIVIAL). Sixteen of this lane's files
had one: `TowerBackend`, `TowerBlockCol`, `TowerBlockExtent`, `TowerBlockTower`, `TowerBlockTree`, `TowerBlockWire`,
`TowerCommitR`, `TowerFirstBlock`, `TowerFirstJCol`, `TowerFirstJoint`, `TowerFirstK`, `TowerJointTower`, `TowerOkR`,
`TowerPackR`, `TowerSpecR`, `TowerWire`. Each now pins a concrete fixture in `premises` and adds a failure control to
`honestAccepts`; no theorem statement or other definition changed. The nine `*R` files that re-export a base file's
spec (`TowerBlockColR`, `TowerBlockTowerR`, `TowerBlockTreeR`, `TowerBlockWireR`, `TowerFirstBlockR`,
`TowerFirstJColR`, `TowerFirstJointR`, `TowerJointTowerR`, `TowerWireR`) inherit the change.

- Geometry files (`TowerFirstBlock`, `TowerBlockTower`, `TowerJointTower`, `TowerFirstJoint`): fixture
  `(zero key, nttLog 21)`; failure control: at `nttLog = 0` the installed geometry check fails (code length above the
  NTT bound). `TowerFirstJCol`: the source shape is not a valid next rung (role). `TowerBackend`: the H-only mask count
  differs from the A/H-union count. `TowerOkR`: zero key; the wrong toy claim is not TRUE.
- `TowerCommitR`: position 3 opens and authenticates; the same commitment refuses an opening at its domain size.
  `TowerPackR`: the fixture tree; its v2 leaf is not the v1 leaf. `TowerSpecR`: rule `lrV1`; `lrV2` is a different
  rule (distinct empty-column leaf on a length-counting oracle).
- Small fixtures: `TowerBlockCol` (H's row is not A's), `TowerBlockExtent` (with the siblings selected nothing is
  missing), `TowerBlockTree` (sibling of `2 ^ 3` leaves the range), `TowerBlockWire` (a proof truncated inside the
  magic is refused by `decode` at every geometry), `TowerFirstK` (past the term's span it contributes zero),
  `TowerWire` (seven bytes are not a word).
- Session 6: merge `5c0e0e3c4` (main line `dd9d0a85f`); `a30f76f79` NV hygiene, 16 files (stow-g13 PASSED). Audit
  `zk60_j10_audit.py` on the commit: no NV_TRIVIAL (8 STRONG, 8 TOY_ONLY); it still fails on agent-name wording in
  comments of `TowerCommitR` (5 lines), `TowerBlockTreeR` and `TowerPackR2` (1 each), left for a separate comment-only fix.
