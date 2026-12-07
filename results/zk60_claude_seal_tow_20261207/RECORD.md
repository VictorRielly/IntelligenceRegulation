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

## Plan

1. `TowerNtt.lean`: `twoAdicRoot k` is `rootGF k` (k ≤ 32); `evalRadix` computes the DFT; `encodeCoeffRow` at a
   position is `m(z) + (z^n − 1)·p(z)` at `z = evalPt codeLog pos`.
2. `TowerFoldLin.lean`: iterated `shrink` = `eq`-weighted row sum; the fold-end identity.
3. `TowerBat.lean`: the BAT identity for `laterWeights` and `firstBatchW`; the column reading (`genTarget`, `srcCol`)
   of an honest opening.
4. `TowerLater.lean`: `proveLater` returns `some`, its batch is true for the committed next rung (induction step);
   `TowerBase.lean`: `proveBaseLine` returns `some`.
5. `TowerFirst*.lean`: the joint and block first rungs; `TowerRound*.lean`: decode/encode round trips.
6. `TowerJ.lean`: compose at J's shapes; discharge `hTowerOk` in the J8 lane's posted form.

## Log

- Session 1: record (this file).
