# Seal lane, reduction (D108): record

Branch `claude/seal-red`, base `aafaeb40c`. Brief: discharge `hStmtReduce`, `hExtractSound` and the free fields of
`JDeployedConfig` in `JPrivacy/JDeployedSeal.lean`'s `jDeployed_sealed_d105`. The audit is
`results/zk60_claude_seal_audit_20261207/README.md`.

## Proved (gated)

`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/QRangeJ.lean`
- `rhsJ_CBSegL_le_q100`: the right-hand side of J's run bound is at most `qa * 2^-100 + 2^-95` for every `qa < 2^100`.
  The only verifier-side premise is `bV + nV + 1 <= 2^63`. The guess term is taken in the form `guessJ_prob_le`
  proves, `T (T + 1) / |Dig|`.
- `digDiv_le_units` and `sq_le_units_q100` are the helper inequalities.
- Non-vacuity: at `qa = 2^70` the old `hq64` fails (`fx_old_fails`) while the new lemma applies, and its bound is
  strictly below 1 (`fx_bound_lt_one`). Failure fixture: at `qa = 2^100` the bound is at least 1 (`fx_q100_tight`).

## Findings

### 1. `hStmtReduce`: query range (settled) and adaptive statement (open)

**(a) The query range does not need to change.** `hq64 : qa + bV + nV + 1 <= 2^64` has exactly two consumers in the
chain (`FinJ4F.lean:847/1768`, `Stages/KnowJF.lean:925`):
- the two collision terms inside `rhsJ_CBSegL_le`;
- the guess term's `T <= 2^64` arithmetic (`hXgB`).

No window analysis reads it. `rhsJ_CBSegL_le_q100` absorbs all three quadratic terms into the per-query slack
(`2^28 - 41545240` units). The next step is mechanical: copy `jrun_JH4F_d105` and `KnowJF`'s closed theorem into new
files, replacing `hq64` with `qa < 2^100` and `bV + nV + 1 <= 2^63`, and swapping the final arithmetic step.
Nothing here needs Victor.

**(b) The adaptively chosen statement cannot be reduced black-box.**
- `hStmtReduce` asks that the adaptive bad-event probability be at most the probability for ONE fixed statement and
  adversary. Read that way, it is the adaptive result itself.
- Fixed-statement soundness does not imply adaptive soundness in general.
- The two black-box reductions cost a factor of `|ClsStmt|`, at least `2^256` from `inRoot` alone:
  - a union bound over statements;
  - guessing the statement.
- So the "explicit loss" route gives nothing usable.

Options:
1. **(Recommended) White-box adaptive J7.** Lift the RunFS window engine to a statement-indexed family: the window
   predicate reads the statement from the chain's header absorbs (`clsStart` absorbs `s` first).
   - Pointwise-in-`G` J7 facts transfer, because at each `G` the adaptive run is the fixed run at `s(G)`.
   - The probability premises `hCen` and `hSide` must be restated for the adaptive run.
   - First check that the forest roots `st` do not depend on `s`, so that `s` enters only through items.
   - Size: a lane of several sessions.
2. Restate `KnowledgeSound` for a statement fixed before the oracle is sampled. This weakens D63: the deployed prover
   chooses `inRoot`. Not recommended. **FOR VICTOR (decision needed):** only if option 1 is rejected.

### 2. `hExtractSound` is wrong-shaped and is not satisfiable as stated

- It quantifies over an ARBITRARY log `lg` and asks, pointwise in `G`, that `Ext lg (some s) fs` open the statement's
  input commitment at `G`. `Ext` cannot see `G`.
- Take two oracles `G1` and `G2` where the same constant frames satisfy `jDeployedRel`, but the commitment
  `s.inRoot` binds different inputs. Then no single `Ext` output opens at both. Hiding hash commitments allow exactly
  this.
- At an empty log the premise therefore fails, unless `jDeployedRel` is almost never true. In that case the J7 covers
  are unsatisfiable instead.
- `InSat` and `OutSat` in `JDeployedStmtRelParams` are free. Choosing `InSat := False` makes `hExtractSound` vacuous
  and the covers false, so the two premises trade content between them.

Which parts of `JRelD` are too weak, compared with `RunShapeProtocol.JointOkP` (`InOkP ∧ BlocksOkP ∧ OutOkP ∧ EpOkP`):
1. No `EpOkP`: nothing ties the IN-C token words to the opening of `s.inRoot` under `shdP_cin`. (`Stages/KnowJ.lean`
   says "`EpOkP` stays open".)
2. `InOkP`'s endpoint identity `epW = tokW` is missing.
3. Blocks: `BSat` uses `(bi k).Pb`, not pinned to `R.blks[k].pub` (needed for `BlocksOkP` / `runSatP_of_blocks`).
4. OUT-C: `jcsOutRel`'s verdict `b` is not pinned to `s.verdict` (`ypub`).

Recommended shape: the existing `JointExtractP` / `iopExtract_of_jointP` route. Use a log-reading extractor and a
probability bound `Pr[accept ∧ ¬ JointOkP(E(log))]`, proved as follows:
- the J7 run bound with `InSat := jcsInRel`, `OutSat := jcsOutRel`, `b := s.verdict` and `bi` pinned to `R`;
- plus an ROM log-extraction term (preimages absent from the log are guessed with probability at most `q / 2^256`
  each);
- plus `EpOkP` from the opening lane's `JcsOpenBndIn`.

### 3. `JDeployedConfig`: what pinning needs

- `localReadyAt` is analysis data only: `InstalledCover28Base.shieldReceipt_irrel_ready` shows the receipt does not
  depend on it. Any value works for prove and verify; the canonical one is `installedLocalReady` with a cover.
- `key` and `stageTag` are pinnable from `KeySepJ` (`litRunJ`, `jMaskTagJ`).
- The remaining fields are values taken from the deployed build, not constants in the tree: `embeddingDigest`,
  `weightsDigest`, `embeddingFold`, `checkOpening`, `statementDigest`, `blockDigest`, `towerTags`, `blockKey`,
  `jointKey`, `R₀` (load, passed, stageOk, layout flags), `domain`, `hw`, `hdr`, `baseEntry`. They need a pinned export
  of the deployed statement. Not done this session.

### 4. Rust checks at `classify_run.rs:961-1016`

These checks ARE modelled, as guards in `JRunAccept.accept` over fields of `Entry`. In the deployed config those
fields come from the free `cfg.baseEntry`, so they are unpinned:

| Rust check | `Entry` field | Value to pin |
|---|---|---|
| `rulings_are_built` | `rulingsBuilt` | |
| `cp.tier.check` | `tierOk` | |
| floor-bits policy | `floorBits` (`floorBits ≥ minBits`) | 97 at J |
| verifier policy minimum | `minBits` | runtime `--min-bits`, default 95, `classify_serve.rs:701` |
| block and segment counts | `blockCount` (`= l`, `segs = l + 2`; joint: 28 segments, 26 blocks) | |
| `fits_the_ntt_tables` | `fitsNtt` | |
| `check_tables` | `tablesOk` | |
| stage-shape pass | `legacyStack` | |
| `is_joint` | `isJoint` | |

- **Gap:** `tablesOk` is a bare `Bool`. That the tables are bound to the trained statement is not modelled, and the
  relation never reads the tables.
- **Cheap next step:** a predicate `JEntryPinned base` with these values, threaded through the pinned config.

## Session 2 (proved, gated)

Gate sred-g2 (commit `0927270a8`), q < 2^100 twins, each replacing `hq64` by `hqa : qa < 2^100` and
`hV : bV + nV + 1 <= 2^63`, the guess term kept as `guessJ_prob_le` proves it, the final step `rhsJ_CBSegL_le_q100`:
- `JRunSoundClosure/RunQ100J.lean`: `jrun_JH4F_d105_q100`.
- `JRunSoundClosure/KnowQ100J.lean`: `jrun_JH4F_closed_cen_d105_q100` (bound `qa*2^-100 + 2^-95 + epsCen`).
- `JRunSoundClosure/DeployedQ100J.lean`: `jDeployed_verifyH_closed_d105_le_q100` (at `jDeployedShieldProtocol`).

Gate sred-g3 (see the coordination log for the commit):
- `JPrivacy/JExtractX.lean` (ruling 2): `JRelX`, `JRunSoundX`, `jointExtractP_of_runSoundX`,
  `iopExtract_of_jointP_acc`, `knowledgeSound_of_runSoundX`, and **`jDeployed_knowledgeSound_of_runSoundX`**:
  `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol ...) eps` from `JRunSoundX` ALONE (CircuitIff, the output
  opening on accepted transcripts and `0 < R.blks.length` discharged at J). This replaces both `hStmtReduce` and
  `hExtractSound`. Failure fixture: `JRelX` fails at the statement `none` whatever the extraction.
- `JPrivacy/JConfigPin.lean` (ruling 3): `JEntryPinned mb`, `entryFlags_of_pinned`, `JConfigPinned mb cfg`
  (`cfg.key = some litRunJ`, `cfg.P0.stageTag = jMaskTagJ`, pinned entry), `jConfigPinned_keySep`,
  `jDeployed_prove_irrel_ready`, `jDeployed_verify_irrel_ready`. Fixture `mb = 95`; failure fixture `mb = 98`.

### The strengthened relation (ruling 2), exact shape

```
def JRelX (Jrel : Prop) (G : QB Lq -> Dig) (s : P.Stmt) (e : RunExt S P.Salt) : Prop :=
  Jrel                                                        -- J's run relation (JRelD at the run's families)
    /\ InSat R.inp e.tokW (e.planes 0)                         -- stage IN-C on the extracted planes
    /\ (forall t, e.epW t = e.tokW t)                          -- epW = tokW
    /\ (forall k (hk : k < R.blks.length),
          BlockOn R.blks[k].pub (e.planes k) (e.planes (k + 1))) -- blocks pinned to R.blks
    /\ OutOkP R (P.ypub s) e                                   -- verdict = s.verdict (ypub (some s) = s.verdict)
    /\ EpOkP P G s e                                           -- s.inRoot opens (shdP_cin) to the endpoint words

def JRunSoundX (E : log -> Stmt -> Receipt -> RunExt) (Jrel : log -> Stmt -> Receipt -> (QB Lq -> Dig) -> Prop) eps :=
  forall q (A : OC (QB Lq) Dig (P.Stmt x P.Receipt)), A.Bounded q ->
    prH (fun G => P.verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
       /\ not JRelX R P (Jrel log s rc G) G s (E log s rc)) <= eps q     -- s, rc, log read from A.runLog G
```
What the J7 instance lane (`claude/seal-j7`) must deliver: `JRunSoundX` at `jDeployedShieldProtocol` with
`eps q = q*2^-100 + c`, an extractor `E` reading the log, and `Jrel` its `JRelD` at the adaptive families. The
statement is adaptive by construction (`(A.runLog G).1.1`).

### Adaptive feasibility (ruling 1): feasible, white-box

- **Roots are statement-free.** The forest roots are `stJ`: `(key, startMsg domain)` and
  `(some jointKey, startMsg jointOpening)` (`FirstJointJCov.lean:1819`). `pubAt s` changes only `verdict` and
  `tokenRoot`, and `jointKey`, `maskTag`, `blockKey` come from `cfg.P0`. The statement enters only through items: the
  header absorbs of `clsStart` (shape, expected-IO with `s.inRoot`, verdict, ...) on the run root's chain.
- **The engine is already adaptive.** `FinJ4F.run_sound_coverLR` is generic in the prover's output type `beta` and the
  verifier `V : beta -> OC`, with `Acc` and `GoodW` arbitrary and the covers pointwise in `G`.
- **The J layer is pointwise.** `JRelD`, `RunAcc`, `CensusOK`, `JcBrH`, `JcCsIO4` take oracle-indexed families
  `E R B I BT JT segs`; `RunAcc ... G` reads them only at `G`. So at the adaptive run use
  `E_A G := iEH (entryAt base domain key hw (sOf G)) G`, `R_A G := iR (pubAt (sOf G)) (Ic (sOf G)) G`, etc., with
  `sOf G := (A.run G).1`; `verifyReceiptH_adapt` and `jrelD_of_good5At` apply at each `G` with `V := pubAt (sOf G)`.
- **What changes type:** `JDeployedStmtRelParams` carries the field `K'`, the block types and `b4` per statement;
  the adaptive version needs them uniform (a `JDeployedRelParamsA` with `Ic : forall s, RtInc ... (gIn (pubAt s)) p`).
  `bVJ ... (pubAt s)` reads only `gIn`, `gOut`, `blocksAt`, which `pubAt` does not change (expected `rfl`; to check).
- **Premises to restate for the adaptive run:** `hCen` and `hSide` (probabilities), and the pointwise covers,
  `hpfx`, `hposN`, `hrep`, `hcovL` at the verifier `fun o => vOCJsF ... (pubAt o.1) ... o.2`.
- **Hardest part:** the census bound `KnowJF.jcs_census_bound_J7` is itself a fixed-statement probability bound
  (through `FirstJointJCov.hFirstJ_inst`, `LaterJointJ.hLaterJ_inst`); its adaptive lift is a separate piece.

Plan (files under `JRunSoundClosure/`, line estimates):
1. `AdaptRelJ.lean` (~350): `jrun_rel_inst5H4L_A`, the J layer at the adaptive families over `run_sound_coverLR`.
2. `AdaptRunJ.lean` (~450): `jrun_JH4F_A`, then `jrun_JH4F_closed_cen_q100_A` (q < 2^100).
3. `AdaptDeployedJ.lean` (~400): `JDeployedRelParamsA`, the deployed adaptive bound, and `JRunSoundX` from it given
   the instance lane's `Jrel -> JRelX` covers (the extractor `E`).
4. Census adaptive lift (instance or census lane; several sessions).

## Findings (session 2)

5. **The census term breaks the D105 shape.** `J7FixedStmtVerifyData.hCenLe : epsCen <= 2^-95`, but the census bound
   `jcs_census_bound_J7` is `qa*2^-100 + 2^-95 + (later and first-joint terms)`. For `qa >= 1` `hCenLe` cannot be
   discharged from it, and the total is about `2*qa*2^-100 + 2^-94 + ...`, above D105's `q*2^-100 + 2^-95`.
   The census bound also asks `hqa : qa <= 2^64` (`KnowJF.lean`, `jcs_census_bound_J7`), the same range gap that
   `QRangeJ` closed for the run term. Options: (a) tighten the census constants and extend its range (the audit's
   item 3); (b) if (a) cannot reach the target, restate the soundness error. (b) would be a ruling.
6. **No export of the deployed J statement is in the repository** (only 1B-native `statement.json` files).

### Export needed for the remaining config fields (ruling 3)

A CPU-only run under the guard, on the installed profile `w16b6j-dev-v1`, that writes ONE JSON file (hex bytes) with:
the run profile `domain` bytes; the header words `hw hdr` (`shape`, `inDig`, `pubSt`, `params`, `calib`, `sched`,
`chunk`); `P0`: `embeddingDigest`, `embeddingFold`, `weightsDigest`, `inRow`, `outRow`, `ioIn`, `ioOut`, `checkOpening`,
`towerTags`, `blockKey`, `jointKey`, `statementDigest`, `blockDigest`; `R0`: the per-block `load` digests, `passed`,
`stageOk`, `legacyStack`; and the run key and stage tag (to cross-check `litRunJ` and `jMaskTagJ`). Then a script
generates `JPrivacy/JDeployedConstsJ.lean` from the JSON and a checker regenerates it and compares byte for byte.
`tablesOk` stays a premise: the relation never reads the tables, so their binding to the trained statement is an
explicit remaining premise until the tables are modelled.


## Session 3 (proved, gated)

Merged `claude/seal-j7` (twice; root-import conflict kept both sides). Gate sred-g4, commit `6a3b50156`:
- `JRunSoundClosure/AdaptRelJ.lean`: `jrun_rel_genL`, J's relation layer (`FinJ4F.jrun_rel_inst5H4L`) for ANY
  oracle-indexed families `E R B I BT JT segs`, any acceptance event `Acc` that implies `RunAcc`, any prover output type;
  `hacc5_gen` (`haccJH4` with the families free); the adaptive families `aE aR aB aI aBT aJT aSegs` (each reads the
  prover's statement `(A.run G).1`), `aAcc` (the deployed receipt verifier at that statement), `aRunAcc_of_acc`;
  `aE_const`, `aR_const` (a constant-statement prover gives the fixed families).
- `JRunSoundClosure/AdaptRunJ.lean`: `jrun_closed_q100_A`, the closed J7 run bound at a prover-chosen statement for every
  `qa < 2^100`: `Pr[aAcc ∧ ¬ JRelD(adaptive families)] ≤ qa·runQ·u + runC·u + 3·qa·u + εCen`. Verifier replay
  `vA o = vOCJsF … (Vs o.1) … o.2`, uniform `bV ≥ bVJ … (Vs s) …`. The census term is still the premise `hCen` (at the
  adaptive families).
- `JRunSoundClosure/QUnitsJ.lean` (item 2, arithmetic): `rhsJ_units_q100`, `jointFirst_tight_le_q100` (unchanged
  `fjQ`, `fjC`), `laterJ_units_q100` (`TV ≤ qa + 2^63`, `nVL + 1 ≤ 2^63`), `εJTq q = q·(totQ + 4)·u + totC·u`,
  `totJTq_le`, `εJTq_le_d105`. Per query `43425172` units (`εJT` + 4), constant unchanged `7028472298`.

Gate sred-g5 (see the coordination log for the commit):
- `JRunSoundClosure/AdaptDataJ.lean`: `JAdaptRunData key domain Vs eHs A qa`, every input of `jrun_closed_q100_A` as a
  named field (the window family `Wd` stays a named input), and `JAdaptRunData.bound`.
- `JRunSoundClosure/AdaptDeployedJ.lean`: `aProj s0 A` (statement, `s0` for `none`; frames, `[]` for an error),
  `aAcc_of_verify`; `JAdaptDeployedData` (per prover: `d : JAdaptRunData` at `aProj s0 A`, `hCenLe : d.εCen ≤ εC`,
  `hJrel` (JRelD at the adaptive families gives `Jrel` at the prover's log), `hExt : Pr[verify ∧ Jrel ∧ ¬ JRelX] ≤ εX`);
  **`jDeployed_runSoundX_A`**: `JRunSoundX` at the deployed protocol, error `εA εC εX`; `εA_le`: with the census at its
  evaluated parts, `εA q ≤ q·2^-100 + 2^-95 + εX q` for every `q`; **`jDeployed_knowledgeSound_A`**:
  `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …) (q·2^-100 + 2^-95 + εX q)`.

Gate sred-g6 (ranged block predicate, after merging the J7 lane's `CtInWR`/`TwinJTR`; see the coordination log):
- `JRunSoundClosure/AdaptRunJR.lean`: `jrun_closed_q100_AR`, `jrun_closed_q100_A` with `cr`, `hcr` replaced by the spans
  `lo`, `hi`, `hrg` and `hcovL` read at `CtInWR.ctInWR … cR lo hi k`, so that `hcovL` is constructible. Same bound.
- `JRunSoundClosure/AdaptDataJR.lean`: `JAdaptRunDataR` (+ `bound`), `JAdaptDeployedDataR`, `jDeployed_runSoundX_AR`,
  **`jDeployed_knowledgeSound_AR`**: the deployed theorems over the ranged data. These are the ones to instantiate
  (they match `TwinJTR.J7FixedStmtVerifyDataTR`); the `cr`/`hcr` versions are kept as gated.

### Exact statement and remaining premises of `jDeployed_knowledgeSound_A` (ranged twin `jDeployed_knowledgeSound_AR`: identical, `JAdaptDeployedDataR`)

```
theorem jDeployed_knowledgeSound_A (E Jrel) (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ (q·fjQ·u + fjC·u) + (q·capLJ·u + (bLJ + 18)·u + q·u))
    (hData : ∀ q A, A.Bounded q → q < 2^100 → JAdaptDeployedData … E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …) (fun q => q·2^-100 + 2^-95 + εX q)
```
Remaining premises, all inside `hData` (per prover, adaptive statement):
1. `d.hCen` with `hCenLe`/`hC`: the census probability at the adaptive families at the census units. This is the
   adaptive census lift (next item). Statement-free census arithmetic is done (`QUnitsJ`).
2. The covers and replay facts of `JAdaptRunData` (the J7 instance lane's `J7FixedStmtVerifyDataT` fields, restated at
   the adaptive run). `Wd` is a named input until the J7 lane defines it.
3. `hJrel`: the bridge from JRelD at the adaptive families to the log-reading `Jrel` (with the census `X` read from the
   log, as the J7 lane's finding asks); a definition at J.
4. `hExt`: the extraction bound `Pr[verify ∧ Jrel ∧ ¬ JRelX] ≤ εX` (ROM log extraction plus `EpOkP` from the opening
   lane, finding 2). `εX` enters the final error additively; the D105 margin under `2^-95` is `1561462294` units.

## Findings (session 3)

7. **The adaptive census lift is mechanical, in three pieces.** The census bound `jcs_census_bound_J7_tight` is
   `jopen_bound` (generic) of a first-rung part and a later-rung part. Both parts are "pointwise implication into an
   event + probability bound on that event":
   - first rung: `jointFirstBad_sub_ev_joint` (pointwise at `G`, ~1300 lines) into `Ev_joint`, bounded by
     `ev_joint_prob_le`. `Ev_joint … Adv PreOC` reads `Adv` and `PreOC` ONLY through `Adv.bind PreOC` (and
     `jfCheckOC = (Adv.bind PreOC).bind jfCheckV`); it reads the public instance only through `tags`, `jointKey`,
     `nttLog`, which `pubAt s` does not change. `ev_joint_prob_le`'s proof (`wideHit_badBind_prob_le`,
     `wideHit_badFirst_prob_le`, the collision, fresh-hit and `XEv` bounds) never uses the type `List (List UInt8)`:
     a copy generic in the prover's output type (`Adv : OC _ _ β`, `PreOC : β → OC _ _ _`) gives the bound at the
     adaptive prover `A` with `PreOC_A : σ × frames → OC`.
   - the pointwise part transfers by freezing: at `G`, with `s := (A.run G).1`, apply the fixed lemma at `(Vs s, s,
     Ics s)`, prover `A.bind (ret ∘ Prod.snd)` and `PreOC_s := fun fs => PreOC_A (s, fs)`. Its `∀ G'` premises
     `hPre_match`, `hPre_w2` hold at every `G'` if the instance states them UNIFORMLY in the statement (for every `s`
     and frames with a `RunTrace` at `s`, `PreOC_A (s, frames)` recovers the trace's data): a deterministic replay of
     the verifier at `s` satisfies this. Then `Ev_joint` at `PreOC_s` and at `PreOC_A` agree at `G` (both are
     `A.bind …` with the same continuation at `A.run G`), which needs one agreement lemma per component of `Ev_joint`
     (`BadBind`/`BadFirst` read `proverLog (A.bind …) P`).
   - later rungs: the same pattern through `hLaterJ_inst` (not yet read in detail).
   Size: about 3 files of 300-500 lines. Nothing here needs Victor.

## Plan after session 3 (done in session 4, items 1-2; superseded below)

1. Adaptive census, step 1: `EvJointA.lean`, `ev_joint_prob_le` generic in the prover's output type (copy of
   `wideHit_badBind_prob_le`, `wideHit_badFirst_prob_le`, `ev_joint_prob_le` with `β`), then the census q-range at
   `jointFirst_tight_le_q100`.
2. Adaptive census, step 2: the freeze bridge for `jointFirstBad_sub_ev_joint` (uniform `hPre_match`/`hPre_w2`) and the
   agreement lemmas for `Ev_joint`; then the later rungs; then `hCen` at the adaptive families from `jopen_bound`.
3. A constructor `JAdaptRunData` from the J7 lane's `J7FixedStmtVerifyDataT` (statement-free fields copied, covers at
   `(A.run G).1`) once the J7 lane defines `Wd`.
4. When the export lands: `JDeployedConstsJ.lean`, its generator and checker, and the fully pinned config.

## Session 4 (proved, gated)

Gate sred-g7, commit `a1a0b71bc` (root imports `7a2872741`): **the adaptive census lift (finding 7)**.
- `JRunSoundClosure/EvJointA.lean`: `Ev_jointM` (`Ev_joint` read through `M = Adv.bind PreOC` only; `ev_joint_iff_M` is
  `Iff.rfl`), `ev_jointM_prob_le` (`ev_joint_prob_le` for a prover of ANY output type, same bound), and the freeze:
  `advF A` (frames only), `replay_bind_congr`/`proverLog_bind_congr` (continuations agreeing at the run's result give
  the same prover log on every prefix of the run's log), `ev_jointM_congr`, **`ev_joint_freeze`**.
- `JRunSoundClosure/CenFirstA.lean`: `xJ` (the census table of `A.bind PreOC`), **`hFirstJ_A`** (joint first rung at a
  prover-chosen statement, `qa·fjQ·u + fjC·u` for `qa < 2^100`), `hlink_A`.
- `JRunSoundClosure/CenLaterA.lean`: **`hLaterJ_A`** (`hLaterJ_inst` at the adaptive run; the probability parts are
  statement-free given uniform `tg`, `nL`; `hF` stated at the adaptive run).
- `JRunSoundClosure/CenA.lean`: **`J7CensusA`** (adaptive twin of the J7 lane's `CenDataJT.J7CensusT`) and
  **`J7CensusA.bound`**: `Pr[RunAcc ∧ ¬ CensusOK]` at the adaptive families, `ev = jcsEv`, `X = xJ … (A.bind PreOC)`,
  is at most `(qa·fjQ·u + fjC·u) + (qa·capLJ·u + (bLJ + 18)·u + qa·u)` for every `qa < 2^100`: exactly the `hC`
  shape of `AdaptDataJR.jDeployed_knowledgeSound_AR`.
- The J7 lane's inputs, kept as named fields in this exact form: `hPreM s`, `hPreW s` are `jointFirstBad_sub_ev_joint`'s
  `hPre_match`, `hPre_w2` at EVERY statement `s` with prover `advF A` and replay `fun fs => PreOC (s, fs)` (`PreOC`
  reads `(statement, frames)`); `hPre_no_trace` at every `(statement, frames)`; `htg`, `hkJ`, `hnL` (tags, joint key,
  NTT size uniform in the statement; expected `rfl` at `cfg.pubAt`); `hEv` at every statement; later-rung counts in the
  q100 form `nVCen + 1 ≤ 2^63`, `TV ≤ qa + 2^63`, `qaLater ≤ qa`; `XoCen` of probability `0`.

Gate sred-g8 (see the coordination log for the commit):
- `JRunSoundClosure/FoldXJ.lean` (item 3, arithmetic): **`εA_fold`**: if `εX q ≤ q·xQ·u + xC·u` for `q < 2^100` with
  `totQ + 4 + xQ ≤ 2^28` and `totC + xC ≤ 2^33`, then `εA εC εX q ≤ q·2^-100 + 2^-95` for every `q`. Margins at J:
  `xQ ≤ 225010284` units per query, `xC ≤ 1561462294` units. `sqDig_le_units`: `k·q²/|Dig| ≤ q·k·u` for `q < 2^100`
  (a collision term costs `k` per-query units, no constant); `fx_fold_coll`. **`jDeployed_knowledgeSound_AR_d105`**:
  `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …)` at EXACTLY `q·2^-100 + 2^-95`.
- `JRunSoundClosure/JrelLogJ.lean` (item 2): `xLog` (the census table read from the prover's log, output and `G`),
  `xJ_bind_eq_xLog`, `JrelJ` (JRelD at the statement and frames, `X` from the log), **`jrelD_to_jrelJ`** and
  **`hJrel_deployed`** (the `hJrel` field's form at `aProj s0 A`, with `Jrel log so rc G := JrelJ … log
  (stmtFrames s0 (so, rc)) G`).

## Findings (session 4)

8. **`hJrel` constrains how `JAdaptRunDataR` is built.** `Jrel` is fixed before the prover, so `K'`, `U`, `ev`, `b4`,
   `InSat`, `OutSat`, `π`, `ix` must be the same values for every prover (they are per-prover fields today). Not a
   blocker: build each prover's data as a literal with those fixed values (`ev := jcsEv`, `X := xJ … (A.bind PreOC)`),
   then `hJrel` is `hJrel_deployed`. A constructor `JAdaptRunDataR` from `J7CensusA` + the J7 run data is the next
   step.
9. **`hExt` is not started; εX is not yet evaluated at J.** It needs (a) the extractor `E` from the log (planes from
   `xLog`, `tokW`/`epW` from the IN-C extraction), (b) `InSat`/`OutSat`/`bi` chosen so that `JRelD`'s conjuncts are
   `JRelX`'s (`InSat R.inp e.tokW (e.planes 0)`, `BlockOn R.blks[k].pub`, `OutOkP` with the verdict), and (c) `EpOkP`
   from the opening lane (`Stages.OpenEv.JcsOpenBndIn`): its error is εX. `FoldXJ` shows any εX within
   `q·225010284·u + 1561462294·u` keeps the final error at exactly `q·2^-100 + 2^-95`; a `k·q²/|Dig|` term fits for
   every `k ≤ 225010284`. Whether the opening lane's term fits is open until it is evaluated (no FOR VICTOR yet).
10. Item 4 (the final theorem with only public facts, J7 bundle fields and `tablesOk`) waits on 8's constructor and 9.

## Plan for the next session

1. `hExt` (finding 9): read `Stages/OpenEv.lean` (`JcsOpenBndIn`) and `JExtractX.JRelX`; define `E` from the log; prove
   `Pr[verify ∧ JrelJ ∧ ¬ JRelX] ≤ εX` with εX the opening term; evaluate εX at J into `xQ`, `xC` and apply `εA_fold`.
   If εX exceeds the margins: STOP, FOR VICTOR.
2. Constructor (finding 8): `JAdaptDeployedDataR` from `J7CensusA` (census, `hCenLe` from `J7CensusA.bound`), the J7
   run data (`TwinJTR.J7FixedStmtVerifyDataTR` restated at the adaptive run), `hJrel_deployed`, and `hExt`.
3. Item 4: the final deployed theorem with premises = public facts + J7 bundle fields + `tablesOk`.
4. Merge `claude/seal-j7` when it lands `hPre_match`/`hPre_w2` in the uniform form (`J7CensusA.hPreM`, `hPreW`).

## Session 5

Merged the main line (nothing new) and `claude/seal-j7` (`WdRunJ`, `WdStgJ`, `WdTwJ`, `WdAsmJ`; clean).

### Finding 11: `hExt` cannot be met at `jDeployedShieldProtocol` (the input opening is the all-columns one)

- `JRelX`'s last conjunct `EpOkP` is `P.opensIn G s (canonWord ∘ e.epW) e.r`. At `jDeployedShieldProtocol`
  (`WireVerifyHEndpointBridge.lean:239`) that is `ZK60.Exec.opensIn (shdP_cin …)`, i.e. `PlaneCommit.Opens`
  (`BindingW16.lean:116`): the value is admissible and ALL `N = 2^11 = 2,048` columns of the input tree verify against
  `s.inRoot`. The verifier checks `256` of them (`epTokenCommit`: `2^8` message columns, rate 1/8; D77a, L48).
- **Attack [ARGUMENT, not proved in Lean].** Run the honest prover, but put in the input tree, at one column `j*`,
  the leaf of a changed column. Every check reads only the sampled columns and the row combination, so the receipt is
  accepted whenever `j*` is not sampled: probability `1792/2048 = 0.875` (`(2047/2048)^256 = 0.8825` if indices can
  repeat). On acceptance no `(x, r)` opens fully: the other `2,047` columns fix every row polynomial (degree
  `< n + Q = 512`), so column `j*` of any admissible encoding is the honest one, and its leaf matches only through a
  hash collision (at most about `q²/2^256`). Every other part of the run is honest, so `Jrel` holds.
- So `Pr[verify ∧ Jrel ∧ ¬ JRelX] ≥ 0.875 - q²·2^-256`. `FoldXJ` allows at most
  `q·225,010,284·2^-128 + 1,561,462,294·2^-128 ≈ q·2^-100.25 + 2^-97.46`: it does not fit for any `q < 2^99`.
- Consequence: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …)` at `q·2^-100 + 2^-95` is false (the
  attack defeats every extractor). The `hData` of `jDeployed_knowledgeSound_AR`, `…_AR_d105` and the `hExt` field of
  `JAdaptDeployedData(R)` cannot all be met. This is L24-1 again (D75 (1)), at J.
- D77 (1) already ruled the remedy for the classify run's input commitment: it opens when all but at most `e` columns
  verify, `e` the unique-decoding radius at its largest value; at this commitment `e = 768` (D77a, L48:
  `2·768 + 256 + 256 = 2,048`; `769` fails).

Options:
1. **(Recommended; what D77 (1) rules)** State J's knowledge soundness at `JDeployedU.jDeployedShieldProtocolU`:
   `jDeployedShieldProtocol` with `opensIn := OpensU … 768`. The verifier, prover, statement, receipt and output
   opening are the same terms (`rfl`); a full opening is still an opening (`jDeployedU_opensIn_of`), so completeness
   is unaffected. Gated this session, with the deployed theorems restated at it. No code change.
2. Keep the all-columns opening: J's knowledge soundness cannot be proved.

**FOR VICTOR (decision needed):** confirm that D77 (1) applies to J's deployed instance, so that J's production
`KnowledgeSound` statement is at `jDeployedShieldProtocolU` (radius-768 input opening). The seal lanes continue on
option 1 in the meantime; nothing is lost if option 2 is chosen, since the old instance is untouched.

### Finding 12: IN-C's and OUT-C's relations cannot be fixed values at J (amends finding 8)

Finding 8 listed `InSat`, `OutSat` among the values fixed before the prover. At J they read per-prover data:
`Stages.jcsInRel` reads J's census table (`xJ … ((aProj s0 A).bind PreOC)`) and the endpoint's token words, and
`jcsOutRel` reads the prover's verdict. They are read from the log instead, as `X` already is (`JrelLogLJ`).

### Proved (gated)

- `JRunSoundClosure/JrelLogLJ.lean`: `JrelJL` (`JrelJ` with `InSatL log o`, `OutSatL log o`), **`hJrel_deployedL`**
  (the `hJrel` bridge with per-prover stage relations), at J `jInSatL`, `jOutSatL`, `xJ_aProj_eq`, **`jInSat_toL`**
  (given the per-prover token words are the log-read ones at `G`), **`jOutSat_toL`**.
- `JPrivacy/JDeployedU.lean`: **`jDeployedShieldProtocolU`**, `jDeployedU_verify`/`_prove`/`_ypub`/`_opensOut`
  (`rfl`), `jDeployedU_opensIn_some`, `jDeployedU_opensIn_of`, `jDeployedU_knowledgeSound_of_runSoundX`,
  `JAdaptDeployedDataRU`, `jDeployed_runSoundX_ARU`, **`jDeployed_knowledgeSound_ARU_d105`**
  (`KnowledgeSound` at the new instance at exactly `q·2^-100 + 2^-95`).

## Plan for the next session

1. `hExt` at `jDeployedShieldProtocolU` (if Victor confirms option 1): the extractor reads the input opening from the
   prover's log (decode on the columns that open, the `CloseIn` set of `epxOps … log s`), the token words are the
   decoded ones (`tokL`, the same function as IN-C's `tokX`), and the planes are chosen classically among those that
   satisfy the classifier's relation at those tokens and the statement's verdict (J's planes witness existence under
   `JrelJL`). Then `EpOkP` at radius `768` follows from `CloseIn` on the prover's log and the log being true of `G`;
   the deterministic bridges needed: blocks at `R.blks[k].pub` (`(bi k).Pb`), the carrier/block position maps
   (`Stages.jcsPlane_agree`), `ypub (some s) = s.verdict`. εX is the far case `Pr[accept ∧ ¬ CloseIn]`
   (`closeIn_comb_prob`: `N/|Fp2|`, about `2^11` units per query), which fits `xQ`.
2. The per-prover data constructor (finding 8 with finding 12): `JAdaptRunDataR` as a literal at the fixed `K`, `U`,
   `ev := jcsEv`, `b4`, `π`, `ix`, with `InSat := fun G => jcsInRel … tokA (xJ …) G`, `OutSat` at the prover's verdict,
   `hCen` from `J7CensusA.bound` (`hPreM`/`hPreW` named), `hJrel` from `hJrel_deployedL` + `jInSat_toL`/`jOutSat_toL`.
3. The final theorem (item 3) at `jDeployedShieldProtocolU` once 1 and 2 are in.

### Session 5, part 2: the log-replay block prover (coordinator ruling, option (a), on the J7 lane's `b4.A` finding)

`JRunSoundClosure/JrelLogBJ.lean` (gate sred-g10):
- `b4` splits into `b4F` (fixed before the prover; its `A` is overwritten), `V` (the verifier replay at the statement
  and frames, so `A.bind V` is `AsmInst.runP A V`) and `fOut k` (the block's output map), all fixed before the prover.
- **`b4Prv b4F V fOut A`** (the bundle's, per prover): block prover `(A.bind V).bind (ret ∘ fOut k)`;
  **`b4Prv_run`**, **`b4Prv_log`** are the covers' `hrun`, `hlog`.
- **`b4Log b4F V fOut log o G`** (`Jrel`'s, per run): block prover `jLogReplay` of `log ++ ((V o).runLog G).2`
  returning `fOut k ((V o).run G)`; **`b4Log_runLog`**: at the prover's log and output it has `b4Prv`'s run and log
  at `G`.
- `bcu_brt_congr`, **`jrelD_congrA`**: `JRelD` reads a block prover only through its run and log at `G`.
- **`JrelJB`** (`JrelJL` at `jb4Base (b4Log …)`), **`hJrel_deployedB`**: the `hJrel` bridge from the bundle's
  `jb4Base (b4Prv b4F V fOut (aProj s0 A))`.
- The shape was posted to the coordination log for the J7 lane before the gate.

`InSat`, `OutSat` stay fixed before the prover in the log-read form of finding 12 (`InSatL`, `OutSatL`).

### Session 5, part 3

Coordinator rulings: finding 11 is ruled under D77 (1) / D77a (not for Victor): `jDeployedShieldProtocolU` is J's
production target. Finding 12 accepted. A second instance had briefly put `BlkReplayJ.lean` in this worktree during
sred-g10 (1340 modules); sred-g11 on the committed head `3f66e7b11` is clean: PASSED, 1339 modules, 525 witnesses,
output SHA-256 `795ea0f91b3325fdf871cfd3329113bce366e4a917de80f5342eb7b607cc3a8d`.

`JPrivacy/JDeployedUX.lean` (gate sred-g12): the extraction term in its three-part form, `εX q ≤ q·a·u + (q+1)·b·u +
k·q²/|Dig|` (CloseIn far case per query, extraction failure, collisions); `εX_units_J` folds it to
`q·(a+b+k)·u + b·u`; **`jDeployed_knowledgeSound_ARU_d105X`**: `KnowledgeSound` at `jDeployedShieldProtocolU` at
exactly `q·2^-100 + 2^-95` when `a + b + k ≤ 225,010,284` and `b ≤ 1,561,462,294`. At the estimated J numbers
`a = 8193` (`XTest.εA_ep ≤ 2^-115 = 2^13 u` plus `εB_ep ≤ 2^-126`), `b = 1,310,720` (EvXC), the collision weight may
be up to `k = 223,691,371` (`fxXJ_fits`; `fxXJ_over` one more fails). The three parts are NOT yet proved at J's run.

## Plan for the next session (replaces the session-5 plan)

1. `hExt` at `jDeployedShieldProtocolU` in the three-part form, at J's run:
   - the far case `Pr[accept ∧ ¬ CloseIn] ≤ q·a·u`: `BindingUTest.openX_chain_pos` at J's IN-C endpoint chain (it is
     used only at the L48 verifier today); agree the exact `CloseIn → …` form of the J7 stage covers with the J7 lane
     (their `hcl : ∀ G, CloseIn …` is unsatisfiable and is being restated per oracle);
   - the deterministic link: `PlaneCommit.opensU_of_closeIn` (`BindingUDecode.lean:258`) with `hdata` from IN-C's
     input check (`posPlane_eq_of_zero`); the extractor `E` decodes `decodeIn` on the prover's log, the planes are
     chosen classically, witnessed by J's planes under `JrelJB`;
   - the extraction failure `EvXC` (`(q+1)·b·u`) and the collisions; blocks pinned at `R.blks[k].pub`, the
     position maps (`Stages.jcsPlane_agree`), `ypub (some s) = s.verdict`.
   Keep statements generic in the leaf hash (D109, J v2: leaf `H(salt ‖ column)`).
2. The per-prover data constructor `JAdaptDeployedDataRU` (finding 8 with 12 and the log-replay `b4Prv`/`b4Log`):
   `hJrel` from `hJrel_deployedB` + `jInSat_toL` / `jOutSat_toL`, `hCen` from `J7CensusA.bound`.
3. The final theorem at `jDeployedShieldProtocolU` (from `jDeployed_knowledgeSound_ARU_d105X`) with premises: public
   facts, the J7 bundle fields, `tablesOk`.

## Session 7

Merged the main line (`d1f80e878`: D108 audit, D109 brief) and `claude/seal-j7` (`WdJ`, clean) at `10ee9945c`. The J7
lane has not yet posted its restated per-oracle `CloseIn` term; its covers (`AsmJF`, `KnowJF`, `CBOpen`, `OpenEv`) all
use ONE term, which this session takes as the target: `CloseIn (range (encLin C.pts C.form)) 768 (exX ops) (exU ops)`
with `C := shdP_cin Hdr tag`, `ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2^11) log s` (the checked
extractor at the statement's input root), `log` the relevant prover's log.

### Proved (gated, sred-g13): item 1 (b), the deterministic link

`JPrivacy/JEpLinkU.lean`:
- **`epOkU_link`** (generic in the commitment, hence in its leaf encoding, D109): extracted openings verifying against the
  statement's root with canonical columns, `CloseIn`, and the decoded data rows vanishing off the token positions give
  `C.OpensU … e` to the decoded words (read canonically) with the built opening data (`epWOf`, `epROf`).
- At J: `jOps` (= the J7 term's `ops`), `jMk` (`epxMk` at `shdP_cin`), `jEpW`, `jEpR`, `jClose` (the J7 term), `jZero`;
  **`jEpOpens_of_closeIn`** (`opensIn` of `jDeployedShieldProtocolU` at `some s`, radius `768`), **`jEpOkP_of_closeIn`**
  (`JRelX`'s `EpOkP` for any extraction with `epW = jEpW …`, `r = jEpR …`), `jEpOkP_runLog` (at a prover's own log).
  `hops`/`hcan` are discharged by `RunEpXExt.epxAt_opens` / `ex_hcan`; nothing about the far case is assumed.
- Lean note: stating the J conclusion with the decoded-word lambda written out at J's types hit "maximum recursion
  depth" in `isDefEq` (same term up to implicit `Fin C.n` vs `Fin (2^8)` arguments); routing both sides through the
  generic `epWOf`/`epROf` fixes it. Use `jEpW`/`jEpR`, never the expanded lambda.

### Finding 13: a fourth event, the endpoint's zero padding (`jZero`), is not in the three-part εX

`EpOkP` needs `jZero` (the decoded data row is `0` at the `128` positions past the tokens; `shdP_stgInLay`: `128`
tokens, `256` words). J's IN-C relation `Stages.jcsInRel` is `InSat` on the `128` token words only, so `JrelJB` does not
give it. W16R2 charges it to a stage doom cover (`RunStgShieldInZero.ssh_dzero_word`, `shdU1_inst_hdzero`: a nonzero
word past the tokens makes IN-C's endpoint claim at that word false, so a stage kind is doomed and alive). Options:
(1, recommended) port `shdU1_inst_hdzero` to J's IN-C one-part profile (`StageOpen.ProfI`), adding its kind's
first-doom term to εX (expected inside the existing margin: W16R2's kinds are `u126` terms, a few `2^20` units at most);
(2) ask the J7 lane to add the zero-padding words to `jcsInRel` (changes their covers). Not FOR VICTOR: it is a missing
term, not a ruling.

### Plan for item 1 (a), (c) at J (all machinery exists and is generic in the profile `pf` and reader `rd`)

At IN-C's stage prover `A0 := jcProver Adv (jcRep … 0)` (the J7 opening lane's `StageOpen` setting, one-part profile
`ProfI.jsoPfI`, reader `jsoRdI`), port W16R2's `shdU1_inst_hX` (`RunStgShieldU1Run.lean:1493`):
1. (c) `JsoEvXCE`: `XI.JsoEvXE` with `EvXC` (`RunEpXExt`, checked extractor) for `EvXM`; bound
   `extract_fail_xc_u126`: `(q+1)·(2^16+2^18)/2^126`; outside it `RhXOkC` and (by `evXC_of_xm`) `RhXOkM` for IN-C's
   endpoint opening (twin `RepI.jsoRepI`, as `XI.jso_xokEI`).
2. `RhOpWC` = `AliveI.jso_inc_opX`'s `RhOpWM` with step 1's `RhXOkC`; `ex_xB_alive` (test second half alive with
   `exUx`/`exXx`); `rtTr_winX` at part `0`; `epxH_at_root` (root read at header position `1` under `abRdIn`,
   `StageOpen.BndI.jso_hdr_abs1`); `xlink_of_read` + `xRun_cover` on `rtRC2 … jsoPfI jsoRdI`: `¬ jClose` ⇒ `xRunA` or
   `xRunB` fires; `FirstKind.prob_le` with `xRunA_lin`/`xRunB_lin` (`εA_ep110`, `εB_ep`): `u126 q 2^16 + u126 q 1`.
3. The far case at A0: `Pr[IN-C accepts ∧ ¬ jClose (jOps … (A0.runLog G).2 s)] ≤ u126 q (2^16+2^18) + u126 q (2^16+1)`.
   Then lift to the adaptive prover (`aProj s0 A`) as `CenA` did, and to the prover's own log (the J7 lane's
   `RunPv.jcsp_close_ext`: `CloseIn` at the common log holds at every extension).

Numbers (`u = 2^-128`; `u126 q c = (q+1)·4c·u`): every term is in the `(q+1)` form, so `a = 0` and
`b = 4·(2^16+1) + 4·(2^16+2^18) = 262,148 + 1,310,720 = 1,572,868`. Then the collision weight may be up to
`k = 225,010,284 − 1,572,868 = 223,437,416` (less finding 13's term), and `b ≤ 1,561,462,294`. The fold fits; no
FOR VICTOR on the numbers. (Session 5's estimate `a = 8,193` used `εA_ep ≤ 2^-115`; the kinds lemmas use `εA_ep110`,
`2^-110`, and charge `(q+1)`.)

## Plan for the next session (replaces the session-5 part 3 plan)

1. Item 1 (c) then (a) at A0 as above (two modules, `StageOpen`-style, about 300 lines each), then finding 13's port.
2. The extractor `E` from the log: `epW = tokW = jEpW … (jOps … log s)`, `r = jEpR …`, planes chosen classically
   (witnessed by J's planes under `JrelJB`); (e) blocks at `R.blks[k].pub` from `(bi k).Pb`.
3. `JAdaptDeployedDataRU` constructor and the final theorem from `jDeployed_knowledgeSound_ARU_d105X` with
   `a = 0`, `b = 1,572,868` (+ finding 13's), `k` the collision weight.

## Session 8

Merged `claude/seal-j7` (`TwOkJ`, `HdisJ`, `ChgPotJ`; clean) at `e2de3822b`; the main line had nothing new.

### Proved (gated): items (c) and (a), the far case

Gate sred-g14, commit `98db74858` (files under `JRunSoundClosure/`):
- `FarXCJ.lean` (item (c)): **`JfxEvXC`** (`EvXC` at `XI.JsoEvXE`'s parameters, the checked extraction too),
  `jfx_evXC_of_xe`, **`jfx_xfail_u126`** (`≤ u126 q (2^16 + 2^18)`), **`jfx_xokC`** (`RhXOkC` outside it),
  `jfx_xokM`; at the twin `jfx_xfailI_u126`, **`jfx_xokCI`**, `jfx_xokMI` (on IN-C's stage prover's log).
- `FarOpWCJ.lean`: **`jfx_inc_opXC`**, `AliveI.jso_inc_opX` with the `RhOpWM` witness exposed, giving `RhOpWC`
  (`jso_inc_opX` only gives `Nonempty`, so the checked fact could not be attached to its opening).
- `FarCovJ.lean` (item (a)): `jfxT` (`ebT` at the profile's part `0`), kinds **`jfxKA`**, **`jfxKB`** (`xRunA`, `xRunB` on
  `rtRC2` of `jsoPfI`/`jsoRdI`), **`jfxKA_u126`** (`u126 q (2^16 + 2^17)`), **`jfxKB_u126`** (`u126 q (1 + 2^17)`),
  **`jfx_far_cover`** (W16R2's `shdU1_inst_hX` on J: not `CloseIn` at `epxOps … 11 6` at the statement ⇒ `KA` or `KB`).
- `FarBndJ.lean`: **`jfxFarEv`** (`RunAcc ∧ ¬ CloseIn`, the `CloseIn` body written exactly as the J7 lane's
  `StgClJ.CloseInJ` / `OpenEv.jcsOpenEvIn`), `jfxEpsFar`, `jfxEpsFar_eq` (`= u126 q 655,361`), **`jfx_far_bndIH`**:
  `Pr[jfxFarEv] ≤ u126 q 655,361` at IN-C's stage prover `jcProver Adv (jcRep … 0)`, H-tower setting of `jso_bndIH`.
  Premises: `jso_bndIH`'s that it reads (`hcanT`, `hcanXT` both discharged by the J7 lane), plus `hK` and
  `hnC : I.nIn + 6 ≤ 2^61`.

Gate sred-g15 (see the coordination log for the commits): `FoldGenJ.lean`: `u126_units`, **`foldGen`** (the fold
generic in the run's constants `rQ`, `rC`, for the J7 lane's generic-budget chain, finding 16), **`foldGenX`** (three-part
`εX`), **`jfxEpsFar_units`** (`= (q + 1)·2,621,444·2^-128`), `margins_J16`, `margins_J16_far`, `margins_J16_over`; root
imports of the five modules.

### Numbers (proved where marked)

`u = 2^-128`. Far case (proved, `jfxEpsFar_units`): `a_far = 0`, `b_far = 2,621,444` (session 7's estimate `1,572,868`
omitted the kinds' two collision terms, `2^17` each in `u126`). At the J7 lane's corrected run constant
`rC = 7,034,763,766` (finding 16) and `rQ = 43,425,172`: constant margin `b ≤ 1,555,170,826`, per-query
`a + b + k ≤ 225,010,284`; with `b = b_far` the collision weight may be up to `k = 222,388,840` (`margins_J16_far`), less
the zero event's cost. The far case is bounded at IN-C's stage prover with query budget `q`; the lift to the adaptive
prover is the next step (as `CenA`; the twin and the stage prover read the adaptive prover's frames).

### Finding 14: the zero-padding event cannot be ported on the opening lane's one-part profile as it stands

W16R2's `shdU1_inst_hdzero` makes a nonzero padding word doom a stage SUMCHECK kind of `rtKoW` (`ssh_hdzW_coreU`:
`StgDoomAtV`, the stage's define-draw sub-protocol or its LogUp sub-protocol false at its window). On J's one-part
profile the kinds data `ProfI.jsoDI` has NO slot, round or LogUp data (`jsoPsI`: those lists empty, "the stage lane's"),
so there is no kind to doom. Two routes:
1. (recommended) **J-native**: prove the J analogue of `ssh_hdzW_gen` at J's IN-C stage reader (`Stages.RunEp`'s
   `endpointClaim` on the endpoint matrix `epxOps`): a nonzero word past the tokens refutes the stage relation's
   endpoint claim, so J's stage doom holds; then `WinCvStL`'s split puts the event in IN-C's slots+define window
   (`EvStSDJ`) or LogUp window (`EvStLkJ`), and the cost is those two windows' terms (a single-window instance of the
   `RunFS` engine, `badF_prob_le`). The LogUp window is the one finding 16 recounted (15 rounds at `2^19`).
2. Fill J's IN-C stage kinds data at the one-part profile (`RkD.ValidW` for IN-C at J): a port of W16R2's
   `shdU1_RkD_inst` part for one stage, much larger.
The cost is not evaluated yet, so no FOR VICTOR on the numbers. A `(q + 1)`-form window term of a few `2^23` units would
fit both margins.

## Plan for the next session

1. Zero event, route 1 above: the hdzW analogue at J's IN-C reader, the window split, the two windows' bounds; evaluate
   the cost against `margins_J16_far`. STOP and report FOR VICTOR if it does not fit.
2. Lift `jfx_far_bndIH` to the adaptive prover (`aProj s0 A`, as `CenA` did) and to the prover's own log
   (`RunPv.jcsp_close_ext`); check `jfxFarEv`'s `CloseIn` against `StgClJ.CloseInJ` by `Iff.rfl` once the J7 lane commits
   it.
3. Items (d), (e), the extractor `E`, `JAdaptDeployedDataRU`, the final theorem over the J7 lane's generic-budget chain
   with `foldGenX`.

## Session 9

Merged `claude/seal-j7` up to its gated root import `3b212a0b2` (`StgClJ`, gate sj7-g19) at `881efebfb`; the main line had
nothing new. The later J7 commit `2ecf41e6c` (`RbudJ`) was not announced as gated and is not merged.

### Proved (gate sred-g16; files under `JRunSoundClosure/`)

- `FarClJ.lean` (item 1): **`jfxFarEv_iff`** (`Iff.rfl`) and `jfxFarEv_eq` (`rfl`): the far case's `CloseIn` body is exactly
  `StgClJ.CloseInJ … (A.runLog G).2`, so `jfx_far_bndIH` is `Pr[RunAcc ∧ ¬ CloseInJ] ≤ u126 q 655,361` at IN-C's stage prover.
- `ZeroDoomJ.lean` (item 3, step 1, the ruling's step 1): **`jz_hdzW_gen`** (`ssh_hdzW_gen` at J's IO semantics
  `jCsIOI U jcsEv xJ pos epX`, `hIO0` from `Stages.InC.jcsi_ioDeg`), **`jz_hdzW_ops`** (at `XI := epUxV`, the commitment
  given as `epTokenCommit`), `jz_hroot_hdr`, `jz_hroot` (the run's header shows the input root at position `1`),
  **`jz_doom_run`**: on a trace of J's accepted run, a decoded input word at `(k, i)` that is not a token position and is
  non-zero, read at `epxOps … 11 6 (Lg G) s` (exactly `JEpLinkU.jZero`'s term), gives IN-C's reading AND IN-C's doom, in
  `RunEp.jcsr_inc_doom_run_cl`'s conclusion form. No `CloseIn` premise.
- `ZeroCovJ.lean` (the ruling's step 2): **`jzInUCover`** (`WinCvStU.stInUCover` with the zero doom; the rest of its case
  split is unchanged) and **`jzInSCover`** (with `WinCvStL.evStU_split`): the zero event at a window prover lands in
  IN-C's `EvStSDJ` (start `s1`), `EvStLkJ` (start `s2`), or IN-C's opening failure `StInOpenFail` at the window log.
- `ZeroCostJ.lean` (the ruling's step 4, arithmetic): cost model `jzCostA = capS .inSd + capS .inLk = 524,298` per query,
  `jzCostB = budS .inSd + 15·capS .inLk + 4·4,259,841 = 25,952,275` in the `(q + 1)` form (the two windows' verifier
  charges, the LogUp window's 15 rounds per finding 16, the opening term of `StageOpen.BndIH`); **`margins_J16_zero`**: with
  the far case, `FoldGenJ.foldGenX`'s margins hold for collision weight up to `k = 195,912,267` (`margins_J16_zero_over`:
  one more fails). The zero event fits; no FOR VICTOR on the numbers.

Lean note: stating the zero word through `fun j => epxAt … j.val` with the ops passed as that lambda made the KERNEL
time out (32 GiB, `(kernel) deterministic timeout` under a heartbeat cap). Stating it at `epxOps (Hdr := Hdr) … (N := 2^11)`
with `shdP_cin Hdr tag` (as W16R2's `OpsU`/`CinU`) checks in seconds.

### Numbers at J (u = 2^-128)

Far case (proved): `a = 0`, `b = 2,621,444`. Zero event (cost model, bound not yet proved): `a = 524,298`, `b = 25,952,275`,
plus four hash-collision terms (two `collBound` per single-window `run_chain_sound` instance). Totals:
`a = 524,298`, `b = 28,573,719`; per query `a + b + k ≤ 225,010,284` leaves `k ≤ 195,912,267`; constant
`7,034,763,766 + 28,573,719 = 7,063,337,485 ≤ 2^33`. Caveat: the slots + define window's verifier charge is assumed
`≤ budS .inSd = 2^20` (the J7 lane's open `ndS` fact, finding 16).

### Finding 15: the zero event's opening-failure branch needs the census at the window log

`jzInSCover`'s third branch `StInOpenFail` (`¬ (JcsOpenInOk ∧ StgTrueAtC)`) is bounded by `StageOpen.BndIH`'s
`Pr[jcsOpenEvIn] ≤ u126 q 4,259,841` only together with J's census at the window log (`CBOpen.cbIn_trueAtC` turns the
opening facts plus the census into `StgTrueAtC`). So the event to bound is `RunAcc ∧ CensusOK (window log) ∧ ¬ jZero`,
not `RunAcc ∧ ¬ jZero`; the census conjunct is available because the final relation is split as
`Pr[acc ∧ ¬ Rel] ≤ Pr[acc ∧ ¬ (census-part of Rel)] + Pr[acc ∧ census ∧ CloseIn ∧ ¬ jZero] + …`. Not FOR VICTOR.

## Plan for the next session (replaces the session-8 plan)

1. Zero event, the probability bound: two single-window instances of `RunFS.run_chain_sound` at IN-C's stage prover
   (forest `forestJ`, steps `stepsF`, windows `WinStL.stSDWd` and `stLkWd`, round/stab/cov from `stSDPlug_*` /
   `stLkPlug_*`, `Rbr` from `WinStR`), plus `jso_bndIH`'s opening bound with the census (finding 15); prove
   `Pr[RunAcc ∧ Cen ∧ ¬ jZero] ≤ q·jzCostA·u + (q + 1)·jzCostB·u + collisions`, replacing the cost model by the proved bound.
2. Lift the far case and the zero event from IN-C's stage prover to the adaptive prover and its own log (as `CenA`; the
   J7 lane's `RunPv.jcsp_close_ext` for `CloseIn` on log extensions).
3. Items (d), (e), the extractor `E`, `JAdaptDeployedDataRU`, the final theorem over the J7 lane's generic-budget chain
   with `foldGenX` at `a = 524,298`, `b = 28,573,719`, `k` the collision weight.

## Session 10

Merged `claude/seal-j7` up to `894ce1da0` (`RbudJ`, gate sj7-g20; `ConstJB` … `TwinJTB`, gate sj7-g21) at `596346a32`
(clean); the main line had nothing new.

### Proved (gate sred-g17 PASSED, 550 witnesses, output SHA-256 `f9938389db86931146e1cd74b0f40a72970b9210d096c801100c445e93f27322`;
commit `bec936d59`, root imports `e0e1839f4` (root builds); files under `JRunSoundClosure/`)

- `ZeroClJ.lean` (item 1): **`ZeroInJ`** (the decoded input data row is `0` off the token positions, read on a LOG at the
  statement's input root; `JEpLinkU.jZero` at `jOps … lg s`), `zeroInJ_ret`, `zeroInJ_word`; **`cbInSd_coverZ`** (the J7
  lane's `StgClJ.cbInSd_coverC` shape, premises, window and side event `CbInX`, with the refused stage relation replaced
  by `¬ ZeroInJ` at the window log; proof by `ZeroCovJ.jzInSCover`, the LogUp branch excluded by the cover's own
  `¬ EvStLkJ`); **`hcInSd_clZ`** (the two covers are the bundle's `hcInSd` at `InSatZ G := (I G ∧ Z G) ∨ ¬ Cl G`);
  `relZ_cl`, **`jrelD_clZ`**.
- `OwnLogJ.lean` (item 2, the own log): `findPre_bind_append`, `NoMQ`, **`ebOpenX_append`** (the checked opening ignores
  appended queries that are no node, leaf or column query), `cutAt_append_none`, **`epxAt_append_key`** (the checked
  extractor ignores an appended log whose queries carry a key `KeySep`-separated from the tag), `jOpsOC_keys`,
  `jcNewOC_keys`, **`jcPreR_keys`** (every query of the common replay carries the run key), **`jcLg4_epxOps`**,
  **`own_epxOps`**, **`own_closeInJ`**, **`own_zeroInJ`**: at every log `jcLg4 G ++ Rx` (every block prover's log,
  `RunPv.jcsp_log`), the extractor, `CloseInJ` and `ZeroInJ` are the ones at the ADVERSARY'S OWN log. Premises:
  `KeySep tag key` (decided at J: `KeySepJ.keySep_J`), `143 ≤ L`.
- `SplitJTZ.lean`: **`jDeployed_closed_JTZ_le`**: with the bundle `TwinJTB.J7FixedStmtVerifyDataTB` at `d`,
  `d.InSat = fun G => (I G ∧ Z G) ∨ ¬ Cl G` and the far case bounded by `b`,
  `Pr[verify accepts ∧ ¬ (JRelD at I ∧ Z ∧ Cl)] ≤ εJB 3909225842 qa + b`.

### Finding 17: the zero event costs nothing (supersedes the session-9 cost model)

`jzInSCover` lands the zero event in exactly the three events of the J7 lane's IN-C slots + define cover (`EvStSDJ`,
`EvStLkJ`, the opening failure `CbInX`, census included as finding 15 asks). The bundle's stage relation `d.InSat` is the
reduction lane's choice (J7 record, session 7: "the reduction lane instantiates `d.InSat` at `InSat'`"), so taking it as
`(InSat ∧ ZeroInJ) ∨ ¬ CloseInJ` keeps every window, event and side event of the 187-window chain: no window instance
of its own, no `run_chain_sound` instance, no new collision term. The brief's route (two single-window instances,
`a = 524,298`, `b = 25,952,275`) is therefore not needed; `ZeroCostJ` stays gated as an upper estimate. The `NdI` caveat
no longer applies to the zero event (it applied to the J7 chain's own `hRbud`, which the J7 lane closed at gate
sj7-g22, `2f9045847`: `NdJ`, `NdI = 267`, `NdO = 666`).

**For the J7 lane (interface):** build the bundle's `hcInSd` with `ZeroClJ.hcInSd_clZ` from `StgClJ.cbInSd_coverC` and
`ZeroClJ.cbInSd_coverZ` (same premises; `CloseInJ` and `ZeroInJ` at the same window log), at
`d.InSat := fun G => (InSat G ∧ ZeroInJ … (wlog G)) ∨ ¬ CloseInJ … (wlog G)`.

### Numbers (u = 2^-128)

`a = 0`, `b = 2,621,444` (far case only), collision weight up to `k = 222,388,840`: `FoldGenJ.margins_J16_far` (proved,
sred-g15) is the check of the final numbers against the margins, subject to finding 18.

### Finding 18 (open evaluation, possibly FOR VICTOR): the far case's constant at the adaptive prover

`FarBndJ.jfx_far_bndIH` is stated at IN-C's stage prover with query budget `q ≥ qa + 3 + |hdr| + inLen` (the replay's
queries count). In the `(q + 1)·2,621,444·u` form that puts `(3 + |hdr| + inLen)·2,621,444` units in the constant; the
constant margin left after `b_far` (`1,552,549,382`) allows `3 + |hdr| + inLen ≤ 592`. IN-C's operation count at J is a
profile numeric not yet evaluated (`(jIncPart p).len`; `CBStg.cbIn_hok` caps its squeezes at `822`, so it may exceed
`592`). If it does: charge the far kinds `jfxKA`/`jfxKB` only on the queries that can hit them (to check: the
adversary's queries and the replay's endpoint-test squeezes), or it is FOR VICTOR (the constant would pass `2^-95`).

## Plan for the next session (replaces the session-9 plan)

1. The far case at the adversary's own log: `jfx_far_bndIH`'s event at `CloseInJ` of the stage prover's log, moved by
   `RunPv.jcsp_log` and `OwnLogJ.own_closeInJ` to the own log; evaluate `|hdr| + inLen` at J (finding 18) and refine the
   count if needed.
2. The adaptive JTB chain: `CenDataJTB.jrun_JH4F_closed_JTcB` at the adaptive families (as `AdaptRunJR` did for the old
   chain), then `JAdaptRunDataR` / `JAdaptDeployedDataRU` at `εJB` with `d.InSat := (InSat ∧ ZeroInJ) ∨ ¬ CloseInJ` at the
   own log.
3. Items (d) collisions, (e) blocks at `R.blks[k].pub`, the extractor `E` (`jEpW`/`jEpR` at `jOps … (A.runLog G).2 s`,
   `JEpLinkU.jEpOkP_runLog` with `CloseInJ` and `ZeroInJ` at the own log), the final theorem.

## Session 11

Gate sred-g18 PASSED (1372 source modules, 558 witnesses, AXIOMS OK; output SHA-256 `4fc4951ea05b91c19d945735e423efd595df19e14a6583771cff1adce0041808`), commit `ec66631ea`, root imports in the next commit (root builds).

Merged `claude/seal-j7` up to `9fd5ff929` (`RwJ`, `NdJ`, gate sj7-g22, and their root import) at `c1a5a33a3` (clean); the
main line had nothing new.

### FINDING 18 resolved (no FOR VICTOR): IN-C's count is 602, the far case refined to fit

(i) Closed evaluation (`InLenJ.lean`): **`jIncLen_J`**: `(jIncPart (rcIncPart (shdP_incV …) 256 256)).len = 602`
(`pre = 12 + 15 + 167 − 3 = 191`, the slot phase `jInc_shapeLen_J = 30 + 47 + 60 + 30 = 167`; `M` `77`; `A`
`44 + 3 + 1 + 64`; `H` `80 + 4 + 1 + 64`; the endpoint `7 + 1 + 1 + 64`); **`jFarN_J`**: with the header's `8`
operations the replay count is `1 + (8 + (2 + 602)) = 613`. So `3 + |hdr| + inLen = 613 > 592`: the old weight puts the
constant at `7,034,763,766 + 614·2,621,444 = 8,644,330,382` units, `2^-94.99`, over `2^-95`
(`FarTightJ.margins_far_old_over`).

(ii) Refinement (`FarTightJ.lean`): of the far case's `655,361` units per `(q + 1)`, `2^17 + 2^17 + 2^16 + 2^18` were the
crude linear forms of four COLLISION-type terms (`coll_le_u126_102`, `xfail_le_u126_102` square `t ≤ 2^22·(q + 1)`). At
`t ≤ q + 2^22`, `q + 1 ≤ 2^102` each is below `(q + 1)·2^-126` (`coll_le_u126_1`, `xfail_le_u126_2`, `kind_bnd_le_t`):
the replay's queries then cost only the kinds' soundness parts (`2^-110`, `2^-126` per query). I took this route rather
than the brief's "far-kind windows only" count: it needs no new first-doom theorem, and it fits with a wide margin.
- **`jfx_far_bndIHT`**: `Pr[jfxFarEv] ≤ jfxEpsFarT q = u126 q 65,543` at IN-C's stage prover, premises of
  `jfx_far_bndIH` unchanged (`jfx_xfailI_t` `u126 q 2`, `jfxKA_t` `u126 q (2^16 + 2)`, `jfxKB_t` `u126 q 3`).
- **`jfxEpsFarT_J`**: at `q = qa + 613`, `qa·262,172·u + 160,973,608·u`; **`margins_far_T`**: constant
  `7,034,763,766 + 160,973,608 = 7,195,737,374 ≤ 2^33` (about `2^-95.256`), per query `43,425,172 + 262,172`, leaving
  collision weight up to `224,748,112` under `2^28`.

Lift to the own log (`FarOwnJ.lean`): **`jfx_far_own`**: with `KeySep tag key`, `143 ≤ L`,
`Pr[RunAcc ∧ ¬ CloseInJ … s (Adv.runLog G).2] ≤ jfxEpsFarT q` (`RunPv.jcsp_log`, `OwnLogJ.own_closeInJ`,
`FarClJ.jfxFarEv_iff`). This is the `b` of `SplitJTZ.jDeployed_closed_JTZ_le`.

Open on this item: `(jIncPart d.prt).len ≤ 602` is a profile fact of the deployed IN-C verifier; it holds at
`d.prt := rcIncPart (shdP_incV …) 256 256` (`jIncLen_J`). The final theorem takes it as a public-fact premise unless
the configuration pin (`JConfigPin`) pins `V.input` to `shdP_incV`.

`FarFoldJ.lean`: **`εJB_far_le`**: `εJB 3909225842 qa + jfxEpsFarT (qa + 613) ≤ qa·2^-100 + 2^-95` for every `qa`
(per query `43,687,340`, constant `7,195,737,374` units); failure fixture `far_old_fold_fails`.

Item 2 started (`AdaptRunJRB.lean`, `AdaptDataJRB.lean`): **`rhsJ_unitsB_q100`** (`QUnitsJ.rhsJ_units_q100` at a
budget `bud`, `Σ bud ≤ Bd`), **`jrun_closed_q100_ARB`** (`AdaptRunJR.jrun_closed_q100_AR` with `hRbud` against `bud`,
`hbT`; bound `qa·runQ·u + runCB Bd·u + 3·qa·u + εCen` for `qa < 2^100`): the adaptive twin of the J7 lane's
`CenDataJTB.jrun_JH4F_closed_JTcB` with the census kept separate as `AdaptRunJR` does (`εCen`, bounded by
`CenA.J7CensusA.bound`); **`JAdaptRunDataRB`** (fields `bud`, `hbud : Σ bud ≤ 3909225842`, `hbT`, `hRbud`; met by
`RbudJ.budNC`, `ConstJB.hbud_NC`, `hbT_NC`, `RbudJ.hRbudJ`) and **`JAdaptRunDataRB.bound`** at `runCB 3909225842`.

## Plan for the next session (replaces the session-10 plan)

1. (rest of item 2) `JAdaptDeployedDataRB` / `JAdaptDeployedDataRU` over `JAdaptRunDataRB` (as `AdaptDataJR`'s
   deployed part, at `jDeployedShieldProtocolU` via `JDeployedUX`), with `εAB` at `runCB 3909225842` and its fold (a
   `totJTq_le` twin at `totCB`, the `3·q` term included), plus the far term. The J7 lane's
   `TwinJTB.jDeployed_knowledgeSound_JTB` still takes `hStmtReduce`, which this replaces.
2. Compose the far case: at the deployed verifier, `verify accepts ⇒ RunAcc` at `jRtI` (`WireVerifyH`), so
   `FarOwnJ.jfx_far_own` at `Rt := jRtI …`, `q := qa + 613` (`InLenJ.jFarN_J`, premise `(jIncPart d.prt).len ≤ 602`)
   discharges `SplitJTZ`'s `hb`; with `FarFoldJ.εJB_far_le` the fixed-statement bound is `≤ qa·2^-100 + 2^-95`.
3. Items (d) collisions (weight up to `224,748,112` per query left), (e) blocks at `R.blks[k].pub`, the extractor `E`,
   the final theorem; post its premise list.

## Session 12

Merged `claude/seal-j7` at `e80d5ba26` (`GsJ`, `GsOkJ`, gate sj7-g24; clean); the main line had nothing new. The session
was cut once by a Claude Code restart (resumed from the worktree; no work lost).

### Proved (gated)

Gate sred-g19 PASSED (1375 source modules, 561 witnesses, AXIOMS OK; SHA-256
`fc02759e4ddde0782ed379d45743ecf8925896f0536137fa674bed9fa3f95783`), commit `cce576a20`: item 1.
- `JPrivacy/JDeployedRB.lean`: `εAB` (the adaptive error at `runCB 3909225842`), **`εAB_fold`**,
  **`JAdaptDeployedDataRBU`** (per-prover data over `AdaptDataJRB.JAdaptRunDataRB`: `d`, `hCenLe`, `hJrel`, `hExt` at
  `jDeployedShieldProtocolU`), **`jDeployed_runSoundX_ARBU`**, `jDeployed_knowledgeSound_ARBU_d105`, `εX_far_units`,
  `margins_RB_far`, **`jDeployed_knowledgeSound_ARBU_far`**: `KnowledgeSound` at `jDeployedShieldProtocolU` at exactly
  `q·2^-100 + 2^-95` when `εX q ≤ jfxEpsFarT (q + 613) + q·a·u + (q + 1)·b·u + k·q²/|Dig|`, `a + b + k ≤ 224,748,112`,
  `b ≤ 1,394,197,218`.

### FINDING 20 (resolved in-lane, no FOR VICTOR): the far case at the DEPLOYED record replays an oracle-reading decoder

`FarOwnJ.jfx_far_own` (session 11) does not apply at the deployed families (`jRtI`, `iR`, `iI`), contrary to the
session-11 plan: it replays IN-C through `StageOpen.RepI.jsoRepI`, whose premises `hpos`, `hdi` ask the record's
position tag and IN-C decoder to be CONSTANT in the oracle, and its stage family to be `jStageStepsS`. The deployed record
reads both at the oracle (`VInJ.iR_pos`: `posOC`, 2 queries; `VInJ.iR_decodeIn`: `decInJ`, which RESTORES the four
retained groups' Merkle frontiers, `Σ_{j<4} inB (gIn V)` queries; at J about `3·(2+14)·256 + (2+11)·256 = 15,616`, not
yet evaluated in Lean), and its stage family is `adaptI (stageStepsPub …)` (bridged by `WireVerifyH.stagePub_inC`). A
twin without those queries is impossible: the decoded segment contains hash outputs. So the far twin must ask them,
and the far kinds charge every query of their prover. At the kinds' `2^-110` first round (`2^16` units per query) the
replay of about `16,232` queries costs about `4.26·10^9` units and the constant would pass `2^-95`
(`FarDecJ.fxFarD_old_over`). The endpoint test's first round is proved at `2^-115` under the SAME premises
(`ProtocolClassifyEP.XTest.εA_ep`; `εA_ep110` is only its weakening), which charges `2^11` units per query: the far term
becomes `u126 q 2055` (`8,220` units per query), and with `q = qa + 615 + nD` the constant is
`7,034,763,766 + (616 + nD)·8,220`, about `7.168·10^9 ≤ 2^33` at `nD = 15,616` (`FarDecJ.fxFarD_new_fits`); the fold
leaves room for `nD` up to about `188,000`.

Gate sred-g20 PASSED (1376 source modules, 562 witnesses, AXIOMS OK; SHA-256
`fbfcb1761ec4aa04bf51da4615a542f42c585d8b676d27e235c8b6cc5c455e42`), commit `2df6721f8`:
- `JRunSoundClosure/FarDecJ.lean`: **`jfxKA_t115`** (`u126 q (2^11 + 2)`), `jfxEpsFarD` (`= u126 q 2055`), the deployed
  twin **`jfaRep`** (`jsoRepI` with the position tag `posO` and decoder `decO` as oracle computations; `jfaTail`),
  `jfaRep_bounded` (`1 + (|hdr| + (nP + (nD + (2 + inLen))))`), **`jfaRep_run`**, `jcPreR_none`, **`jfaRep_log`** (common
  replay at the empty decoder, then the tail: `OwnLogJ.own_closeInJ`'s form), **`jfaEvXC`** (extraction event at the
  OUTPUT's root), `jfa_xfail_t` (`u126 q 2`), `jfa_not_fix`.

Gate sred-g21 PASSED (1377 source modules, 563 witnesses, AXIOMS OK; SHA-256
`b93108982a675d3b9e496695085f1c4e5e3f2e599b63435b5c8e9cbd22a19e18`), commit `dc98a3306`: item 2, the far case at an
adaptive statement (generic in the record; the deployed instantiation is next).
- `JRunSoundClosure/FarAdJ.lean`: the adaptive twin `jfaTwA` (the prover, then `jfaRep` at the header `clsHdrOf hw s`,
  digest `sd s`, decoder `decO s` of the statement `s` it chose, returning `s`), `jfaTwA_bounded`, `jfaTwA_run`,
  `jfaTwA_log`; **`jfa_far_pt`** (pointwise: `RunAcc` at the statement-indexed families read at `(A.run G).1` and
  `¬ CloseInJ` at the prover's own log give the extraction event or one of the kinds at `jfaTwA`; no union over
  statements); **`jfa_far_adapt`**: `Pr[RunAcc at the prover's statement ∧ ¬ CloseInJ (A.run G).1 (A.runLog G).2] ≤
  jfxEpsFarD q` for `q ≥ qa + 1 + 8 + nP + nD + 2 + |IN-C|`. Premises: per-statement schedule `Rt s` (`hhdr`, `hsd`), the
  IN-C bridge `hinC`, the record's state / position tag / decoder as oracle computations (`hst`, `hpos`, `hdi`) with budgets
  `nP`, `nD`, decoder canonicity `hcan`, IN-C profile numerics, contract `I0`, `KeySep tag key`, `143 ≤ L`.

### Numbers (u = 2^-128)

Far term at the deployed record: `jfxEpsFarD (qa + 615 + nD) = (qa + 616 + nD)·8,220·u`. With the run's
`43,425,172`/`7,034,763,766`: per query `43,433,392` (collision room `225,002,064`), constant
`7,034,763,766 + (616 + nD)·8,220`; at `nD = 15,616` that is `7,168,190,806 ≤ 2^33` (about `2^-95.26`). `JDeployedRB`'s
`_far` corollary is stated at the older `jfxEpsFarT (q + 613)`; the deployed instance will use a `jfxEpsFarD` twin
(arithmetic only).

## Plan for the next session (replaces the session-11 plan)

1. Instantiate `FarAdJ.jfa_far_adapt` at the deployed record: `Es s := iEH (eAt cfg s)`, `Rs s := iR (cfg.pubAt s)
   (Ics s)`, `Is s := iI (cfg.pubAt s)`, `Rt s := jRtI … s (hhf s) hL20 (cfg.pubAt s) (Ics s) cx0 cfg.baseEntry`
   (`(cfg.pubAt s).input` is `shdP_incV cfg.P₀.stageTag cfg.P₀.statement …` for every `s`, so `Vi` can be that term;
   `(cfg.pubAt s).statementDigest = cfg.P₀.statementDigest`), `hinC` from `WireVerifyH.stagePub_inC` (`tokenRoot`
   `rfl`), `posO := posOC` (`nP = 2`), `decO s := decInJ Vi p (cfg.pubAt s)` (`nD = Σ_{j<4} inB (gIn …)`; evaluate it by
   closed evaluation as `InLenJ` did), `hst`/`hpos`/`hdi` from `VInJ.iR_state`/`iR_pos`/`iR_decodeIn`; the prover
   `aProj s0 A`. Then a `JDeployedRB` fold at `jfxEpsFarD (q + 615 + nD)`.
2. `hExt` of `JAdaptDeployedDataRBU`: split `Pr[verify ∧ Jrel ∧ ¬ JRelX]` into the far case (step 1) and the close
   case; on the close case `JEpLinkU.jEpOkP_runLog` with `CloseInJ`, `ZeroInJ` at the own log (`d.InSat :=
   (I ∧ ZeroInJ) ∨ ¬ CloseInJ`), item (d) collisions, item (e) blocks at `R.blks[k].pub`, the extractor `E`.
3. The final theorem (premises: public facts, the J7 bundle fields, `tablesOk`, `(jIncPart d.prt).len ≤ 602`, the
   decoder facts `hcan`, `hhf`), post its premise list.

## Session 13

Merged `claude/seal-j7` at `face88dcb` (`GtJ`, `WdHdisJ`, gate sj7-g28; clean); the main line had nothing new.
Coordinator (10:44Z): S READY accepted; the convergence target is `jDeployedShieldProtocolS` (`JDeployedConfigS`,
branch `claude/seal-priv`); state the final theorem generic in `LeafRule` and keyed tags, then instantiate at S.

### Proved (gated): item 1, the far case at the deployed configuration, and the far/close split of `hExt`

Gate sred-g22 PASSED (1384 source modules, 570 witnesses, AXIOMS OK; output SHA-256
`0e62db92e88594d5e6d83b00f62f63f97c9aabe737bc8e881dc561b7e63e4d58`), commit `1b4a1e628`, root imports `1ef36402d`
(root builds).

- `JRunSoundClosure/FarDepJ.lean`:
  - **`jInNd_J`**: the IN-C decoder's budget at J, by closed evaluation: `Σ_{j<4} inB (jInStageGeom (shdP_incV …)) j
    = 15,104` (`M` `(2 + 12)·256`, `A` and `H` `(2 + 14)·256` each, endpoint `(2 + 11)·256`; the session-12 estimate
    `15,616` used path `14` for `M`, whose path is `W16R2.maskPath = 12`). `jIncSqs_J`, `jIncSq_J`: IN-C's squeeze
    numerics at J for every `embFold` (`FarAdJ`'s `hsqs`, `hsq`).
  - `rtIncG`, **`icsD`** (J's IN-C contract at the deployed decoder geometry `gIn (cfg.pubAt s)`, from W16R2's
    `shdP_Iin`; `rcIncGeom` and `jInStageGeom` share `g` and `closes`), `icsD_pX` (`RkPcsAt … ogEp`, from
    `rcIncAt_pX_ep`), `icsD_rows`, `icsD_nIn`; so the IN-C contract is NOT a bundle input: it is built.
  - `jRtIV` (`jRtI` with `V.input = Vi`).
  - **`jfa_far_dep`**: at `cfg : JDeployedConfig`, every `qa`-query prover `A`, `qa < 2^100`:
    `Pr[aAcc at (aProj s0 A) ∧ ¬ CloseInJ … ((aProj s0 A).run G).1 (A.runLog G).2] ≤ jfxEpsFarD (qa + 15,719)`
    (`15,719 = 1 + 8 + 2 + 15,104 + 2 + 602`). Premises, all public: `KeySep cfg.P₀.stageTag cfg.key`; the header fits
    `hhf`; the decoder canonicity `hcan` (stated on `decInJ`'s run); the field `K`, `U` (`hU`, `hK`, `hbij`); `L` facts
    (`2^20 ≤ L < 2^64`, `143 ≤ L`); domain facts `hs`, `hL`. The `(jIncPart d.prt).len ≤ 602` premise is gone (`p` is
    fixed at J, `jIncLen_J`).
  - `jfxEpsFarD_J`: `jfxEpsFarD (qa + 15,719) = qa·8,220·u + 129,218,400·u`; `margins_farD`; failure fixture
    `fxNd_old_over` (the `2^-110` charge passes `2^33`).
- `JPrivacy/JDeployedRD.lean`: `εX_farD_units`, `margins_RB_farD` (`a + b + k ≤ 225,002,064`,
  `b ≤ 1,425,952,426`), **`jDeployed_knowledgeSound_ARBU_farD`** (`KnowledgeSound` at `jDeployedShieldProtocolU` at
  exactly `q·2^-100 + 2^-95` for `εX q ≤ jfxEpsFarD (q + 15,719) + q·a·u + (q + 1)·b·u + k·q²/|Dig|`), **`hExt_far_split`**:
  `Pr[verify ∧ Jrel ∧ ¬ JRelX] ≤ jfxEpsFarD (qa + 15,719) + Pr[verify ∧ Jrel ∧ CloseInJ ∧ ¬ JRelX]`.

### Numbers (u = 2^-128)

Constant `7,034,763,766 + 129,218,400 = 7,163,982,166 ≤ 2^33` (about `2^-95.26`, within D105); per query
`43,425,172 + 8,220 = 43,433,392`, collision room `225,002,064` under `2^28`. No FOR VICTOR.

### Design notes for items 2 and 3 (not findings yet)

1. **The close part, item (e)**: `JRelX`'s block conjunct is `BlockOn R.blks[k].pub (planes k) (planes (k+1))`, which
   asks int16 preimages of both boundary planes and `BlockSat` at the pinned public block. `JRelD` gives
   `BSat … (bi k) G = BlockSat (bi k).Pb (X of bi.xtE …) (X2 …) (toWit …)` and the chain `JChainD` (`BIO` per block).
   Needed: (i) `(b4 k).Pb = R.blks[k].pub` (the pin; from `cfg.hStmt₀` and the block verifier's `jPk`); (ii) the
   extractor's planes defined from the per-block extractions with `planes (k+1)` = block `k`'s output = block `k+1`'s
   input (from `BIO`); (iii) the int16 preimages: `BlockSat.inX` gives `Word16` of the input plane and `BlockSat.res2`
   `Word16` of the output plane, so `BlockOn`'s `i16` preimages come from `Word16` (`CircuitField.word16_iff` gives the
   integer preimage in `[-2^15, 2^15 - 1]`).
2. **The input conjuncts**: `InSat R.inp e.tokW (planes 0)` and `epW = tokW` from `d.InSat = (I ∧ ZeroInJ) ∨ ¬ CloseInJ`
   on `CloseInJ` (the far split supplies `CloseInJ`), `EpOkP` from `JEpLinkU.jEpOkP_runLog` at `jEpW`/`jEpR`.
3. **At S** (`claude/seal-priv`): `(cfg.pubAt s).input` is `(shieldConfigR lrV2 P).input`, whose openings verify a
   SALTED leaf; `icsD_pX`'s `RkPcsAt` and the far machinery's extraction (`epxOps`, `CloseInJ`, the kinds' `exUx`/`exXx`)
   read the v1 leaf query. The far case at S needs the salted twins of `epxOps`/`CloseInJ` and of `jfx_far_cover`'s
   opening-extraction step; the probability layer (`kind_bnd_le_t`, the `2^-115` first round) is leaf-generic. This
   is the largest open piece for the S instance; it is not free, so this session stayed at v1.

## Plan for the next session (replaces the session-12 plan)

1. Merge `claude/seal-priv`; list exactly which far-case lemmas read the leaf query (`epxOps`, `exUx`, `exXx`,
   `CloseInJ`, `jfx_xokM`/`jfx_xokC`) and state their `LeafRule`-generic forms; port `jfa_far_dep` to S.
2. Item (e) at v1: the pin `(b4 k).Pb = R.blks[k].pub`, the planes from the per-block extractions, `i16`; then the
   extractor `E` and the close part of `hExt` (with (d), collisions, at `k ≤ 225,002,064`).
3. The final theorem, generic in `LeafRule` and tags, instantiated at S; post its premise list.

## Session 14

Merged `origin/perf/zk-batch-optimizations` (`43febdd6b`, D109/D110 notes), `claude/seal-j7` (`a41f0d87a`: `HpfxJ`,
`RunOpsJ`, `RunHdJ`, `ChsJ`, gate sj7-g30) and `claude/seal-priv` (`7795179c5`: S, `LeafRule*`, `QL*`, gate spriv-g19), all
clean (merge commit `d80a11259`).

### Proved: the opening-extraction step at the salted leaf, and the soundness target at S

Gate sred-g24 (result and commit on the coordination log; sred-g23 ran while the non-vacuity specs were being
rewritten and does not certify the committed files):

- `JRunSoundClosure/SaltXJ.lean`: the tag-checked extraction of a single-query salted Merkle opening (`SaltedMerkleEnc`):
  `sNode`, `sDescP`, `sLeaf`, **`sOpenX`**; soundness **`sDescP_climb`**, **`sOpenX_opens`** (no event); the targets
  `sKids`, `sTargets` (`≤ 3|L| + 1`); completeness outside the bad event **`sDesc_of_climb`**, **`sOpen_of_opens`**
  (bad event: L16's `ExtBad` at the salted targets, of the verifier's queries `openQs` = leaf query + climb). The run
  bound is GENERIC in the encoding: **`epxG_fail_run`** (kid set `kd`, opening predicate `Op`, queries `oq`, any `Bad` that
  forces `ExtBad` at `tgG kd`), bound `collBound T D + (2T² + (1 + nr)·T)/|D|`, v1's unchanged; `tgG_v1`: at v1's kids
  `tgG` IS `MerkleEnc.targets` (`rfl`), so v1's `epx_fail_run` is the v1 instance; **`sOpenX_fail_run`**: the salted
  instance. `sOpenX_two`: a depth-1 opening logged in order is extracted, for every salted encoding. Non-vacuity: premise
  = the fixture log is consistent with a toy oracle; the extraction returns the opening and it opens (`sOpenX_opens`);
  control: the empty log gives `none`.
- `JRunSoundClosure/SaltEpxJ.lean`: the checked salted extractor on the transcript log, twins of `epxAt`, `epxHn`,
  `epxH`, `exXx`, `exUx`, `epxOps`: **`epxAtS`**, `epxHnS`, `epxHS`, **`exXxS`**, **`exUxS`**, **`epxOpsS`** (the cut
  `cutAt (absMOf … rd)` and the reader are v1's: they read the transcript chain, not the leaf); **`epxAtS_opens`**,
  **`exS_hops`** (every returned opening opens under `saltedMerkleEncB`, the encoding of `OpensS`), `epxAtS_canon`,
  `exS_hcan`, `epxHnS_cutEq`, **`exXxS_cut`**, **`exUxS_cut`** (the kinds' `hXc`, `hUc`), `epxHnS_at_root`,
  `epxHS_at_root`, `epxAtS_of_ext`; **`CloseInJS`** (IN-C's input closeness at radius `768` on the salted extractor;
  the `CloseInJ` of S), `closeInJS_ret`. Failure fixture: `CloseInJS` fails on the empty log (`fx_closeInJS_nil`).
- `JPrivacy/JDeployedSU.lean` (the coordinator's 10:44Z point (1)): **`OpensSU`** (salted opening at a radius),
  `opensSU_of_opensS`, **`opensSU_of_decoded`**, **`opensSU_of_closeIn`** (`BindingUDecode`'s decoding link at the
  salted encoding; `decodeIn`, `agree_of_closeIn`, `column_mk` are leaf-free and reused), **`jDeployedShieldProtocolSU`**
  (S with `opensIn := OpensSU … 768`; at the all-columns `OpensS` the knowledge statement is false, as at v1, D75 (1)),
  `jDeployedSU_verify`, `_ypub`, `_opensOut`, `_leak` (`rfl`), `jDeployedSU_opensIn_some`, **`jDeployedSU_opensIn_of`**
  (every S opening is an SU opening, so completeness carries over). A `prove` `rfl` lemma timed out at 1.2M heartbeats
  and was dropped (the structure update keeps the field; it is not needed for soundness).

On "v1 instance equal to the existing one": `sOpenX` is a salted twin (v1's two-query leaf is not an instance of it);
the shared layer is `epxG_fail_run`, whose v1 instance is v1's targets by `rfl` (`tgG_v1`). No whole-run `rfl` was used.

### Inventory: what of the far case and of `hExt` still reads the v1 leaf (S's remaining work, my lane)

1. `RunEpXExt.EvXC` / `extract_fail_xc` / `FarXCJ.jfx_xfail_u126`: the event at the endpoint opening's Merkle work
   (`XI.jsoVxE`, v1 `checkOC` over `ColV`). Twin: the salted endpoint work (`SaltedMerkleEnc.checkOC` exists), event
   `JfxEvXCS`, bound by `sOpenX_fail_run` (at most v1's `(q + 1)(2^16 + 2^18)/2^126`).
2. `RhXOkC` (`RunEpXOpW`) and `RhXOkM` (`RunEpBInc`): the sampled column verifies under `verifyPath … saltLeaf colDigest`.
   Twin `RhXOkCS` at `verifyColumnSalted`; check whether the S cover needs the unchecked `RhXOkM` (v1's `ex_xB_alive`).
3. `FarOpWCJ.jfx_inc_opXC` (IN-C accepts ⇒ the endpoint's sampled columns verify): twin at `LeafRuleExec.incVAtR lrV2`
   (its PCS check `pcsAtR`).
4. `FarCovJ.jfxKA`/`jfxKB` and their `u126` bounds: twins reading `exUxS`/`exXxS` (the cut lemmas are done), and
   `jfx_far_cover` at S.
5. The replay (`StageOpen.RepI`, `FarDecJ.jfaRep`, `FarAdJ`, `FarDepJ.jfa_far_dep`): at S the record's IN-C decoder is
   `decodeInstalledJInBytesR lrV2`; its budget `nD` must be re-evaluated (`jInNd_J` analogue). One leaf query instead of
   two can only lower it, so the constant `7,163,982,166` units cannot grow. No FOR VICTOR expected.
6. Not my lane but needed for the S theorem: the deployed families at S (`iR`/`iI`/`iBT`/`iJT` built on `runStepsR lrV2`,
   `wireBlockTowerR`, `wireJointTowerR`), `aAcc` at `verifyReceiptHR lrV2`, and the J7 bundle (`JAdaptRunDataRB`,
   `JRelD` covers) stated at those families. The final theorem takes the bundle as named inputs, but its TYPE must be
   stated at S's families first. To settle with the coordinator and the J7 lane.

### Non-vacuity specs (Neon's note, relayed 12:27Z)

The three new modules first had `premises _ := True`, which the J10 audit (`NV_TRIVIAL`) refuses. Rewritten before the
gate: `SaltXJ` (fixture log consistent with a toy oracle; extraction returns the opening and it opens; empty-log
control), `SaltEpxJ` (`L = 2^20`, premise `2^20 ≤ L`; `sOpenX_two` at the deployed salted encoding of `shdP_cin`;
control `fx_closeInJS_nil`), `JDeployedSU` (radius `768`, premise `2e + n + Q ≤ N`; every full salted opening of
`shdP_cin` is one at the radius; controls: radius `769` breaks unique decoding, inadmissible values open at no radius).
Earlier lane files (47 added `.lean` files from my commits): none has a `True`/`rfl` premise or honest field. Files whose
`honestAccepts` is numeric only and may classify `TOY_ONLY` (a spotlight, not a failure) if the audit does not count
their owned constants: `FarBndJ`, `FarCovJ`, `FarXCJ`, `FarTightJ`, `FoldGenJ`, `FoldXJ`, `JDeployedUX`, `ZeroCostJ`,
`ZeroClJ`, `ZeroCovJ`, `ZeroDoomJ`; for the pre-merge cleanup, once the audit is run on the branch.

## Plan for the next session (replaces the session-13 plan)

1. Items 1-4 of the inventory (salted `EvXC`, `RhXOkCS`, the IN-C acceptance link at `incVAtR lrV2`, the kinds at
   `exUxS`/`exXxS`, `jfx_far_cover` at S).
2. Item 5: the replay at S, `nD` at S by closed evaluation, `jfa_far_dep` at `JDeployedConfigS`, fold.
3. Item (e) and (d) of `hExt` (unchanged from session 13), the extractor `E` at S (`opensSU_of_closeIn` with
   `exS_hops`, `exS_hcan`), then the final theorem at `jDeployedShieldProtocolSU` once item 6 has a type.

## Session 15

Merged `origin/perf/zk-batch-optimizations` (`dd9d0a85f`, D109 merged), `claude/seal-priv` (through `6fe69ec63`: S
CORRECTED, block alpha refusal; it changes S's `prove` only, so `JDeployedSU` builds unchanged) and `claude/seal-j7`
(`b6f0b30f6`: the FINDING 21 twin `vOCJsTG`, leaf-generic in the authenticator; `TwinJTT` not built yet). Root-import
conflicts resolved keeping both sides.

### Proved (gated): item 1 at S, the acceptance layer, the far cover and the extraction event

Gate sred-g25 PASSED (1476 source modules, 659 witnesses, AXIOMS OK 1392 modules; output SHA-256
`2c6d6d5dd1e15f475ccc650de50af873528d38221dcddbd55f591674041edb2c`), commit `606f737cd`:

- `JRunSoundClosure/PcsOkLJ.lean`: the opening verifier's acceptance generic in a `LeafRule`: `ColOkL`, **`PcsOkL`**
  (`pcsOkL_v1 : PcsOkL lrV1 ↔ PcsOk`, `Iff.rfl`), `colsCheckR_none_iff`, **`pcsVerifyR_ok_iff`**, `pcsOkL_named`,
  `opening_columns_KL`, **`pcsOkL_groupsAccept`**, `pcsOkL_groupsAccept'`, **`RtPcsL`**, `RtPcsL.tr`, **`rcPcsAtR`**.
  Proofs are the originals' (scripted copies with the leaf replaced); none reads the leaf beyond carrying it.
- `JRunSoundClosure/RtIncLJ.lean`: `M` at a leaf rule (`MaskOkL`, **`maskVerifyR_ok_iff`**, `maskFieldR_transcript`,
  `rt_mask_trR`), `rt_tailR`, **`RtIncL`** (IN-C's contract at `RtPcsL lr` and `maskFieldR lr`), `rcIncOfL`,
  **`rcIncAtR`**, **`shdP_IinR`** (S's IN-C contract at `shdP_incVR lr`, BUILT, no premise), **`jInc_opsR`**.
- `JRunSoundClosure/AliveSJ.lean`: `ebOpenS` (matrix `exUxS`), **`RhXOkCS`**, `RhOpWS`, `eb_opB_aliveS`,
  **`ex_xB_aliveS`**: at S the endpoint column test's second half is alive with the CHECKED salted extractor directly
  (inventory item 2's question: the unchecked `RhXOkM` is NOT needed at S).

Gate sred-g26 PASSED (1486 source modules, 669 witnesses, AXIOMS OK 1402 modules / 50,511 declarations; output SHA-256
`6ef5d12ec562ef7ab8615675810400cdbf64299b246974f7ff62964f04cb64aa`), commit `b5de8115d`; root imports of all five files in
the next commit (root builds, sred-b10):

- `JRunSoundClosure/OpXCSJ.lean`: `RkPcsAtL`, **`rcIncAtR_pX_ep`**, **`shdP_IinR_pX`** (S's endpoint verifier has the
  geometry `ogEp`), **`jfx_inc_opXCS`** (inventory item 3: S's IN-C acceptance + `RhXOkCS` give `Nonempty RhOpWS`),
  `jfxKAS`, `jfxKBS`, **`jfxKAS_u126`**, **`jfxKBS_u126`** (v1's bounds), **`jfx_far_coverS`** (inventory item 4).
- `JRunSoundClosure/EvXCSJ.lean`: the salted Merkle work `rxColsS`/`rxCheckS`/`jsoVxES` (`≤ 256·66` queries),
  **`JfxEvXCS`**, **`jfx_xfailS_u126`** (`≤ (q + 1)·(2^16 + 2^18)/2^126`, v1's), **`jfx_xokCS`** (outside the event,
  `RhXOkCS`; inventory item 1).

### Numbers

Every far-case term at S is v1's (`jfxKAS_u126`, `jfxKBS_u126`, `jfx_xfailS_u126` have v1's constants), so the far term
stays `jfxEpsFarD` and the constant `7,163,982,166` units (`≈ 2^-95.26`) cannot grow. No FOR VICTOR.

### Remaining for item 1 at S (inventory item 5)

1. `OwnLogJS`: `own_closeInJS` (CloseInJS at an extension of the common log is CloseInJS at the prover's own log):
   twins of `jcLg4_epxOps`/`epxAt_append_key` for `sOpenX` (`NoMQ`-style append lemma for `sDescP`/`sLeaf`).
2. `FarAdSJ`: `jfaEvXCS` (event at the output's root, `sOpenX_fail_run` with `rootsOf := [rt o]`), `jfa_far_ptS`,
   `jfa_far_adaptS` (FarAdJ with `RtIncL lrV2`, `RkPcsAtL`, `jInc_opsR`, `CloseInJS`); generic in the record families.
3. The deployed S instance (`jfa_far_dep` at `JDeployedConfigS`) and `nD` at S: needs S's deployed families
   (`iR`/`iI` on `runStepsR lrV2`), not yet built by any lane (J7 plans its bundle at the generic families as its
   item 3, multi-session). The IN-C decoder's queries are not leaf queries (`decInJ` restores frontiers by node
   queries), so `nD = 15,104` should carry over; to confirm by closed evaluation at S's decoder.

## Plan for the next session (replaces the session-14 plan)

1. `OwnLogJS`, `FarAdSJ` (items 1-2 above); then the S fold `jDeployed_knowledgeSound_…_farS` at `jfxEpsFarD`.
2. Item 2 of the brief (close part of `hExt`: (e) pins, (d) collisions, extractor `E` from `opensSU_of_closeIn` with
   `exS_hops`, `exS_hcan`).
3. The final theorem at `jDeployedShieldProtocolSU` with the J7 bundle's fields as named inputs once `TwinJTT` is
   typed at the generic families; until then state it with the families as parameters.

## Session 16

Merged `claude/seal-j7` (`a225217db`: `TwHead`, gate sj7-g33) at `107f7afd8`; the main line had nothing new. After the
gate, merged `claude/seal-j7` again (`1d561b29a`: `RunG`, `TwinJTT` gated sj7-g34, `TwinJTTV1` sj7-g35) at `266e689b6`; the merged root builds
(sred-b15).

### Proved (gate sred-g27 PASSED: 1493 source modules, 676 witnesses, AXIOMS OK 1409 modules / 50,600 declarations;
output SHA-256 `547ef39671ae9970791ea5a81ee8219b53d6b79b9ab6a973f79195897c9b3a10`; commit `9611cf1e0`, root imports
`b49935512`, root builds sred-b14): item 1 (the close part of `hExt`) and item 2 (the generic far replay at S)

- `JPrivacy/JEpLinkSU.lean`: `epOkSU_link` (the decoding link at the salted encoding, generic in the commitment),
  `jOpsS`, `closeInJS_iff` (`CloseInJS` is `jClose` at `jOpsS`), **`ZeroInJS`**, **`jEpOpensS_of_closeIn`**,
  **`jEpOkPS_of_closeIn`**, `jEpOkPS_runLog` (`EpOkP` at `jDeployedShieldProtocolSU`; `jEpW`, `jEpR`, `jMk` are v1's,
  leaf-free).
- `JRunSoundClosure/CloseExtJ.lean`: `chooseOr`, **`PlanesOk`**, **`extPl`** (the extractor: words and opening data read
  from the log, planes and OUT-C's row chosen classically), **`jRelX_extPl`**; item (e): `blockOn_of_cast`,
  **`jcPbJ_blockOn`** (the pin to `R.blks[k].pub`), `blockOn_congr`, **`planesOk_of_jcs`**, **`planesOk_of_jrelD`**
  (from `JRelD` at `InSat := (jcsInRel ∧ Z) ∨ ¬ Cl`, `OutSat := jcsOutRel`, on the close case). Premises of the pin:
  `hPb : (bi k).Pb = jcPbJ hR k` (`rfl` at J's `jcBi4R`), `hix : ix ((jcLayJ k).dPos q) = jcsPix0 q` (the IO slots'
  index is the native packed index; `ix` is still a free bundle field).
- `JPrivacy/JDeployedSUX.lean`: `jDeployedSU_verify_some`, **`extSU`** (the extractor at S), **`jRelX_extSU`**,
  **`hExt_le_farSU`**: `Pr[verify ∧ Jrel ∧ ¬ JRelX (extSU)] ≤ Pr[verify ∧ ¬ CloseInJS (statement, own log)]`.
- `JRunSoundClosure/OwnLogSJ.lean`: `NoMQS`, `sNode_append`, `sDescP_append`, `sLeaf_append`, **`sOpenX_append`**,
  `noMQS_of_key`, **`epxAtS_append_key`**, `jcsp_epxAtS`, `jcLg4_epxOpsS`, `own_epxOpsS`, **`own_closeInJS`**,
  `own_zeroInJS`.
- `JRunSoundClosure/FarTSJ.lean`: **`jfxKAS_t115`** (`u126 q (2^11 + 2)`), **`jfxKBS_t`** (`u126 q 3`), **`jfaEvXCS`**,
  **`jfa_xfailS_t`** (`u126 q 2`), `jfa_not_fixS`.
- `JRunSoundClosure/FarAdSJ.lean`: **`jfa_far_ptS`**, **`jfa_far_adaptS`**: `Pr[RunAcc at the prover's statement ∧
  ¬ CloseInJS at its own log] ≤ jfxEpsFarD q` for `q ≥ qa + 1 + 8 + nP + nD + 2 + |IN-C|`, generic in the
  statement-indexed families, IN-C contract `RtIncL lrV2`, `RkPcsAtL`, `32 + 8·6 ≤ L` (v1's premises otherwise).

### Finding 22 (no FOR VICTOR): the close part of `hExt` costs nothing

On the close case `JRelX` holds DETERMINISTICALLY at `extSU`: `EpOkP` from `CloseInJS ∧ ZeroInJS` (`jEpOpensS_of_closeIn`),
the other conjuncts from `JRelD` (`planesOk_of_jrelD`), the planes chosen classically (existence witnessed by J's planes
at `G`, so the extractor never reads the oracle). So item (d), collisions, is NOT needed: `k = 0`, and `hExt` is bounded
by the far term alone. With `jfa_far_adaptS` the far term at S is `jfxEpsFarD (qa + 15,719)` once `nD` at S is `15,104`
(S's IN-C verifier `shdP_incVR` is a structure update of `shdP_incV` changing only the opening checks, so `geom`, `ed`,
`pub`, `lay`, `geo`, `bp` are v1's: the evaluation carries over; to state as `jInNd_S` next). Constant unchanged:
`7,163,982,166` units (`≈ 2^-95.26`).

Note for J7: `hJ` (input of `hExt_le_farSU`) needs the bundle's IN-C token words to be `jEpW` at the SALTED extractor
`jOpsS` and `d.InSat := (jcsInRel … ∧ ZeroInJS) ∨ ¬ CloseInJS`, i.e. the IN-C cover `StgClJ.cbInSd_coverC` and
`ZeroClJ.cbInSd_coverZ` at `epxOpsS` (today at v1's `epxAt`).

## Plan for the next session (replaces the session-15 plan)

1. `jInNd_S`, `jIncLen_S`, `jIncSqs_S`, `jIncSq_S` (field `rfl` lemmas `shdP_incVR … = shdP_incV …` on `pub`, `geom`,
   `ed`, `lay`, `geo`, `bp`, then v1's evaluations).
2. S's deployed record families: LEFT TO THE J7 LANE (coordinator, after sred-g27; item 3 was not started here). Once
   J7 posts them: `jfa_far_adaptS` at them (`jfa_far_depS`, `nD = 15,104` via item 1 above).
3. The final theorem at `jDeployedShieldProtocolSU` against `TwinJTT.J7FixedStmtVerifyDataTT` (merged after sred-g27):
   adaptive families as `AdaptDataJRB` did, `hExt` by `hExt_le_farSU` + `jfa_far_depS`, census at `lr` (J7 open item 2).

## Session 17

Merged `claude/seal-j7` (`69e9cc976`, fast-forward; it carries `claude/seal-priv` through `44c107ecf`); the main line had
nothing new.

### Item 1 (gated): `nD` at S, by closed evaluation

Gate sred-g28 PASSED (1502 source modules, 685 witnesses, AXIOMS OK 1418 modules / 50,926 declarations; output SHA-256
`ad9cefc0cd3bd1d45eb1f1ec220bf36b0da3e439ac35aab743d9340fa9a5f8f5`), commit `622828461` (`InNdSJ`, `CenXSJ`), root
imports `302098759` (root builds, sred-b18).

- `JRunSoundClosure/InNdSJ.lean`: the IN-C decoder at a leaf rule by queries: `groupReadOCR` (`_run`: `= groupReadR lr
  (liftH G) …`), `inBR bd g i = (bd + depth)·count`, `groupReadOCR_bounded`, `decInOCgR` (`_run`: `=
  decodeInstalledJInBytesR lr (liftH G) …`), **`decInJS`** (the shaped decoder `DecIO.jDecInOC` at `groupReadOCR`),
  **`decInJS_run`** (`= DecIO.shapeIn Vi p (decodeInstalledJInR lr (liftH G) …)`), **`decInJS_bounded`**. Counts at
  S's IN-C verifier by per-field lemmas on ABSTRACT arguments (`incVAtR_pub/geo/blk/ed`, `incVAt_*`, `bp_draws`,
  `rcIncPart_incVAtR`, `jInStageGeom_incVAtR`) then `rw [shdP_incVR, shdP_incV]`: **`rcIncPart_R`**, `jInStageGeom_R`,
  **`jIncLen_S`** (`602`), **`jIncSqs_S`**, **`jIncSq_S`**, `jInNd_R_v1` (at `bd = 2` the sum IS v1's `15,104`),
  **`jInNd_S`** (`14,080` at `bd = 1`), **`jInNd_S_le`** (`≤ 15,104`), **`decInJS_bounded_S`** (S's shaped decoder
  asks at most `14,080`).
- Lesson (kernel): a direct `rfl` between `shdP_incVR …` and `shdP_incV …` field projections (or their `jInStageGeom`)
  hit kernel deep recursion at 22 GiB (sred-b16): the kernel compares the two structures field by field, including the
  opening-check closures. Fix: `rfl` only against a VARIABLE (`(incVAtR … pub …).pub = pub`), then chain.

So `nD` at S is `14,080` (Neon's export agrees: SaltedColumn `14,080`, `−1,024` leaf savings). Used as an upper bound in
the existing fold: `jfa_far_adaptS` at `q = qa + 15,719` (its `hq` is `≤`), so the far term stays `jfxEpsFarD (qa +
15,719)` and the constant `7,163,982,166` units. (Folding at `qa + 14,695` would lower it; not needed.)

### Item 2 (census at a leaf rule): layers 1 and 2 gated

- `JRunSoundClosure/CenXSJ.lean` (gated with item 1): the salted twin of `JTowerSound.LaterXCol`: `encS`,
  **`authenticateR_opensS`**, `colXS`, `wXS`, **`xLatS`**, **`xLatUS`**, **`xPair0S`**, **`XEvS`**, **`xEvS_bound`**
  (v1's `xEv_bound` constant, from `SaltXJ.sOpenX_fail_run`), **`wXS_of_auth`**, `laterColsR_getD` (any `lr`),
  **`laterColsS_link`**, **`baseS_link`**. New named premise vs v1: the salted fit `32 + 8·lanes ≤ L` per role.
- `JRunSoundClosure/CenSrcSJ.lean`: gate sred-g29 PASSED (1503 source modules, 686 witnesses, AXIOMS OK 1419 modules /
  50,943 declarations; output SHA-256 `c4045a43930b3dd11a0358dc168b9716e62809222c9bee0bf001dde5e5de1e99`), commit
  `23d2cf1aa`, root import `41b851610` (root builds, sred-b20): `xSrcS`, `xSrcUS`, **`jointSrcVS`**,
  **`jointSrcUS`** (the census matrix at S is `jointSrcFlat U (jointSrcVS …)`), **`srcColsS_link`**, **`Vw2AS`**,
  `vw2AS_nil`, **`vw2AS_of_auth`**, **`XwLS`**, **`xwLS_bound`** (v1's `xwL_bound` constant), `xEvS_of_none`.

### The census port: map and plan (read-only survey this session)

The v1 leaf reaches `KnowJT.jcs_census_bound_J7_tight` through ~8 interfaces; everything else is a statement-level
twin (proofs never look inside the leaf) or leaf-free (`jopen_bound`, `hlink`, the forest `R_J`/`Ks_J`/`forestJ1`,
tracers, decoders, chain segments, RBR and window machinery):

1. `authenticate_opensV` -> `authenticateR_opensS` (done); 2. `role_auth_eq_extracted`/`wXL_of_auth` -> `wXS_of_auth`
(done); 3. `XEv`/`xEv_bound` -> `XEvS`/`xEvS_bound` (done); 4. extractors (done); 5. `laterCols_link`/`base_link`
(done); 6. `xSrc`/`jointSrcV`/`srcCols_link`, `Vw2A`/`vw2A_of_auth`, `XwL`/`xwL_bound` (layer 2); 7. query coverage
`jcFoldPathOC_climbQs_mem`, `jcAuthOC_openQs_mem`, `jcSrcColsOC_chain` (FirstJointJCov 7959-8122, 8044-9118): twin at
`auLeaf lrV2OC.oc`; 8. the forest needs only "a leaf query is not a squeeze" (`sqCount_jcAuthOC` via
`isSqQ_of_msg_len_ne`, message length `≠ 47`; at v2 the leaf message is `32 + 8·lanes`, still `≠ 47`).

`iJT` unfolds in exactly two places (`FirstJointJ.joint_first_of_runTrace`, `LaterJointJ.joint_later_of_runTrace`)
through `adaptJT_verify`, `jointTower_verifyDecoded`, `jointVerifyX_ok_iff`, `firstJoint_eq_some_iff`, then
`laterChain_`/`replay_`/`verifyBase_eq_some_iff`: these need `lr` twins (and J7's `iJTL lr`).

Size: FirstJointJCov ~550 leaf-specific lines, ~3,200 statement-level twin lines (`firstJointOC` and its run/bounded/
chain lemmas, `jfCheckV`, `BadBind`/`BadFirst` statements via `jointSrcV`, `Ev_joint`, `jointFirstBad_sub_ev_joint`),
~6,500 leaf-free; the later chain ~350 leaf-specific (done or layer 2) and ~1,600 statement-level. Estimate: 3-5
sessions. Recommended route: make the `FirstJointJCov` OC layer generic in `au : TwRung.AuOC L` and in a table
extractor, so the v1 file becomes an instance (`auLeaf_v1`), rather than a 10k-line copy.

## Plan for the next session (replaces the session-16 plan)

1. The `lr` twins of the verifier unfoldings
   (`jointVerifyXR_ok_iff`, `firstJointR_eq_some_iff`, `laterChainR_`/`replayR_`/`verifyBaseR_eq_some_iff`), generic
   in `lr`, with `_eqV1` checks.
2. The later rungs at S: `LaterRootQueries`/`LaterFactsE` with salted `openQs`, `lj_link`, `side_*`, `lj_sides` at
   `XwLS`, `hLaterJ_inst` at S taking the joint family through a link premise `JT G = (J7's iJTL lrV2 …) G`.
3. The first rung: `FirstJointJCov` OC layer generic in `au` (see above), then `hFirstJ_inst_tight` at S.
4. `J7CensusTS` (twin of `CenDataJT.J7CensusT`: `hF` at `replayR`/`verifyBaseR`, `hPre_w2` at `Vw2AS`, `X :=
   jointSrcFlat U (jointSrcVS …)`), `cenJL_le` at `RunG.εCenJ qa`; then the final theorem at SU.

## Session 18

Merged `claude/seal-j7` (`24127330c`: `FamLJ`, `TwinJTTS`, gate sj7-g36) at `257791ba7`; the main line had nothing new.

### Item 1 (gated sred-g30): the verifier unfoldings at a leaf rule

Gate sred-g30 PASSED (1509 source modules, 692 witnesses, AXIOMS OK 1425 modules / 51,052 declarations; output
SHA-256 `9dea22303ee4a3cf385c61009f1d6eae952ba543365b2b4393f240f0e12a4645`), commit `e72272e51`, root imports
`7a93d32f0` (root builds, sred-b25).

- `JRunSoundClosure/CenVerSJ.lean`: **`laterChainR_eq_some_iff`**, **`jointVerifyR_ok_iff`**, **`replayR_eq_some_iff`**,
  `laterColsR_isSome_iff`, `baseColAuthR`, `baseColOkR`, **`verifyBaseR_eq_some_iff`**, **`firstJointR_eq_some_iff`**,
  `srcColsR_isSome_iff`, **`jointVerifyXR_ok_iff`**, `firstJointR_labeled`, **`jointTowerR_verifyDecoded`**,
  **`iJTL_verify`** (J7's `iJTL lr V G` on decoding bytes IS `jointVerifyXR lr` at the attachment configuration).

### Item 2 (later rungs): the generic layer gated (sred-g30), the layer at S checked

Method: the v1 declarations are restated by a twin generator (scratch tooling, not committed) that substitutes the
`LeafRuleExec` twins and the `CenVerSJ` unfoldings and copies each source section's opens, variables and local
notations; `lr` is the first explicit argument, so every call site only gains `lr`. The leaf closure of
`hLaterJ_inst` was computed from the tree (45 declarations; 8 already twinned in sessions 16-17).

- Gated with item 1 (sred-g30), generic in `lr`: `CenLatSJ` (`laterColsR_fst`, `replay_outWR`, `gens_lenR`,
  `nextT_execR`, `authenticateR_canon`, `verifyBaseR_ok_J2`, `lbase_execR`, `tgt_repR`, `RepPartsR`, `rep_partsR`,
  **`lj_decR`**, `base_posR`); `CenLat2SJ` (`bp_alive_execR`, `lj_replayR`, `ljBP_execR`, **`ljSix_execR`**);
  `CenLat3SJ` (`ljT_execR`, `ljSix_posR`, **`ljCoverJR`**).
- At S (gate sred-g31, see below): `CenLatXSJ` (**`lj_linkS`**, **`side_w2S`**, **`side_w3S`**, **`side_baseS`**,
  `vw2AS_oRd`, `hng_oRdS`, `lj_sidesS`, **`ljCoverXS`**); `CenLatJSJ` (`LaterRootQueriesS`, **`LaterFactsES`**,
  **`W2GoodJS`**, **`joint_later_of_runTraceS`**, **`hLaterJ_instS`**: `Pr[RunAcc ∧ ¬ W2GoodJS]` at the rule-`lrV2`
  families `iRL lrV2`, `iBTL lrV2`, `iJTL lrV2`, IN-C contract `RtIncL lrV2`, bounded by v1's `hLaterJ_inst` right-hand
  side with `XwLS`). New named premises vs v1: the salted fits `32 + 8·lanes ≤ L` for W2, W3, BASE and BASE's mask
  (public geometry; they hold at `L = 2^20`, `CenLatJSJ.fitsS_2p20`). No premise carries a conclusion; constant
  unchanged.

### Item 3 survey (first rung): where the authenticator enters `FirstJointJCov`

Leaf closure of `hFirstJ_inst_tight` (computed from the tree): 30 declarations, ~3,270 lines, dominated by two single
proofs, `firstJointOC_chain` (~1,090 lines) and `jointFirstBad_sub_ev_joint` (~1,340 lines). `jcAuthOC` occurs only in
`jcSrcColsOC` (line 1027) and four facts about it: its run (`jcAuthOC_run`: `= authenticate`), its bound
(`jcAuthOC_bounded`), `sqCount_jcAuthOC` (a leaf query is never a squeeze) and `jcAuthOC_openQs_mem` (an accepted
column's Merkle queries are in its log). So the generic route is an **authenticator contract** for `au : TwRung.AuOC L`
with those four facts as fields (each a public property of the authenticator, provable for `auLeaf lrV2OC.oc` from
`QLTree`; none a conclusion), then `jcSrcColsOCA au`, `firstJointOCA au`, and the two big proofs restated against the
contract. The two big proofs exceed 800 lines each; plan: split each at its top-level `have` blocks into lemmas
(one file per proof, two parts each), so each committed file stays near 800 lines.

Gate sred-g31 PASSED (1511 source modules, 694 witnesses, AXIOMS OK 1427 modules / 51,100 declarations; output SHA-256
`7c4fc6e7e7a5069bf33d9676746b1271f13490aad2191ba7d945b1956764ce00`), commit `7b6903b15` (`CenLatXSJ`, `CenLatJSJ`),
root imports (root builds, sred-b28). Item 2 (later rungs at S) is DONE: `CenLatJSJ.hLaterJ_instS` is the twin of
`LaterJointJ.hLaterJ_inst` at J7's rule-`lrV2` families.

## Plan for the next session (replaces the session-17 plan)

1. Item 3, the first rung, generic in `au : TwRung.AuOC L` (survey above): an authenticator contract structure (run =
   `authenticateR lr`, bound, `sqCount = 0`, open-query membership at the rule's encoding) with its instance at
   `auLeaf lrV2OC.oc`; then `jcSrcColsOCA`, `firstJointOCA`, `firstJointOCA_chain` and
   `jointFirstBad_sub_ev_jointA` (split at top-level `have`s into ~800-line files), `joint_first_of_runTrace` at
   `iJTL lrV2` (via `CenVerSJ.iJTL_verify`), `hFirstJ_inst`/`hFirstJ_inst_tight` at S using `CenSrcSJ.jointSrcVS`,
   `srcColsS_link`. The twin generator (`twin.py`, `gen.py`, `stwin.py`) is saved in the coordinator's private tools folder (`sred-twin-tools`, outside the repo); its internal paths name this session's scratch folder, so repoint them before reuse.
2. Item 4: `J7CensusTS` (twin of `CenDataJT.J7CensusT`: `iRL lrV2`/`iJTL lrV2`, `hFCen` at `replayR lrV2`/
   `verifyBaseR lrV2` and `LaterFactsES`, `hPre_w2` at `Vw2AS`, `hX` at `jointSrcVS`, plus the four salted fits),
   `jcs_census_bound_J7_tight`'s twin, `cenJL_le` at `RunG.εCenJ qa`; post the interface for J7.
3. Item 5: the final theorem at SU through `TwinJTTS.jDeployedSU_verifyH_closed_TT_εJB` + `hExt_le_farSU` +
   `jfa_far_adaptS`; post its premise list.

## Session 19

Merged `claude/seal-j7` (`4a2230580`, sj7 gates g37-g39) at `ee25b48b4`; the main line had nothing new for this lane.

### Item 3 (first rung at S): the authenticator contract and the layer restated against it

- `JRunSoundClosure/CenAuSJ.lean` (gate sred-g32, commit `0df98de43`): **`AuContract au lr oq`**, four fields, each a
  public property of the authenticator: `run_eq` (the run is `authenticateR lr`), `bounded` (`2 + codeLog`), `noSq`
  (no query has the squeeze length `47`, so a leaf query is never a squeeze), `openQs_mem` (an accepted column's
  Merkle queries `oq` are in its log). `OqF`, `oqV1` (v1's `merkleEncV` openings), `oqS` (the salted `encS`
  openings). Instances: **`auContract_S`** at `auLeaf lrV2OC.oc` / `lrV2` / `oqS`, **`auContract_v1`** at `jcAuthOC`
  / `lrV1` / `oqV1` (cross-check). Generic helpers `auLeaf_run`, `auLeaf_bounded`, `auLeaf_noSq` (any `LeafOC`),
  `climbQs_encS_eq` (the salted climb queries are v1's), `jcAuthOC_openQs_memA`, `sqCount_au`. Failure control:
  `auTrue` (accept everything, no query) violates the contract.
- `CenFjOCSJ.lean` (sred-g32): `jcSrcColsOCA`, `firstJointOCA`, `jfCheckVA`, `jfCheckOCA` and their run / bound /
  squeeze-count / chain lemmas, generic in `au` under the contract. Counts are v1's (`22` per column, `7500`, `626`,
  `8700`, `680`).
- `CenFjChSJ.lean` (gate sred-g33, commit `8c7d57dd5`): `firstJointR_decompose`, **`firstJointOCA_chain`** (v1's
  chain-segment theorem, the Merkle-query clause now `∀ o ∈ fr.cols, ∀ v ∈ oq tags G sJ o.pos o.col, v ∈ srcLog`).
  File ~1,060 lines: the chain proof (~890 lines) is one tactic block whose bullets all read ~80 local facts; not split.
- `CenFjBadSJ.lean` (sred-g33): `BadBindT`, `BadFirstT`, `fBindT`, `fFirstT`, `firstTauMT`, `badBindT_prob_le`,
  `badFirstT_prob_le`, `wideHit_badBindT_prob_le`, `wideHit_badFirstT_prob_le`: generic in the extracted tables
  (`Vt`, `Ut`, `Vw` parameters; at S `jointSrcVS`, `jointSrcUS`, `Vw2AS`); per-query constants v1's.
Gate sred-g34 PASSED (1524 source modules, 707 witnesses, AXIOMS OK 1440 modules / 51,440 declarations; output
SHA-256 `776326de65f8fb96f2727cc647c1c26b711d6c8c920a0194352b7fb67a6c2036`), commit `0d5072772` (CenFjEvSJ, CenFjSubSJ,
CenFjInstSJ, CenCenSJ, CenCenTSJ, and CenFjChSJ's squeeze filter rewritten at v1's matcher), root imports `80fb3bc26`
(root builds, sred-b50). Item 3 is DONE.

- `CenFjEvSJ.lean`: `Ev_jointS`, **`ev_jointS_prob_le`** (v1's right-hand side, `xEvS_bound`), `gYP_joint_w2AS`,
  `firstJoint_w2_recvS`, `JointFirstBadS`, **`joint_first_of_runTraceS`** (through `iJTL_verify`,
  `jointVerifyXR_ok_iff`, `firstJointR_eq_some_iff`), `hFirstJ_of_coverS`.
- `CenFjSubSJ.lean`: **`jointFirstBad_sub_ev_jointS`** (v1's 1,338-line proof at S; the column link through
  `srcColsS_link` with the contract's `oqS` membership).
- `CenFjInstSJ.lean`: **`hFirstJ_instS`** (`≤ qa·2^-100 + 2^-95`) and **`hFirstJ_inst_tightS`**
  (`≤ qa·fjQ·2^-128 + fjC·2^-128`), at `iRL/iBTL/iJTL lrV2`, `RtIncL lrV2`, `W2GoodJS`, X at `jointSrcVS`.
  New named premises vs v1: the salted fits `32 + 8·lanes ≤ L` for the joint source and W2 (hold at 2^20).

### Item 4 (census at S), part 1

- `CenCenSJ.lean` (sred-g34): **`jcs_census_bound_J7_tightS`**, twin of `KnowJT.jcs_census_bound_J7_tight`: the
  census link, `hFirstJ_inst_tightS`, `hLaterJ_instS`, `jopen_bound` at `W2GoodJS`. Constant v1's.
- `CenCenTSJ.lean` (sred-g34): **`J7CensusTS`** (twin of `CenDataJT.J7CensusT` at the rule-`lrV2` families; the salted
  fits for the joint source, W2, W3, BASE and BASE's mask are structure PARAMETERS, replacing v1's `8·lanes ≤ L`
  fields) and **`cenJL_le`**: `Pr[RunAcc ∧ ¬ CensusOK … ev X] ≤ RunG.εCenJ qa` at `iRL/iBTL/iJTL lrV2` (the `hCen` of
  `TwinJTTS.jDeployedSU_verifyH_closed_TT_εJB`). Interface posted for J7.

### Deviations (file size)

`CenFjChSJ` (1,057 lines) and `CenFjSubSJ` (1,469 lines) each hold one v1 proof (~890 and ~1,340 lines) restated; the
proofs are single tactic blocks whose parts read ~80 local facts (the chain's `let`s and `obtain`s), so a split at a
top-level `have` needs lemma statements carrying that context. Not split this session; both are gated and committed.

## Plan for the next session (replaces the session-18 plan)

1. Item 5, the final theorem at SU: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …) (q·2^-100 +
   2^-95)` from `TwinJTTS.jDeployedSU_verifyH_closed_TT_εJB` (J7's `vd` bundle a named input; `hCen` from
   `CenCenTSJ.cenJL_le` at a `J7CensusTS`, with `hev`/`hX` matching `d.ev`/`d.X`), `JDeployedSUX.hExt_le_farSU`
   (extractor `extSU`), `FarAdSJ.jfa_far_adaptS` (far case, `nD ≤ 15,104` per session 17), `ConstJB.εJB_le_d105`. The
   v1 route (`J7DeployedSoundness.jDeployed_knowledgeSound_d105`) uses `hStmtReduce`/`hExtractSound`; at SU these
   must come from the fixed-statement reduction of the adversary's statement choice (J7's `vd` per statement) and
   `hExt_le_farSU`: survey which of the two J7 already supplies before writing. Post the premise list.
2. Optional: split `CenFjSubSJ` (hP8 and the four telescope cases as lemmas) and `CenFjChSJ`.


### Lessons (Lean)

- Inline `match` lambdas elaborate to a matcher auxiliary of the module they are written in (`<decl>.match_n`); within
  one module identical matchers are shared, across modules they are not. A twin that restates a v1 statement with an
  inline match then fails `rw` against v1 lemmas (instances transparency does not unfold matchers), e.g. the squeeze
  filter `fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false`. Fix used: write the v1 matcher
  explicitly, `FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false)`
  (with `set_option linter.auxLemma false`), or close with `<;> rfl` after `rw` (default transparency).
- `jointSrcVS` does not take `U`; `K` is implicit and must be given (`(K := K)`) where no expected type fixes it.
- Ambiguity `halvesEquiv` (`Exec` vs `FirstJointJCov`): qualify as `FirstJointJCov.halvesEquiv`.

## Session 20

Merged `claude/seal-j7` (`96812cb79`: `RungFitJ`, `RunFaJ`, `RunPassJ`, `RungGJ`, `HpfxTJ`, sj7 g40-g42) at `7b81ed0b9`;
the main line had nothing new.

### Item 5: the final deployed theorem at SU

Gate sred-g35 PASSED (1533 source modules, 716 witnesses, AXIOMS OK 1449 modules / 51,709 declarations; output SHA-256
`604ad8f4a5fbeff023db83d6b0ce50d53481c6aa8ff4fc4cf0336059246378aa`), commit `3e5d3918c`, root imports `9e041e3a3`
(root builds, sred-b55).

**`FinalSJ.jDeployedSU_knowledgeSound`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …)
(fun q => q·2^-100 + 2^-95)`. No `hStmtReduce`, no `hExtractSound`.

How the two premises are replaced:
- **Statement choice**: J's run relation is taken at S's families READ AT THE PROVER'S OWN STATEMENT
  (`FinASJ.aF f (aProj s0 A)`, `f ∈ {sES, sRS Ics, sBS, sIS, sBTS, sJTS}`), so the run bound applies to the adaptive
  prover directly; acceptance gives `RunAcc` there pointwise (`FinASJ.aRunAccS`). No reduction to a fixed statement.
- **Extraction**: `JRunSoundX` with the run relation `True` (it never enters `KnowledgeSound`), extractor
  `JDeployedSUX.extSU`; per prover the bad event splits into `verify ∧ ¬ JRelD` (run bound) and
  `verify ∧ JRelD ∧ ¬ JRelX` (`hExt_le_farSU`, `hJ` from `planesOk_of_jrelD`), then the far case. So finding 8
  (`Jrel` fixed before the prover) is moot: every relation datum (`X`, `b4`, `InSat`, `OutSat`) may depend on the prover.

Files (all under `JRunSoundClosure/`):
- `RunGBSJ.lean`: `haccJGB`, `jrunRelGB`, **`jrunClosedGQ`**: J7's generic chain (`RunG`) for a prover of ANY output
  type `β`, free run frames `segs`, and `qa < 2^100` (`hq64` replaced by `bV + nV + 1 ≤ 2^63`; bound gains `3·qa·u`).
- `BundleSJ.lean`: **`J7DataTQ`** (J7's `J7FixedStmtVerifyDataTT` with `β`, `segs`, `vOC : β → OC`, `hV` in place of
  `hq64`; every other field identical), **`jrunTQ_le`**, **`jrunTQ_le_εJB`** (`≤ εJB 3909225842 qa + 3·qa·u` given the
  census term `≤ εCenJ qa`), **`J7DataTQ.ofTT`** (any TT bundle with `bV + nV + 1 ≤ 2^63` is a TQ bundle).
- `FinASJ.lean`: S's statement-indexed families, `aF`, `aSg`, `acc_split`, **`aRunAccS`**, **`FarFactsS`**
  (`jfa_far_adaptS`'s premises at S's families as one structure of public facts), **`farSU_le`**
  (`Pr[verify ∧ ¬ CloseInJS] ≤ jfxEpsFarD (q + 15,719)`), **`foldSU`**.
- `FinalSJ.lean`: `sOfA`, `tokA`, `ZA`, `ClA`, **`InSatA`**, **`OutSatA`**, `jDeployedSU_opensOut_acc`, **`badSU_le`**,
  **`jDeployedSU_knowledgeSound`**.

Numbers: `εJB 3909225842 q + 3q·u + jfxEpsFarD (q + 15,719)` = `q·43,433,391·u + 7,163,982,166·u ≤ q·2^-100 + 2^-95`
(`foldSU`; constant ≈ `2^-95.26`, margin `1,425,952,426` units; per query `225,002,065` units of margin). No FOR VICTOR.

### Premise list of `jDeployedSU_knowledgeSound` (posted on the log)

| premise | class |
|---|---|
| `Lq`, `hL20 : 2^20 ≤ Lq` | public fact |
| `R`, `hR`, `hWeights`, `hIn`, `hOut` | public fact |
| `cfg : JDeployedConfigS`, `dBase`, `rJ tJ rB tB` | public fact (configuration / prover data; theorem holds for all) |
| `hs`, `hL` (domain decode and length) | public fact |
| `Ics : ∀ s, RtIncL lrV2 … (gIn (cfg.pubAt s)) prt` | public fact (S's IN-C contract; `RtIncLJ.shdP_IinR` builds it) |
| `K'`, `U`, `π`, `ev`, `SrcC`, `FP`, `vOC`, `s0` | bundle field (parameters of J7's bundle) |
| `Xf A`, `b4f A` (per prover) | bundle field (census pin `hX`; J7's `jcBi4R`) |
| `hPb : (jb4Base (b4f A) k).Pb = jcPbJ hR k` | bundle field (pin; `rfl` at `jcBi4R`) |
| `vd : ∀ q A, A.Bounded q → q < 2^100 → J7DataTQ …` at `aF … (aProj s0 A)` | bundle |
| `hCen : ∀ q A, … → Pr[RunAcc ∧ ¬ CensusOK] ≤ εCenJ q` at the same families | **other** (FINDING 24) |
| `ff : FarFactsS` | public fact (S verifier code facts, `KeySep`, IN-C canonicity, count; S instance open) |

`tablesOk` does not occur. Rekey predicate: not fixed by the theorem; `Rm` is a field of the bundle (J7's choice,
`RmPins` or `rekeyR`), and the census's `Rcen` is its own field; both stay parameters. Coordinator ruling on J7's
FINDING 23: `Rm := fun _ => false` everywhere; J7b's constructor fixes it, the final theorem keeps `Rm` a bundle field.

### FINDING 24 (renumbered by the coordinator; 23 is J7's rekey finding; ruling: ACCEPTED, the lift is this lane's): the census term at the prover's statement and `q < 2^100` is not built at S

`CenCenTSJ.cenJL_le` bounds the census term at a FIXED statement (`iEH (entryAt … s)`, prover of frames only) and asks
`qa ≤ 2^64`, `qaLater + nVCen + 1 ≤ 2^64`, `TV ≤ 2^64`. The final theorem needs it at `aF … (aProj s0 A)` for every
`q < 2^100`; it is the premise `hCen` (a probability bound, so class "other"). Options: (a) port v1's adaptive lift
(`EvJointA`, `CenFirstA`, `CenLaterA`, `CenA`: `ev_joint_freeze`, the uniform `hPreM`/`hPreW`) onto S's census pieces
(`CenFjEvSJ`, `CenFjInstSJ`, `CenLatJSJ`, `CenCenSJ`) with the q100 later-rung units (`QUnitsJ.laterJ_units_q100`):
2-3 sessions, this lane. Note: v1's adaptive census bound carries an extra `qa·u` (`CenA.J7CensusA.bound`); with it the
per-query units become `43,433,392`, still under `2^28`, so `hCen`'s target would widen to `εCenJ q + q·u` and
`foldSU` gains one unit: no constant change. (b) none cheaper: a fixed-statement census does not bound the adaptive
event (a union over statements).

### Notes for J7

- The bundle the final theorem consumes is `BundleSJ.J7DataTQ` at the families `FinASJ.aF f (aProj s0 A)` with
  `β := ClsStmt Hdr × JFrames`, `segs := FinASJ.aSg (aProj s0 A)`, `vOC : ClsStmt Hdr × JFrames → OC …` (the replay
  pass may read the statement: at S `vOCJsTG … (cfg.pubAt o.1) … o.2`), `InSat := FinalSJ.InSatA …`,
  `OutSat := FinalSJ.OutSatA …`, `ix := jcIxJ`, and `hV : bV + nV + 1 ≤ 2^63` in place of `hq64`. A constructor of
  `J7FixedStmtVerifyDataTT` at a fixed statement does not give it (`J7DataTQ.ofTT` covers `β = frames` only).
- `FarFactsS` is the far case's public-fact interface at S (twin of `FarDepJ`'s instantiation): my lane's next item.

## Plan for the next session (replaces the session-19 plan)

1. `FarDepSJ`: construct `FinASJ.FarFactsS` at S's deployed families (`RtIncLJ.shdP_IinR`, `jRtI` at `iRL lrV2`,
   `InNdSJ.jInNd_S`, `jIncSqs_S`, `jIncSq_S`, `jIncLen_S`), leaving only `KeySep`, `hcan` as public premises.
2. FINDING 24 (a): the adaptive census at S, `qa < 2^100` (`CenAS`: freeze bridge, `hFirstJ_A` / `hLaterJ_A` twins at
   S); then `hCen` disappears.
   If the lift adds a per-query term `q·u`, post the exact `u`: the condition is `43,433,391 + u ≤ 2^28 =
   268,435,456` units per query; if it does not fit, FOR VICTOR. (v1's `CenA` adds `u = 1`.)
3. Optional: split `CenFjSubSJ` and `CenFjChSJ`.

FarDepSJ survey (for item 1): twins needed of `FarDepJ.jRtIV` at `iRL lrV2` (with `RtIncLJ.jInc_opsR` for the
`hin` field), of `iR_pos`/`iR_decodeIn`/`iR_state` at `iRL lrV2` (check `FamLJ`), of `icsD`/`icsD_pX`/`icsD_rows`/
`icsD_nIn` from `RtIncLJ.shdP_IinR`/`OpXCSJ.shdP_IinR_pX`, and the decoder bound from `InNdSJ.decInJS_bounded_S`
(`14,080 ≤ 15,104`, so `hcount` holds). Public premises left: `KeySep`, the header fits `hhf`, the decoder's canonicity
`hcan`.


## Session 21 (resumed by the coordinator's ruling; stopped near the context limit)

Record-only commit `0038bb4e6` (FINDING 24 renumbered; ruling ACCEPTED). No new Lean this session: the context was
too close to its limit to start `FarDepSJ` safely. Survey for it (read-only):
- available: `RtIncLJ.shdP_IinR` (S's IN-C contract, `nIn = 1`, `pX.rows = 6`, `shdP_IinR_nums`),
  `OpXCSJ.shdP_IinR_pX` (`RkPcsAtL … ogEp`), `RtIncLJ.jInc_opsR` (for `JRt.hin`, needs `JIncShaped`), `InNdSJ`
  (`decInJS`, `decInJS_run`, `decInJS_bounded_S`: `14,080`; `jIncLen_S = 602`, `jIncSqs_S`, `jIncSq_S`);
- to write: `jRtIVL` (twin of `FarDepJ.jRtIV` at `iRL lrV2`, `hin` via `jInc_opsR`), `iRL_state`/`iRL_pos`/
  `iRL_decodeIn` (twins of `VInJ.iR_state`/`iR_pos`/`iR_decodeIn`; expected by unfolding `FamLJ.iRL`), `icsDS`
  (twin of `FarDepJ.icsD` from `shdP_IinR` read at `gIn (cfg.pubAt s)`, via a `rtIncG` twin for `RtIncL`), then
  `farFactsS_dep : FarFactsS …` at `Vi := S's viD`, `prt := S's pD`, `Ics := icsDS`, `decO s := decInJS …`,
  `nD := 15,104` (or `14,080`), `posO := posOC`, `nP := 2`; `hcount`: `1 + 8 + 2 + 14,080 + 2 + 602 ≤ 15,719`.
  Public premises left: `KeySep`, the header fits `hhf`, the decoder's canonicity `hcan`. Note: `FarFactsS` takes `Ics`
  as a parameter, so the final theorem's `Ics` must then be instantiated at `icsDS` (a public contract), which J7b's
  bundle must use too.

## Session 22

Merged the main line (`3a06909a6`: `JDeployedConstsJ`, the J config export; root-import conflict kept both sides) at
`e07748af6` and `claude/seal-j7` (record only) at `e478b6ec3`; `claude/seal-j7b` had nothing new.

### Item 1 (gated sred-g36): `FarDepSJ`, `FarFactsS` at S's deployed configuration

Gate sred-g36 PASSED (1535 source modules, 718 witnesses, AXIOMS OK 1451 modules / 51,907 declarations; output SHA-256
`ba0a970fecaa9a397f631b6f15141b3c5e886d1d77a1bf5245f7792e5611191b`), commit `a87c7d9a7`, root import `f640b1a8f` (root
builds, sred-b57). Then merged `claude/seal-j7` (`f530d388b`, sj7-g44: `BatFstJ` etc.) at `b4c23231b`.

`JRunSoundClosure/FarDepSJ.lean`:
- `viDS`, `pDS` (S's IN-C verifier `shdP_incVR lrV2 …` and profile at the deployed configuration), `pubAt_inputS`
  (`rfl`); `rtIncGL`; **`icsDS hL20 cfg s : RtIncL lrV2 L (fun _ => viDS cfg) (fun _ => gIn (cfg.pubAt s)) (pDS cfg)`**
  (S's deployed IN-C contract, `shdP_IinR` read at `gIn (cfg.pubAt s)`; `Ics` is fixed to it, posted for J7b).
- `iRL_state`, `iRL_pos`, **`iRL_decodeIn`** (the rule-`lr` record's decoder is `InNdSJ.decInJS lo`'s run, any `lo :
  LeafOC lr L`); `decOS`, `decOS_bounded` (`14,080`).
- **`jRtIVL`** (`FarDepJ.jRtIV` at `iRL lr`, `hin` by `jInc_opsR`; generic in the leaf rule).
- `shdP_K_card` (`Fintype.card shdP_K = gP^2`, through `Nat.card`); **`keySepS`**: `KeySep cfg.P₀.stageTag cfg.key`
  from `cfg.hkeys` alone (the pinned v2 keys; `decide` on the literals): `KeySep` is no longer a premise.
- `JHdrPinS hw` (shape, parameter line and chunk words are `JDeployedConstsJ`'s), `hdrLensS` (`88`, `2,469`, `56`),
  **`hhf_of_pinS`** (`2,761 ≤ 2^20`); `hsDomS`, `startLenDomS`, `hs_of_domS`, `hL_of_domS` (the exported run domain
  gives `hs` and `hL`).
- **`farFactsS_dep`** (`FarFactsS` from `hL64`, `hhf`, `hcan`) and **`farFactsS_pin`** (from `hL64`,
  `cfg.domain = jRunDomainBytes`, `JHdrPinS cfg.hw`, `hcan`). Count `1 + 8 + 2 + 14,080 + 2 + 602 = 14,695 ≤ 15,719`.
- Non-vacuity: exported header fits at `2^20`, the count, `KeySep` at the pinned v2 tag/key; failure controls
  `fx_keySep_fails` (run key = column key), `fx_hdr_over` (`2^11`).
- Lean lesson: `rw [← Fintype.card_congr (Equiv.ofBijective _ shdP_hbij), Fintype.card_prod, ZMod.card]` ran past
  32 GiB (killed twice); `Fintype.card_eq_nat_card` + `Nat.card_congr` + `Nat.card_prod` + `Nat.card_zmod` takes 13 s.

So `ff` reduces to the public premises `Lq < 2^64`, the two pins (domain, header words; checked against the export)
and `hcan` (the IN-C decoder's canonicity, accepted public premise). `KeySep` is discharged.

Note (not a finding; for the coordinator): the export's `jStartMsgLen = 22 + domain_len = 96`, while the model's
`startMsg domain = "hashline-v1/" ‖ domain` has `12 + 74 = 86` bytes (`startLenDomS`). Either the export counts a
framing the model omits or the model's transcript start differs from the Rust's `Transcript::new`; worth a check by
whoever owns `ExecTranscript` (it does not affect `hs`/`hL`, which are proved at the model's message).

### Coordinator ruling J7b-2 (received this session): option (a), the lc-generic restatement is this lane's

The bundle's per-block side (`BAcc`, `JBlockAcc`, `JAccW`, every `ev*`, `JcBrH`) is fixed to v1's block verifier
(`towerVerify` with v1's `laterChain`). J7b defines `towerVerifyG`/`towerStepG`/`jBlockVerifyG` (later chain `lc` a
parameter), `JBlockAccG`, `JAccWG`, `BAccG`, `ev*G`, `JcBrHG` in SB files and posts their signatures; NOT yet posted
or gated at the end of this session. Survey of this lane's part (read-only): `BridgeH/Run.lean` (`jcEvB`, `JcBrH`,
`jcNoEndH`, `jcCovB`, `jcCovI`, `jrun_knowledge_H`; `jrun_union` is event-generic and needs no twin), `RunG.lean`
(`haccJG`, `jrunRelG`, `jrunClosedG`), `RunGBSJ.lean` (lines 111, 220, 365, 384 read `JcBrH`/`evFirst`),
`BundleSJ.lean` (195 `hBr`, 229 `evFirst`), `FinalSJ.lean`. Each gains `lc`; the v1 instance by `rfl`.

## Plan for the next session (replaces the session-20 plan)

1. Merge `claude/seal-j7b` when its J7b-2 base objects are gated; then restate generic in `lc`: `jcEvBG`, `JcBrHG`,
   `jcNoEndHG`/`jcCovBG`/`jcCovIG`, `jrun_knowledge_HG` (BridgeH/Run twin, own file), `haccJGG`/`jrunRelGG`/
   `jrunClosedGG` (RunG twin), `RunGBSJ`/`BundleSJ`/`FinalSJ` twins (`J7DataTQG`, `jDeployedSU_knowledgeSoundG`) with
   `_eqV1 : … (laterChain H) = v1 := rfl` checks; instantiate at `lc := laterChainR lrV2`. Post the new bundle type for
   J7b/J7.
2. FINDING 24 (adaptive census at S): `EvJointAS` (M-generic twins of `CenFjBadSJ.wideHit_badBindT_prob_le`,
   `wideHit_badFirstT_prob_le` and `CenFjEvSJ.ev_jointS_prob_le` for a prover of any output type, exactly as
   `EvJointA` does for v1, then `ev_jointMS_congr`, `ev_jointS_freeze`), `CenFirstAS` (`hFirstJ_AS`, `hlink_AS` from
   `hFirstJ_inst_tightS`), `CenLaterAS` (`hLaterJ_AS` from `hLaterJ_instS`), `CenAS` (`J7CensusAS`, `.bound` at the
   `aF … (aProj s0 A)` families of `FinASJ`). Expected added per-query term `u = 1` (v1's `CenA` adds `qa·u`):
   `43,433,391 + 1 = 43,433,392 ≤ 2^28`; to be confirmed by the proved bound. ~1,300 lines, 2 sessions.
3. The final theorem with `ff := FarDepSJ.farFactsS_pin …`, `Ics := FarDepSJ.icsDS hL20 cfg` and `hCen` from item 2;
   premises then: public facts (incl. `Lq < 2^64`, the domain and header pins, `hcan`), the bundle, `tablesOk` if needed.

Coordinator answer on the start-message note: the model matches the deployed code (`b"hashline-v1/" || domain`,
`12 + domain_len = 86` bytes, `transcript.rs` `new` and `new_tagged`); the exporter's `22 + domain_len` formula is
wrong and is being fixed by the export owner. `JDeployedConstsJ.lean` does not carry `jStartMsgLen` into any proof
here; this lane keeps the model's `startMsg` (`startLenDomS`) and never pins it to the exported start-message length.

## Session 23 (resumed by the coordinator; reordered: FINDING 24 first, the lc restatement when J7b gates)

### FINDING 24, steps 1 and 2 (gated sred-g37)

Gate sred-g37 PASSED (1543 source modules, 726 witnesses, AXIOMS OK 1459 modules / 52,005 declarations; output SHA-256
`f3e54011492523314e4fd123def24de7a210f8a93fad9da6601c0a013f532932`), commit `433c5f79a`, root imports `3decb50b7` (root
builds, sred-b59). Then merged `claude/seal-j7b` (`6396783cd`, sj7b-g2: `SBVer`, `SBBr`, the J7b-2 base objects).

- `JRunSoundClosure/EvJointAS.lean` (twin of `EvJointA` at S): `jfCheckMA`, `Ev_jointMS` (`Ev_jointS` read through
  `M = Adv.bind PreOC`; `ev_jointS_iff_MS` is `Iff.rfl`), `jfCheckMA_bounded`, `jfCheckMA_log`,
  `wideHit_badBindT_prob_leM`, `wideHit_badFirstT_prob_leM`, **`ev_jointMS_prob_le`** (`ev_jointS_prob_le` for a
  prover of ANY output type, same bound), **`ev_jointMS_congr`**, **`ev_jointS_freeze`** (reuses `EvJointA`'s
  generic `advF`, `advF_bind`, `advF_bind_runLog`, `proverLog_bind_congr`, `wideHit_congrB`, `take_split3`).
- `JRunSoundClosure/CenFirstAS.lean` (twin of `CenFirstA` at S): `aRS`, `aBTS`, `aJTS` (S's run record and towers at
  the prover's statement; `AdaptRelJ.aE`, `aB`, `aI`, `aSegs` reused), `xJS` (`jointSrcVS` table of a composed prefix
  computation), **`hFirstJ_AS`**: `Pr[RunAcc ∧ W2GoodJS ∧ some wide site false of xJS … (A.bind PreOC)] ≤
  qa·fjQ·u + fjC·u` for `qa < 2^100` (pointwise `joint_first_of_runTraceS` + `jointFirstBad_sub_ev_jointS` at the
  fixed statement, then `ev_jointS_freeze`; probability `ev_jointMS_prob_le` + `jointFirst_tight_le_q100`), and
  **`hlink_AS`**. Named inputs as at v1 (`hPreM`, `hPreW` at every statement with `Vw2AS`, `hPre_no_trace`, `htg`,
  `hkJ`, `hnL`). **The first rung adds no term** (v1's `fjQ`, `fjC`).

### Lean lessons (also for the shared rules)

- `rw [← Fintype.card_congr (Equiv.ofBijective _ shdP_hbij), Fintype.card_prod, ZMod.card]` for `Fintype.card shdP_K`
  ran past 32 GiB twice (session 22); `Fintype.card_eq_nat_card`, `Nat.card_congr`, `Nat.card_prod`, `Nat.card_zmod`
  took 13 s. Prefer `Nat.card` for the card of a concrete extension field.
- A zsh unquoted heredoc (`<<EOF`) ran backtick spans in a Python patch as commands; use `<<'EOF'` and pass paths as
  arguments.

## Plan for the next session (replaces the session-22 plan)

1. FINDING 24, step 3: `CenLaterAS.hLaterJ_AS`, the adaptive twin of `CenLatJSJ.hLaterJ_instS` exactly as
   `CenLaterA.hLaterJ_A` is of `LaterJointJ.hLaterJ_inst` (families `aE`/`aRS`/`aB`/`aI`/`aBTS`/`aJTS`/`aSegs`;
   `advF A = Ar.bind (ret ∘ fk)`; `hAccF` by `simp only [RunAcc, advF_run]`; `joint_later_of_runTraceS` at the
   prover's statement; `htg`, `hnL`; `hF` stated at the adaptive run).
2. Step 4: `CenAS` (`J7CensusAS`, `.bound` via `jopen_bound` of `hFirstJ_AS`, `hLaterJ_AS`, `hlink_AS`, in the q100
   later-rung form of `QUnitsJ.laterJ_units_q100`); evaluate the added per-query term u (v1's `CenA` adds `qa·u`, so
   u = 1 is expected: `43,433,391 + 1 ≤ 2^28`); then restate at `FinASJ.aF … (aProj s0 A)` (`Vs := cfg.pubAt`,
   `Ics := FarDepSJ.icsDS hL20 cfg`) so it discharges `FinalSJ`'s `hCen` (target `εCenJ q`, or `εCenJ q + q·u` with
   `foldSU` re-proved at `43,433,392`).
3. The `lc`-generic restatement (ruling J7b-2): J7b's base objects are gated and merged (`SBVer`: `LaterCh`,
   `towerVerifyG`, `jBlockVerifyG`, `JBlockAccG`, `BAccG`, `ev*G` with `LC : (HIn → Dig) → LaterCh`; `SBBr`: `JcBrHG`,
   `jcEvBG`, `jBr_of_hdrG`, `iBTL_eqG`); restate `BridgeH/Run` → `RunG` → `RunGBSJ` → `BundleSJ` → `FinalSJ` over `LC`.
4. The final theorem with `ff := farFactsS_pin`, `hCen` discharged, `lc := laterChainR lrV2`; post the premise list.

## Session 24 (the coordinator's order: the lc restatement first, then FINDING 24 steps 3-4, then the final theorem)

Merged `claude/seal-j7b` (`cdda849e4`, sj7b-g3: `SBTrace`) at `0da240bbe`; the main line and `claude/seal-j7` had
nothing new.

### Item 1 (gated sred-g38): the lc restatement (ruling J7b-2 (a))

Gate sred-g38 PASSED (1550 source modules, 733 witnesses, AXIOMS OK 1466 modules / 52,231 declarations), commit
`a086f71b9`, root imports `7aadc4939` (root builds, sred-b63). Posted on the log with the exact type.

Survey result: the final theorem's chain does NOT go through `BridgeH/Run.jrun_knowledge_H` or `RunG` (RunGBSJ
re-proves them); the v1-dependent declarations reachable from `FinalSJ.jDeployedSU_knowledgeSound` are the window
predicates (`RelInst.jwGood` → `RelInstB.jwGoodB` → `CBStW.jwGood4` → `CBBind.jwGood5` and their lemmas,
`BindEvJ.bindJ_cover`), `FinJ4`'s composition at one oracle, `JRunSound.jAccW_io`, `RunGBSJ`, `BundleSJ`, `FinalSJ`.
All restated over `LC : (HIn → Dig) → LaterCh` (first explicit argument), proofs the originals' (generated by
substitution), reading the acceptance only through `jAccWG_of`, `jblock_coverG`, `jblock_cover_ioG`,
`jBlockVerifyG_ok`:
- `WinLG.lean`: `jAccW_ioG`, `jwGoodG`, `jwGoodBG`, `jwGood4G`, `jwGood5G`, `jwGood_of_goodBG`, `jwGoodB_of_good4G`,
  `jwGood4_of_good5G`, `cb5_bind_coverG`, `cb5_first_coverG`, `bindJ_coverG`, `JcBrHAtG`, `jcNoEndAtG`,
  `jcCovBAtG`, `jcCovIAtG`, `jrelD_of_goodAtG`, `jrelD_of_good5AtG`, `jcBrHAt_of_baseG`; v1 checks `jcBrHAt_eqG`
  (`rfl`), `jwGood5_eqG` (`rfl` per window).
- `RunLG.lean`: `haccJGBG`, `jrunRelGBG`, **`jrunClosedGQG`**.
- `BundleLG.lean`: **`J7DataTQG LC …`** (BundleSJ.J7DataTQ's fields with `hBr : JcBrHG LC …` and `hcFirst … hcIO` at
  `evFirstG LC … evIOG LC`), `jrunTQ_leG`, `jrunTQ_le_εJBG`, `J7DataTQ.toGV1` (v1 bundle → `J7DataTQG laterChain`,
  `{ vd with }`).
- `FinalLG.lean`: `badSU_leG`, `jDeployedSU_knowledgeSoundG` (any `LC`), **`jDeployedSU_knowledgeSoundR`**
  (`LC := laterChainR lrV2`).
Not restated (not on the final theorem's path): `BridgeH/Run.jrun_knowledge_H`, `RunG.jrunClosedG`.

### Items 2-3: FINDING 24 steps 3-4 and the final theorem (gate sred-g39)

Gate sred-g39 PASSED (1553 source modules, 736 witnesses, AXIOMS OK 1469 modules / 52,406 declarations; output
SHA-256 `3505adbf54ed02dc4b019134ff6b41a8a7b35f079c38c6e2a531fab4642df87d`), commit `6ab647c7f`, root imports in the
next commit (root builds, sred-b65).


- `CenLaterAS.lean`: **`hLaterJ_AS`** (twin of `CenLaterA.hLaterJ_A` from `CenLatJSJ.hLaterJ_instS`; no added term).
- `CenAS.lean`: **`J7CensusAS`** (CenA.J7CensusA at S; salted fits `hr hL2 hL3 hLB hLm` parameters, as CenCenTSJ),
  **`J7CensusAS.bound`**: `Pr[RunAcc ∧ ¬ CensusOK] ≤ (qa·fjQ·u + fjC·u) + (qa·capLJ·u + (bLJ + 18)·u + qa·u)` for
  `qa < 2^100`. **The exact added term is `u = 1` unit per query** (`qa·2^-128`, from `QUnitsJ.laterJ_units_q100`),
  i.e. `εCenJ q + q·2^-128`. Check: `43,433,391 + 1 = 43,433,392 ≤ 2^28 = 268,435,456` (`FinalCSJ.units1`). Fits:
  no FOR VICTOR. The fixed part is unchanged (constant ≈ `2^-95.26`).
- `FinalCSJ.lean`: `units1`, `foldSU1`, `jrunTQ_le_εJB1G`, `badSU_leC`, `fit*S` (geometry at `2^20 ≤ Lq`),
  **`cenSU_le`** (the census term at `FinASJ.aF … (aProj s0 A)`, `Vs := cfg.pubAt`, `Ics := icsDS hL20 cfg`, from
  `J7CensusAS.bound`; this discharges `hCen`), **`jDeployedSU_knowledgeSoundF`**.

Premise list of `FinalCSJ.jDeployedSU_knowledgeSoundF` (`KnowledgeSound (classifyModelP R)
(jDeployedShieldProtocolSU …) (q·2^-100 + 2^-95)`):

| premise | class |
|---|---|
| `Lq`, `hL20 : 2^20 ≤ Lq`, `hL64 : Lq < 2^64` | public fact |
| `R`, `hR`, `hWeights`, `hIn`, `hOut`, `cfg`, `dBase`, `rJ tJ rB tB` | public fact / configuration (for all) |
| `hdom : cfg.domain = jRunDomainBytes`, `hp : JHdrPinS cfg.hw` | public pin (checked against the export) |
| `hcan` (IN-C decoder canonicity) | public fact (accepted premise) |
| `K'`, `U`, `hbij` (field) | public fact |
| `π`, `vOC`, `s0` | parameters |
| `Xf`, `b4f`, `hPb` | bundle data / pin |
| `vd : ∀ q A, … → J7DataTQG (laterChainR lrV2) … jcsEv (Xf A) (b4f A) …` | bundle (J7b / J7) |
| `cd : ∀ q A, … → J7CensusAS … cfg.pubAt … (icsDS hL20 cfg) (aProj s0 A) q` | census data (instance facts) |
| `hXf : Xf A = xJS U (cd q A hA hq).tg … ((aProj s0 A).bind (cd q A hA hq).PreOC)` | pin (matrix = census table) |

Gone: `hCen`, `ff` (= `farFactsS_pin`), `Ics` (= `icsDS hL20 cfg`), `hs`, `hL` (from `hdom`), `ev` (= `jcsEv`), `LC`.
Note for J7: `hXf` asks the census data's `tg` and `PreOC` to be the same for every `q` (the bundle's `Xf A` does not
see `q`); the natural construction (public tags, a statement-reading replay) meets it.

## Plan for the next session (replaces the session-23 plan)

1. Constructors (with J7/J7b): `J7CensusAS` at S (twin of v1's census-data constructor, if one exists; else from
   `CenCenTSJ.J7CensusTS` fields lifted uniformly in the statement), and the pin `hXf`.
2. Optional: `BridgeH/Run.jrun_knowledge_H` at `LC` (not on the path).

## Session 25 (the coordinator's reassignment: construct `cd` at S, post `Xf`/`hXf`, restate the final theorem)

Merged `claude/seal-j7c` (fast-forward to `7ce2b78f5`; it contains `claude/seal-j7` `a8f01d07b` and `claude/seal-j7b`
`4b9ba368b`); the main line had nothing new.

### FINDING 25: `CenAS.J7CensusAS.hEv` is FALSE at S (so `cd` cannot be supplied as stated)

`hEv : ∀ s G, (iRL lrV2 (Vs s) (Ics s) G).evalClaims = jEvalClaims` asks a FUNCTION equality. S's run steps
(`FamLJ.iRL` = `adaptR (runStepsR …)`) read the wide claims through the executable projection
`WideExec.projectWide` (`rfl`), which refuses a well-formed census whose records are not at their own sites while
`jEvalClaims` accepts it. Proved: `CenOpAS.projectWide_ne_jEval` (the reversed 54-site fixture: `projectWide = none`,
`jEvalClaims ≠ none`), `CenOpAS.evalClaims_ne`, `FinalCSJ2.evalClaims_ne_S` (for every `cfg`, `hL20`, `s`, `G`). The
same holds at v1 (`WireVerify.runSteps.evalClaims := projectWide`): `TwinJTR`/`TwinJTB`'s `hEv` fields and
`CenA.J7CensusA.hEv` cannot be supplied either. Fix (taken): the link reads `hEv` only at an accepted trace's
`heval`, so the accept direction suffices (`hEvA`, discharged at S by `projectWide_accept`: `FinalCSJ2.evAcc_S`).
No constant change.

### Gated sred-g40

Gate sred-g40 PASSED (NONVACUITY OK 743, AXIOMS OK 1476 modules / 52,637 declarations; output SHA-256
`9938f53f7a5f8f182197a67da26f1cd32333c0996e16ce6f2fe29fd8acfe7229`), commit `f30b7c382`, root imports `81c1611c2`
(root builds, sred-b68).


- `JRunSoundClosure/CenOpAS.lean`: `cardK_of_bij` (`|K'| = gP²` from `hbij`, via `Nat.card`), **`hlink_ASa`** (the link
  with `hEvA`), **`J7CenOpS`** (`J7CensusAS` minus its public fields; `tg`, `kJ`, `nL`, `PreOC` are parameters),
  **`J7CenOpS.bound`** (`J7CensusAS.bound`'s bound, same terms: no constant change), the FINDING 25 lemmas,
  non-vacuity (accept direction on the indexed fixture; failure control the reversed one).
- `JRunSoundClosure/FinalCSJ2.lean`: `tgS cfg := cfg.P₀.towerTags`, `kJS cfg := cfg.P₀.jointKey` (pins `rfl`, NTT log
  `21` `rfl`), `evAcc_S`, `evalClaims_ne_S`, **`XfS`**, **`cenSU_le2`**, **`jDeployedSU_knowledgeSoundF2`**.

Discharged in `J7CenOpS` (no longer premises): `hcardK`, `hU` (from `vd`), `hL384`, `tg`/`kJ`/`nL` and `htg`/`hkJ`/
`hnL`, `hEv`, the fifteen code fields (`LaterCodeJ.ljCodeJ` at `ljRad`, `B = A = 2^codeLog`), `hcap`/`εmax`/`hεmax`
(`hcapJ`, `εmax = capLJ·2^-128`), `hntt` (`18 ≤ 21`), `XoCen`/`hXoB` (`XoCen := False`, `prH False = 0`; `hFCen` now
must hold on EVERY accepting run outside W2 goodness, as the J7 lane's plan had it).

`Xf` posted: `FinalCSJ2.XfS Lq hL20 R cfg U PreOC s0 A := xJS U (tgS cfg) (fit64S hL20) (fitRS hL20)
((aProj s0 A).bind PreOC)`; with the bundle at `Xf A := XfS … PreOC A`, `hXf` holds by `rfl` (gone from the theorem).

Premise list of `FinalCSJ2.jDeployedSU_knowledgeSoundF2`:

| premise | class |
|---|---|
| `Lq`, `hL20`, `hL64`, `R`, `hR`, `hWeights`, `hIn`, `hOut`, `cfg`, `dBase`, `rJ tJ rB tB` | public fact / configuration |
| `hdom`, `hp`, `hcan` | public pins / accepted premise |
| `K'`, `U`, `hbij` | public fact (field) |
| `π`, `vOC`, `s0`, `b4f`, `hPb` | parameters / bundle pin |
| `PreOC` | ONE replay function (no query bound) |
| `vd : ∀ q A, … → J7DataTQG (laterChainR lrV2) … (XfS … PreOC A) …` | bundle (J7 / J7b / J7c) |
| `co : ∀ q A, … → J7CenOpS … (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q` | open census data |

### Why `cd` is not constructed this session (the open fields of `J7CenOpS`)

No census data exists anywhere in the tree, v1 included (every v1 theorem takes `J7CensusT`/`J7CensusA` as input;
the J7 lane's record lists it as never started: no `PreOC`, no joint `JFirst`, no census window `WdCen`, no `hFCen`).
The open fields, in four groups:
1. Replay (`PreOC`, `qPre ≤ 2^25`, `hPre`, `hPre_no_trace`, `hPreM`, `hPreW`): a statement-reading replay of the run
   verifier through OUT-C returning `(tr2, root, wc, fr)` (base: `VSing.vSingOC` / `RepOC.jcRepOC`), with `hPreM`
   against every `RunTrace`. RISK: `qPre ≤ 2^25` is `FirstJointJT`'s budget; the run's replay count `bVJ` is not
   evaluated. A transcript-only replay is needed if `bVJ > 2^25`; if even that exceeds `2^25` the first-rung units
   move (would be FOR VICTOR).
2. The joint tower's first rung as a `JFirst` (`Jc`, `a₃F`, `labF`, `mw`, `tsOf`, `hp`, `heF`, `hm2`, `ht0`): a joint
   twin of the block tower's `FirstJ.jfJL`.
3. The census window: `WdCen := WdTwJ.wK2 …` (`IsLWinK2` by construction), `chsCen` as `CBFor2.chsW`
   (`hchs`, `hℓ`, `hnV`), heads `hdCen` from the decoded joint frames, `hBle : BCen ≤ 2^25` units (J7's estimate
   `3.5·10^6`-`1.6·10^7`, unproved).
4. The later facts provider: `Vx`, roots, `TV`, decoders `dVr … dMn`, and `hFCen` (`LaterFactsES` on every accepting
   run outside W2 goodness: first-rung values, chain split `hτC`, window positions, Merkle query coverage).

## Plan for the next session (replaces the session-24 plan)

1. Count `bVJ` at S (or a transcript-only replay's count) against `qPre ≤ 2^25` first: it decides group 1's design.
2. Group 3 (window, `hchs`/`hℓ`/`hnV`, then `hBle`), then group 2, then 1, then 4 (`hFCen` last: it reads all).
3. Then `co`'s constructor and the final theorem with premises public + `vd` only.

### Ruling J7c-1 (gate sred-g41)

Gate sred-g41 PASSED (NONVACUITY OK, AXIOMS OK 1499 modules / 53,082 declarations; output SHA-256
`1d2ed5ea249353ea460ae61241aaf30851fd8250f6a0f2193b4df18ba9202098`), commit `cee5e57bb`, root imports `2784a8ebc`
(the gate built them).

Merged `claude/seal-j7c` again (fast-forward to `f9c0aa1de`: SWExt, SWOpen, J7c record).

- `JRunSoundClosure/RunSGE.lean` ((b), the engine): `CollQ`, `noColl_of_not_collQ`, `liftCov`, `fold4`,
  `run_chain_sound_LFRc` (`CBSegL.run_chain_sound_LFR` with the run log's collision inside its event; same bound, the
  proof's union already holds it), **`run_sound_coverLRS`** (`FinJ4F.run_sound_coverLR` with covers that may assume
  `¬ Xg` and `NoCollL` of the run log; same bound: guess and collision charged once).
- `JRunSoundClosure/RunSG.lean`: `jrunRelGBS`, **`jrunClosedGQS`** (guarded covers; `hSide ≤ sideN·u + εS`; bound
  `qa·runQ·u + runCB·u + 3qa·u + εS + Pr[census]`; the old `sideN` stays inside `runCB`, `εS` is only the excess).
- `JRunSoundClosure/BundleSG.lean`: **`J7DataTQS LC … vOC εS`** (the restated bundle: J7DataTQG with the 11 covers
  guarded by `¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) log → NoCollL log →`, `log = (OC.runLog G (runF (forestJ Rm Ks
  L st hinj hst) (stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2`, and `hSide ≤ sideN·u + εS`), `jrunTQ_leS`.
- `JRunSoundClosure/FinalCSJ3.lean`: (c) `inOffS` (IN-C replay offset at S `= 613`), `jsoIn_unitsS`
  (`jsoEpsIn (qa + 613) = (qa·17,039,364 + 10,462,169,496)·u`), `jsoOut_unitsS`, **`side_fitS`** (for every `q` the
  two openings at S's offsets are the old `q = 0` charges plus `(32,768,008·q + 613·17,039,364 + o·15,728,644)·u`),
  **`fitQ_S`** (`43,433,392 + 32,768,008 = 76,201,400 ≤ 2^28`), **`fixed_overS`** (for every OUT-C offset `o ≥ 613` the
  fixed part `7,163,982,166 + 613·17,039,364 + o·15,728,644 > 2^33`; at `o = 613` it is `27,250,771,070 ≈ 2^34.67`),
  `foldS`, `foldS_d105`, `jrunTQ_le_εJB1S`, `badSU_leS`, **`jDeployedSU_knowledgeSoundF3`** (exact units, any `sQ sF`),
  **`jDeployedSU_knowledgeSoundF3D`** (D105 form under the two fits).

FOR VICTOR (decision needed): with the openings' extraction bounds as they stand (v1's `jso_bndI`/`jso_bndO` form:
`(q'+1)·4,259,841/2^126` and `(q'+1)·3,932,161/2^126` at the stage prover's budget `q' = qa + 613`, resp. `qa + 613 +
Σ_k qb k`), the side events need a fixed part of at least `20,086,788,904` units, so the constant becomes at least
`27,250,771,070·2^-128 ≈ 2^-93.33` (D105: `2^-95`). The per-query term fits (`76,201,400 ≤ 2^28`). Options: (1) accept
a larger constant (about `2^-93.3` at `o = 613`, worse with OUT-C's true offset); (2) tighten the openings' extraction
terms (as FarTightJ did for the far case: 65,543 → 8,220 units per query), which needs the salted twins anyway
(coordinator note on J7c-2: S's openings are at `lrV2`, v1's extractor finds no column; the S bound must be a
`BndI`/`BndIH` twin on J7c's `SWExt.cxS` / `SWOpen.StInOpenFailG`, so the per-query constant at S is not yet proved);
(3) charge the openings' extraction only on the prover's own queries (a new proof).

## Plan for the next session (replaces the session-24 plan)

1. Victor's decision on the constant; meanwhile the S opening bounds: `BndI`/`BndIH`/`BndO` twins at `SWExt.cxS` /
   `SWOpen.StInOpenFailG` (count first whether their per-query constant matches v1's `4,259,841`).
2. OUT-C's replay offset at S (`Σ_k qb k`).
3. The census data `co` (groups in the session-25 part 1 list): `bVJ` count against `qPre ≤ 2^25` first.

## Session 26 (the coordinator's fixed-part steps 1-4, then the census data `co`)

Merged nothing new: `claude/seal-j7`, `claude/seal-j7b`, `claude/seal-j7c` and the main line were already in `86c767620`
(J7c's `SWExt`/`SWOpen`, gates sj7c-g2/g3, came in at session 25's fast-forward).

### The fixed-part problem: the three numbers (units of `2^-128`; D105's fixed part `2^33 = 8,589,934,592`)

The old fixed part without the openings' old `q = 0` charges is `ocsBase = 7,131,214,158` (`totCB + 129,218,400 =
ocsBase + 17,039,364 + 15,728,644`), so the openings may add at most `1,458,720,434` units. OUT-C's replay offset
`oO = 613 + Σ_{j<26} qb j` is at least `122,371` (each block's replay at least `4,683` queries, `Budget97.jcQbJH_ge`).

| route | IN-C per stage query / fixed | OUT-C per stage query / fixed | D105 fixed part |
|---|---|---|---|
| v1 constants (`jso_bndI`/`jso_bndO`) | 17,039,364 at `qa + 613` | 15,728,644 at `qa + oO` | ≥ 1,942,339,007,222 (≈ 2^-87.18), over |
| S constants | same as v1 (see below) | same | same, over |
| tightened (collisions at size, `q·εmax + B` unrounded) | 4,456,492 / 12,845,100 | 4,456,484 / 12,845,092 | IN-C alone 9,875,888,854 > 2^33; over at every `oO` |
| own queries (kinds' `εmax` on `qa` only; replay inside `B`; tightened collisions) | 4,456,492 per `qa`; B 12,845,060 + 614·40 | 4,456,484 per `qa`; B 12,845,060 + 32·(oO + 1) | 7,156,928,838 + 32·(oO + 1) ≤ 2^33 iff oO + 1 ≤ 44,781,429; at oO = 122,371: 7,160,844,742 (≈ 2^-95.26) |

Per query on the own-query route: `43,433,392 + 8,912,976 = 52,346,368 ≤ 2^28`.

Why tightening cannot fit: the replay's queries are charged the kinds' `εmax` each. `M`'s round error is the proximity
round's `(3071/4096)^256 ≈ 2^-106.25` (`maskEps`, a protocol constant, not a rounding), i.e. about `3.5·10^6` units per
replayed query; IN-C's `613` replayed queries alone cost about `2.2·10^9` units, over the `1.46·10^9` left.

S constants: the openings' only leaf-dependent terms are the Merkle extraction terms; at the salted leaf
(`SaltXJ.sOpenX_fail_run`) the bound has v1's form, so the per-query constant is v1's (`ocs_sx_u126`). The kinds' terms
(`StageOpen.Kinds`) hold for any profile, reader and valid kinds data. Full `BndI`/`BndIH`/`BndO` twins at `SWExt.cxS` /
`SWOpen.StInOpenFailG` are NOT built: they need S twins of `XI`, `AlvI`, `ClmI`, `RepI` and `ProfI.jso_DI_valid` (the
kinds data valid at `lrV2`'s readers), estimated 1,500-2,500 lines; they do not change the decision, since the deciding
term (`εmax` times the replay offset) is leaf-independent.

### Option (3): charge the kinds only on the prover's own queries (written argument and size)

The stage provers are `jcProver Adv (replay)`; the replay recomputes the run verifier's transcript. `FirstKind.bnd`
charges every query of the stage prover's log `εmax` (state restoration) and adds `B` (one sub-protocol's `n` rounds)
for chain points nobody asked. The replay's queries are the verifier's own chain links (and key-separated non-chain
queries, `OwnLogJ`'s `KeySep`), deterministic in what precedes them. On the realized chain a doomed sub-protocol becomes
alive only at one of its own `n` round challenges; at the moment such a link is first asked (by the replay or by no one)
its answer is fresh, so that flip has probability at most the round's `ε`. Summed over the first doomed sub-protocol's
rounds this is at most `n·ε ≤ B`, whoever asks. Non-chain replay queries can flip nothing except by a collision, which
the collision terms (at `qa + o + ℓ`, quadratic over `|Dig| = 2^256`) already cover. So the bound is
`qa·εmax + B + collBound(qa + o + ℓ + 1) + collBound(qa + o + ℓ + 2)`.

Lines: (a) a first-doom lemma for a prover `A.bind replay` whose replay asks only chain links of the realized chain
or key-separated queries (`ZoneCodeFirst.fs_code_chain_first_log`'s twin), about 600-900; (b) the replay-is-chain facts
for `jcRep` (IN-C, via `jso_rtTr_I`) and `jcsRepO` with the blocks' replays (OUT-C), about 300-500; (c) `BndI`/`BndO`
twins with the tight collision forms (as `FarTightJ` did), about 300; (d) S twins of the extraction side (above). Total
about 1,200-2,000 lines over 3-5 sessions, before the S twins.

### Gated sred-g42

Gate sred-g42 PASSED (NONVACUITY OK 767, AXIOMS OK 1500 modules / 53,108 declarations; output SHA-256
`efe1635fe1c164e649a9ff1e4bbf9917493f2cc952ed2b61b38ad3bce955841d`), commit `e265dea61`, root import `c9da8af55`.

- `JRunSoundClosure/OpenCSJ.lean`: `ocs_sx_u126`, `ocs_sx_t` (S's salted extraction term: v1's `2^16 + 2^18`, at its
  size `2`), `ocs_pow_units`, `ocs_kind_t`, `ocs_dmal_t`, `ocs_opB_t`, `ocs_M_t`, `ocs_opA_t` (kinds with the linear part
  unrounded), `ocsInT`/`ocsOutT` and their units, `ocs_offO_ge` (`oO ≥ 122,371`), `ocs_base`, `ocs_fix_v1`,
  `ocs_fix_tIN`, `ocs_fix_t`, `ocs_fix_own`, `ocs_fix_own_at`, `ocs_q_own`, non-vacuity.

FOR VICTOR (decision needed), as posted: no route without a new proof keeps the fixed part at or under `2^33`; the
own-query route (3) does, at about `2^-95.26`, for any `oO + 1 ≤ 44,781,429`, at a cost of about 1,200-2,000 lines.

## Plan for the next session (replaces the session-25 plan)

1. If route (3) is chosen: its first-doom lemma for `A.bind replay` (part (a) above) first.
2. The census data `co`, group 1: evaluate `bVJ` / `PreOC`'s count at S against `qPre ≤ 2^25` (needs the installed
   first-rung geometry `blockFirstGeometry`, `laterV2`, the slot counts `jcSlotsB`, `maskPath`/`maskChecks`; rough
   estimate 1-2·10^6 queries, not proved); the same count gives OUT-C's exact offset (needed `≤ 44,781,428`).
3. Then groups 3, 2, 4 of the session-25 list.

## Session 27 (the coordinator's order: the replay count first, then route (3); D105 kept until Victor rules)

Merged `claude/seal-j7` (`b3b44f69e`), `claude/seal-j7b` (`c9d29262f`) and `claude/seal-j7c` (`340d68f91`): merge
commits `695aa45e4`, `0a5ce9cb7`, `3fea46c49`; the main line had nothing new.

### Item 1, the replay count at S (gated sred-g43): both numbers fit

Gate sred-g43 PASSED (NONVACUITY OK, AXIOMS OK, 1514 modules in the axioms scope; output SHA-256
`9e77fc0ef076240a546ca5b6963388f7db0ef62c27622abd42b3f692ece1de59`), commit `4cded32d4`, root import `506826af3`
(built by the next gate).

`JRunSoundClosure/QCntS.lean`:
- generic at any leaf computation `lo`: `prj_termTowerA`, `termTowerA_bounded`, `termOCHTA_bounded` (`termBA bd`),
  `blkOCJTA_bounded` (`qbA bd`), **`vOCJsTGA_bounded`** (the recording pass at `auLeaf lo.oc`, any decoders of the
  stated budgets), `inPreD_bounded`;
- at S: `nBS_eq` (`1551`), `slotsS_eq` (`7370`: `1258` over the 23 slots, `4` per empty one), `qdS_eq` (`12,100`),
  `qrS_eq` (`13,506`), `chainS_eq` (`10,083`), **`qbS_eq`** (block replay `47,742`), `frameS_eq` (`3,328`),
  `outNdS_eq` (OUT-C at a one-query leaf `11,008`; `outNdS_two` `11,776` at v1's leaf), `preLenS`;
- **`vOCS_bounded`** (`vOCS` asks at most `qPreS = 1,353,577` given OUT-C's decoder at `11,008`),
  **`PreOCS_bounded`** (`14,695 + kB`), **`PreOCS_bounded_pass`** (at `kBS = 1,338,882`: `qPreS`), **`qPreS_le`**
  (`≤ 2^25`, margin about 24.8x);
- **`oOS_eq`** (OUT-C's offset `613 + Σ_{j<26} qb j = 1,241,905`), **`oOS_fit`** (`+1 ≤ 44,781,429`), **`oOS_fix`**
  (own-query fixed part `7,196,669,830 ≤ 2^33`, about `2^-95.25`), `qPreS_fit` (even the whole pass count fits).

Open in group 1 (for whoever takes the census): S's OUT-C decoder is still a parameter of `vOCS`; its one-query-leaf
twin of `DecIO.decOutOC` (`decodeJOutEndpointOC` reading with `expandOCR lrV2OC`, as `decInJS` does for IN-C) has the
budget `Σ_{j<3} outBR 1 (gOut V) j = 11,008` (`outNdS_eq`), so `vOCS_bounded` applies to it once it is defined. The
continuation `kc` of `PreOCS` must be bounded by `kBS`; the pass's own continuation (blocks, OUT-C) is.

### Route (3), part (a): FINDING 26 (design): the first-doom lemma "adversary, then replay" adds nothing; the work is extraction invariance

Drafted (NOT gated, NOT committed; kept outside `formal/`): `FDoomR.chain_sound_wide_seq_R`, the code's chain count for
the computation "adversary `A`, then replay `R (A's output)`, then the verifier's chain of `A`'s heads", charging
`εmax` only at `A`'s positions and a replay query the verifier's error of item `m` exactly when it is item `m`'s link
at the chain read off the log (`chainP`; each question fresh once, so replay and verifier pay at most `vSumFrom`
together); bound `q·εmax + B + coll(q + qR + ℓ + 1) + coll(… + 1)`. While writing it: its round hypothesis charges
`e (A's log) τ it`, so the state `St` it can serve reads only `A`'s log (a kind schedule `cs` read off the stage
prover's whole log changes along the replay, and the verifier's charge is then not along one schedule). With `St`
reading `A`'s log only, the event is literally the event of the plain `ZoneCodeWide.chain_sound_wide_seq_L` at the
prover `A` (the replay's entries are never read), whose bound is smaller (collisions at `q + ℓ + 1`). So route (3)'s
first-doom step is the EXISTING `ZoneCodeFirst.fs_code_chain_first_log` / `RunExtractKinds.FirstKind` at the prover
`Adv` (budget `qa`), with
1. heads a function of `Adv`'s output: the stage chain from `C.start` through the run prefix (header, IN-C, for OUT-C
   the blocks) and the stage, its items read from the statement and segments (the prefix carries no opening
   sub-protocol: windows after `s`, so it costs nothing in `B`);
2. the kinds' data extracted from `Adv`'s log. This is the real new work, (a'): **extraction invariance**: the
   openings' extractors (`XI`/`XO` at `lrV2`, `SWExt.cxS`) read on `Adv`'s log `++` the replay's log equal the same
   read on `Adv`'s log, because every replay query is a transcript (absorb/squeeze) query, key-separated from the
   salted-leaf and node queries the extractor reads (`OwnLogJ.KeySep`). Estimated 300-600 lines.
No constant change; nothing FOR VICTOR. The coordinator's estimate for (a) (600-900 lines) is replaced by (a').

### Census plan (for hand-off; groups 3, 2, 4 are not this lane's this session)

The four groups of `J7CenOpS`'s open fields (session 25 list), with the count now known:
1. Replay: `PreOC := SBX.PreOCS kc` with `kc` the pass's continuation (blocks, OUT-C, returning `(tr2, wc, fr)`);
   `qPre := qPreS`, `hPre`/`hqPre` from `QCntS.PreOCS_bounded_pass` (needs S's OUT-C decoder, above); `hPre_no_trace`,
   `hPreM` (against every `RunTrace`), `hPreW` remain.
2. The joint tower's first rung as a `JFirst` (`Jc`, `a₃F`, `labF`, `mw`, `tsOf`, `hp`, `heF`, `hm2`, `ht0`).
3. The census window: `WdCen := WdTwJ.wK2 …`, `chsCen := CBFor2.chsW` (`hchs`, `hℓ`, `hnV`), heads `hdCen`,
   `hBle : BCen ≤ 2^25` units.
4. The later facts provider (`Vx`, roots, `TV`, decoders `dVr … dMn`, `hFCen` last).

Session-end notes: the root import `506826af3` is not yet built by a gate (the next gate builds it). At session end the
shared disk was at 39.5 GiB free (heavy jobs wait under 40 GiB), so the scratch check of the `FDoomR` draft was queued.

## Session 28 (the coordinator's order: route (3), (a') extraction invariance, then (b), then the fixed part)

Merged `claude/seal-j7` (`92e792f4a`, which carries `claude/seal-j7b`, `claude/seal-j7c` and `claude/seal-j8`): merge
commit `b1144d69f` (root-import conflict resolved keeping both sides, no duplicates); the main line had nothing new.

### Item (a'), extraction invariance: drafted for IN-C and for S's kinds-data form (UNCHECKED: disk pause)

Unchecked drafts, in order (kept in the session scratchpad's `sred/` subdirectory, outside `formal/`; the scratch check
`sred-c1` was queued behind the 40 GiB disk floor and not admitted):
1. `sred/XInvJ.lean` (547 lines), target `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/XInvJ.lean`. Depends on
   gated modules only: `OwnLogSJ` (`sOpenX_append`, `noMQS_of_key`, `epxAtS_append_key`), `OwnLogJ`
   (`cutAt_append_none`, `jOpsOC_keys`, `jOpsOC_run_key`, `jcNewOC_keys`), `SWExt`, `SaltEpxJ`, `AliveSJ` (`ebOpenS`),
   `Replay`, `Adv`, `KeySepJ`, `RunTrKinds`, `RunEpBOpen`. Name scan against the tree: clean. Next: scratch check,
   then gate `sred-g44` (which also builds the pending root import `506826af3`), then its root import.

Contents of `XInvJ.lean`:
- `KInv k f` (a log reader ignores appended `k`-keyed queries), **`kInv_cut`** (also after the cut at a root's first
  absorption, any absorption reader), `AppK` (column extractors);
- at S: **`cxS_appK`** (`SWExt.cxS` at every key separated from the tag), **`exUxS_kInv`** (the checked salted endpoint
  matrix); `uxGc_kInv`, `colsGc_kInv`, `mDataGc_kInv` (the stage readers at a header-indexed cut, any `AppK` extractor);
- **S's kinds-data form**: `rkOpenG`, `rkMaskG`, `rkDataG` (W16R2's readers with the column extractor a parameter;
  `rkOpenG_v1_Ux`: at v1's extractor the matrix is `rkOpen`'s), `ebDataGS` (part `0`'s closing opening `ebOpenS`);
  `KInvD` and **`rkDataG_kInvD`**, **`ebDataGS_kInvD`**. These are the readers the S twin of `ProfI.jsoDI` (part (d))
  should use; its `KInvD` then comes free;
- `opA_kInv`, `opB_kInv`, `mSub_kInv`, `KInvK`, **`rtKA_kInvK`**, **`rtKB_kInvK`**, **`rtKM_kInvK`**, `kSched_kInv`,
  **`kDm_kInv`**, **`kAl_kInv`**;
- `jcRep_zero_keys` (IN-C's replay `jcRep … 0` asks only run-key queries), **`own_inC_kind`**, **`own_inC_sched`**: at
  IN-C's stage prover a `key`-invariant kind's doomed/alive conditions and `FirstKind` schedule are those on the
  adversary's own log.

### FINDING 27 (design; for the coordinator): route (3)'s steps (b) and (a') as revised by FINDING 26 do not go through

1. **The stage chain's items are not a function of the adversary's output** (so `FirstKind` at prover `Adv` with
   `heads` read off the segments cannot be built; FINDING 26's step 1 assumed it).
   - IN-C: the items include `jBindOps (stmtD G ((R G).state T.tr0)) T.root` (`JRunHdr.lean:402`): `bind_root`'s first
     absorb is the statement digest of the transcript state after the header, a chain digest; the decoder
     `decIn0 raw0 (st0 t0) (pos0 t0)` also reads it.
   - OUT-C: the items include every block's tower operations `jTowerOps … sc.2.1 sc.2.2 term` (`TwTerm.jcBlkOCT`), whose
     values come from the block replay's own queries (source challenges, terminal tower).
   `FirstKind.heads : α → List It` and `cChain` read fixed items; the digests are the only oracle-dependent part.
2. **OUT-C's replay is not key-separated from OUT-C's extractor**: `jcsRepO … 26` runs the 26 block replays, whose
   column authenticator `TwRung.auLeaf` asks salted-leaf and node queries under `tags s.role`. The block tags are not
   pinned (`JConfigPin`: "tower tags" open); the stage tag is `jMaskTagJ`, derived from the block profile, so the block
   tags may well equal it (not checked against `hashtag.rs`), and no separation premise between them can be assumed. So the deterministic invariance proved for IN-C fails for OUT-C when the adversary's log does not
   absorb OUT-C's root (the cut then runs into the replay). It holds outside a fresh-answer event (a block-replay query
   first asked by the replay answering a digest the adversary named), which `SoundRO.freshHit_prob_le` bounds by
   about `(4 + 3t)` per position over `2^256`: negligible, but a new term.

Options:
- **(A), recommended: session 26's original part (a).** A first-doom lemma at a prover `A.bind R` charging `εmax` only on
  `A`'s queries; `R`'s queries are either links of the realized chain (treated as the verifier's own links: a fresh
  link's flip costs its round error, all rounds of the first doomed sub-protocol together at most `B`) or non-link
  queries (run-key-separated Merkle and block-key queries, which change no state after the root's absorption: the
  existing cut stability `hstab`). The schedule may read the WHOLE stage-prover log (the first doomed sub-protocol is
  frozen at its window by `hstab`), so no extraction invariance is needed and OUT-C's tag-keyed replay queries do not
  matter. FDoomR's obstacle (session 27) came from reading the schedule at `A`'s log only. Estimate 700-1,100 lines,
  plus (b') the replay-is-chain facts for `jcRep … 0` and `jcsRepO … 26` (300-500) and (c) the tight `BndI`/`BndO`
  twins (about 300). Constant unchanged: own-query fixed part `oOS_fix` 7,196,669,830 ≤ 2^33.
- (B) Keep FINDING 26's lemma, give the chain encoding digest-dependent items (an absorb whose message is a function of
  the previous digest) and prepend the header/block replays' outputs as "virtual" items: needs a new chain encoding and
  a re-run of the kinds machinery at it; larger than (A), and OUT-C's block items still need the replay.
- (C) Charge the replay (no new proof): over `2^33` (session 26's table), FOR VICTOR.

Nothing FOR VICTOR under (A).

### Owner question (not this lane's this session)

S's OUT-C decoder (the one-query-leaf twin of `DecIO.decOutOC`: `decodeJOutEndpointOC` read with `expandOCR lrV2OC`, as
`decInJS` does for IN-C; budget `outNdS_eq` 11,008) is still a parameter of `SBHBr.vOCS`. Which lane defines it? Until
then `QCntS.vOCS_bounded` and the census group 1 take it as an argument.

### Census plan

Unchanged from session 27 (groups 1-4); group 1 waits on the OUT-C decoder above.

## Plan for the next session (replaces the session-27 plan)

0. When the guard admits jobs: scratch-check `sred/XInvJ.lean` (fix, re-check), copy it to `formal/`, gate `sred-g44`,
   commit, root import. If the scratchpad was cleared, redraft it from the contents list above (about one hour).
1. If the coordinator rules (A): state the first-doom lemma for `A.bind R` (its premises: `R`'s every query is a link
   of the chain read off the final log or a query that is no link; the existing `hstab` for the schedule), at the
   `ZoneCodeFirst.fs_code_chain_first_log` interface, in files of about 800 lines.
2. Then (b'): the replay-is-chain facts for `jcRep … 0` (IN-C) and `jcsRepO … 26` (OUT-C).
3. Census data `co` when assigned.

## Session 29 (the coordinator's ruling on FINDING 27: option (A); XInvJ first, then route (3)'s first-doom lemma)

Merged nothing: the main line was already contained; `claude/seal-j8` had only a record commit; `claude/seal-priv` was
merged later in the session for item 3 (below).

### Item 1, XInvJ: checked and gated (sred-g44)

The scratch check found one error (`JOut` unopened; fixed with `open ZK60.J.Blk (JOut)`). Kept under (A): the
invariance lemmas are no longer on route (3)'s path, but S's kinds-data readers with the column extractor a parameter
(`rkOpenG`, `rkDataG`, `ebDataGS` at the salted `cxS`) are the forms the S twins of the extraction side (session 26's
part (d)) need, and the file depends on gated modules only. Audit rule of 2026-12-08 ("at S" at S's actual objects):
XInvJ's S statements use `cxS`, `exUxS`, `ebOpenS` (salted); `rkOpenG_v1_Ux` is an explicit v1 comparison, not an
S claim. QCntS's S statements use `jPkR lrV2`, `firstOCTA lrV2OC`. No finding.

### Item 2, route (3) option (A): the first-doom count at `A.bind R` (drafted and checked; gate pending)

Design choice (recorded as asked): Neon's board note (01:02Z) proposed charging post-adversary on-chain queries
`firstCharge W (cs (L.take t))` and moving it to `cs L_AR` by cut stability. Not adopted as stated: `RunChainSched`'s
`hcut` gives only `AgreeOn` (entered-doomed and alive alike), not equal skeletons (`sk`, `ε`), and `firstCharge` reads
`c.sk`/`c.ε`, so the move would need a new skeleton-independence premise at every kind. Instead the charge after the
adversary is the step's ESCAPE PROBABILITY (`escP`); the kind's existing `FirstKind.hstab` (L24-2's weak stability)
moves it to the whole log exactly, and at the whole log it is at most the first-doom charge (the kind's rbr lemma), so
the sum is at most `B` by `firstCharge_vSum_le`. Adopted from Neon's note: off-chain run-key link queries are tolerated
at `εmax` each (`nX`, a counted premise), so the J discharge need not prove every replay link is on the chain.

Gate sred-g45 PASSED (NONVACUITY OK 910, AXIOMS OK 1643 modules / 55,893 declarations; output SHA-256
`325eb73e7ec5e0f25718db35ab6cf2244c68133a29a634938b8c6ffe611b929d`), commit `4d7d66c41`, root import `8a223f17f`.
(Gate sred-g44: PASSED, NONVACUITY OK 900, AXIOMS OK 1633 modules; SHA-256
`107bc23965501ef49b4757f5fadd5ede8d1a2da98ce115668a294d451e2f7f45`; commit `c18199a1f`, root import `e03f0a1fc`; it
also built the pending root import `506826af3`.)

`JRunSoundClosure/FDoomB.lean` (generic, any chain encoding):
- `escP` (a step's escape probability from a doomed whole-step chain past the header), `posErrB` (charge: `εmax` at the
  adversary's positions; after it, at a fresh query with no collision before it, `escP` at the traced-back chain; else
  `0`), `posBadB`, **`posBadB_prob_le`**, `posErrB_le`, `escP_le`, `escP_congr`;
- `OnChain` (the realized chain's link of item `m`, that chain's queries logged before), `OffAt` (a post-adversary
  fresh, collision-free, link-decoding query of `A.bind R` that is not on the chain), `ReplayChain` (no `OffAt`),
  `offFin_of_rc`;
- **`posErrB_sum_le`**: the charges along `C.stepRun S heads (A.bind R)` are at most `(qa + nX)·εmax` plus
  `vSumFrom (escP … L)` along the verifier's chain at the whole log (on-chain positions moved by `hstabW`, each item
  once by `fresh_unique`; verifier positions are on the chain by construction; non-link queries cost `0`);
- **`chain_sound_wide_seq_B`**: bound `(qa + nX)·εmax + B + collBound (qa + qR + ℓ + 1) + collBound (… + 1)`.
`JRunSoundClosure/FDoomK.lean`: `bndB`, **`FirstKind.prob_le_bind`** (any kind, stage prover `A.bind R`, premise `hoff`
only), **`FirstKind.prob_le_bind_rc`** (`ReplayChain`, `nX = 0`), `bndB_add` (`bndB … 0 + qR·εmax = K.bnd (qa + qR)`),
`bndB_le_bnd`. Non-vacuity: FDoomB applies the main theorem on `FSChain.smallChain` (event member at the oracle `0`,
bound `5/8 < 1`; failure control: a replay asking an off-chain link breaks `ReplayChain`); FDoomK: the premise side at
that fixture and the units arithmetic at `qa = 2^64`, `qR = 2^25`.

Interface (gated): `FDoomK.FirstKind.prob_le_bind (K : FirstKind Lq β) (A : OC (QB Lq) Dig α) (R : α → OC (QB Lq) Dig β)
(qa) (hA : A.Bounded qa) (qR) (hRb : ∀ a, (R a).Bounded qR) (nX) (hoff : ∀ H, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t,
FDoomB.OffAt K.C K.S K.heads A R H t → t ∈ F) : prH (K.Ev (A.bind R)) ≤ bndB K qa qR nX`.

No premise carries a conclusion; nothing FOR VICTOR (the constant is unchanged: `oOS_fix`).

### Item 3, S's OUT-C decoder by queries (gated sred-g46)

Gate sred-g46 PASSED (NONVACUITY OK 911, AXIOMS OK 1644 modules / 55,902 declarations; output SHA-256
`9958f85a12f2e3c4472c65f183c1f683fcb889a67f11e842ef31b45641a98ecf`), commit `3b981060e`, root import `d6c800dfc`.

Merged `claude/seal-priv` (`a1de53830`, gated spriv-g49): merge commit `6d662ca8c`, no conflict.
`JRunSoundClosure/DecOutS.lean`: **`decOutS`** (`QLVDec.decodeOutOC` at `lrV2OC`, the instance's mask tag, `DecIO.gOut`,
`shield3bOutJointGeo`), **`decOutS_run`** (its run is `decodeJointOut` read with `expandOutR lrV2` at those: the S run
verifier's `decodeOut` field, `LeafRuleRun`), `outGrpB_eq` (the privacy lane's group budget is `QCntS.outBR`),
**`decOutS_bounded`** (`11,008`), **`vOCS_decOutS_bounded`** (S's recording pass with it: `qPreS = 1,353,577 ≤ 2^25`).
Census group 1's `hPre`/`hqPre` no longer take the decoder as an argument.

## Plan for the next session (replaces the session-28 plan)

0. Root imports `e03f0a1fc` (built by g45) and `8a223f17f` (built by g46) are built; `d6c800dfc` is built by the next gate.
1. (b') `hoff` at J for both stage provers: `ReplayChain` (or a counted `nX`) for IN-C's `jcProver Adv (jcRep … 0)` and
   OUT-C's `jcProver Adv (jcsRepO … 26)` at the kinds' run chain (`rtRC2`/`rtRC1`, `chainEncB`): every run-key link
   query of the replay is the realized chain's link of its item, the chain before it logged (the replay asks the
   transcript in order; tag-keyed Merkle queries decode to `none` under `chainEncB`'s key check). Count first which
   run-key queries are off the chain, if any (Neon's estimate allows `nX·εmax`; at `nX ≤ 56` still within 2^33).
2. (c) The tight `BndI`/`BndO` twins on `FirstKind.prob_le_bind_rc` (collisions at size, as `FarTightJ`), then the
   final theorem's fixed part `≤ 2^33` units in D105's form via `QCntS.oOS_fix`.
3. Census group 1 with `vOCS_decOutS_bounded` (if assigned).

## Session 30 (the coordinator's order: step (b') with the count first, then (c), then the final theorem)

Merged `claude/seal-j8` (gated sj8-g57, sj8-g58): merge commit `50ffaa4de`; the main line was already contained. No
`agy/*` branch was announced for merge.

### FINDING 28 (design; ruled: the recommended route ACCEPTED, conditions 1-4)

The count first: with the stage provers as they stood, `nX` was NOT small. `FDoomB.OnChain` reads the kind's chain off
the stage prover's output (`rtRC2` heads of `rtS (rd o)`, empty unless the output has the profile's shape). `jcRep … 0`
returns the constant `o0` when block 0's frame decode fails, after asking all of IN-C's operations; `jcsRepO … 26`
returns `[]` on any missing decode. On such oracles every fresh replay link query is off-chain: IN-C up to `612`
(`2,727,348,624` units), OUT-C at least `664`; headroom at S was `1,393,264,762` units (`nX ≤ 312`). Fix (accepted):
shape-checking twin replays (ask IN-C's operations only on a shaped decode; output always of the profile's shape, padded
with a constructed datum), agreeing with the stage prover on accepting runs, with `ReplayChain`/`hoff` proved.

### FINDING 28a (correction; constant changes, stays within `2^33`, not FOR VICTOR)

At S `jcRep`/`jcsRepO` cannot be the stage provers: they take oracle-independent `hpos`/`hdi`, but S's run record reads
the position tag and IN-C's decoder through the oracle (`FarDepSJ.iRL_pos`, `iRL_decodeIn`). S's replays decode by
queries (`SBX.inPreD`): `posOC` asks two run-key squeeze PEEKS before `bind_root` (no chain items: off-chain links) and
the decoders ask only tag-keyed queries (no links). So `nX` = the peeks: IN-C `2`, OUT-C `2 + 26·2 + 2 = 56`. Cost
`58 · 4,456,452 = 258,474,216` units; fixed part `7,196,669,830 + 258,474,216 = 7,455,144,046 ≤ 2^33` (about
`2^-95.20`, room `1,134,790,546`). Condition 1 then reads "agrees with S's query-decoding stage prover".

### Gated sred-g47: `JRunSoundClosure/RepChI.lean` (generic)

Gate sred-g47 PASSED (NONVACUITY OK 918, AXIOMS OK 1651 modules / 56,146 declarations; output SHA-256
`0d08ec7a45ec6dab889f2428694993baec02dacd6977fdcda465de4b00bbc12a`; it also built root import `d6c800dfc`), commit
`84cb3f6f9`, root import `74f68e030`.
- `rc_of_chainOC` (a replay whose log is the verifier's hashing `chainOC` of a prefix of the realized chain is the chain),
  `onChain_of_idx`, **`hoff_of_split`** (log = chainOC prefix with an inserted block `M` whose link entries are indexed by
  `E`: `hoff` at `nX = |E|`);
- `jOps_log_chainOCFrom`, **`repOps_log`** (fresh keyed transcript + `jOpsOC os` logs `chainOC` of `os`' items on
  `chainEncB`); `chainFrom_fst`, `kr_items` (a `KindRun`'s chain items are its transcript's);
- **`rc_kind`**, **`hoff_kind`** (for any `KindRun` on `chainEncB`); `ev_congr`, `bind_runLog_congr`,
  **`FirstKind.prob_le_twin`** (`Pr[P ∧ K.Ev (A.bind R)] ≤ bndB K qa qR 0` from agreement on `P` and `ReplayChain` of
  the twin).

### Gated sred-g48: `KeyDecS.lean`, `RepTwI.lean` (IN-C at S, the ruling's conditions 1-4)

Gate sred-g48 PASSED (NONVACUITY OK 920, AXIOMS OK 1653 modules / 56,228 declarations; output SHA-256
`ad2cb8c640c454cfee2b527af7450de2fb207fdad33f1342ce5a3cf7df50eac5`), commit `53155dd23`, root import `25fbf666a`.
- `KeyDecS`: key lemmas for the leaf-rule frontier expansion by queries (`payloadLeafOC_keysQ` … `expandOCR_keysQ`,
  `groupReadOCR_keysQ`, `decInJS_keysQ`, `lrV2OC_keysQ`); at S **`decOS_keysQ`**, **`decOS_ldec_none`** (S's IN-C
  decoder asks only at the stage tag's keys, so none of its queries is a link at the run key: `keySepS`);
  `posOC_log_length` (≤ 2 entries).
- `RepTwI`: **`padD`/`padD_ok`** (constructed datum of any part's shape, condition 3), `rcInc_preSq_le`, `padS_ok` (at
  `jIncPart (pDS cfg)`); `sInRep` (IN-C's stage prover by queries, `inPreD` shape), `okDec`, **`sInRepT`** (the twin),
  **`sInRepT_agree`**, **`sInRepT_hoff`** (generic: `nX = 2`); `opTrace_fst`, `items_inC` (IN-C profile transcript items
  on shaped operations, `jso_rtTr_I`); at S's objects `okS`, `padS`, `stgInS`, `sInRepS`, `sInRepTS`, **`okS_of_acc`**,
  **`sInRepTS_agree`**, **`sInRepTS_hoff`** (every KindRun at IN-C's profile at S: at most 2 off-chain positions);
  fixture (condition 3): shape check fails → twin log 1 entry (start only), stage prover 4 (`fx_tw_log`, `fx_rep_log`);
  agreement fixture `fx_agree`.

Audit ("at S" = S's actual objects): `sInRepS`/`sInRepTS` use `clsHdrOf cfg.hw s`, `(cfg.pubAt s).stmtDigest`, `posOC`,
`decOS` (`decInJS lrV2OC` at `viDS cfg`, `pDS cfg`, `(cfg.pubAt s).maskTag`), `inOpsJ (viDS cfg) (pDS cfg) rcCx0`,
`icsDS hL20 cfg s` (`RtIncL lrV2`). No v1 object in any S statement.

### Gated sred-g49: `RepTwIT.lean`, `FixNXS.lean`

Gate sred-g49 PASSED (NONVACUITY OK 922, AXIOMS OK 1655 modules / 56,238 declarations; output SHA-256
`305572d1540383de8cbbb09360aa706a6d2cf2b2a4c3a1a68e9deb1e51d08df7`), commit `4ca67f3c1`, root import (next commit,
built by the next gate).
- `RepTwIT.sInRepTS_agree_trace`: condition 1 at IN-C: on every `RunTrace` of S's entry `iEH … (entryAt base cfg.domain
  cfg.key cfg.hw s)`, run record `iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s)` and stage steps `iI (cfg.pubAt s)`, the
  twin and `sInRepS` have the same log and value (decode by `iRL_decodeIn`/`iRL_pos`/`iRL_state`, shape by `okS_of_acc`).
- `FixNXS`: `fixNX_eq`/`fixNX_le`: `oOS_fix`'s part plus `(2 + 56)·4,456,452` = `7,455,144,046 ≤ 2^33` (about
  `2^-95.20`); `fixNX_room` `1,134,790,546`; failure fixture at `nX = 313`.

### Status of the brief's items

1. Step (b'): IN-C DONE at S (twin, agreement on accepting runs, `hoff` at `nX = 2`, constructed padding, fixture).
   OUT-C: NOT started. Plan: S's OUT-C stage prover (the `vOCS`/`PreOCS` shape through the 26 blocks with `posOC` and
   the frame decoder by queries, then `posOC` and `decOutS`), its twin (per-block shape checks on frame and claim
   lengths, padding), a multi-block split lemma (`hoff_of_split` with several inserted blocks), key lemmas for the frame
   decoder, the tower's `K_OPEN`-keyed and tag-keyed queries and `decOutS` (several exist: `KeysQ.decodeOC_keysQ`,
   `jcAuthOC_keysQ`, `TailRep.*_keysQ`), the source part's chain prefix (`SrcSkip.jcSrcOCs_log`). `nX = 56` expected.
   Estimate 1,000-1,500 lines, 2-3 sessions.
2. Step (c): NOT started. The S BndI/BndO twins need S's opening events (readers at `cxS`) and S twins of the cover
   (`XI`, `AlvI`, `ClmI`, `RepI`, `ProfI.jso_DI_valid`); the probability step is now `FDoomK.FirstKind.prob_le_bind`
   at `sInRepTS` with `hoff := sInRepTS_hoff` (IN-C, `nX = 2`), transferred to `sInRepS` by
   `RepChI.FirstKind.prob_le_twin`-style agreement (`sInRepTS_agree_trace`).
3. The final theorem: NOT restated this session (waits on (c)). The fixed part to use is `FixNXS.fixNX_le`.

## Plan for the next session (replaces the session-29 plan)

0. Root import of RepTwIT/FixNXS is committed; the next gate builds it.
1. OUT-C's twin at S (item 1 above), then post `nX_OUT` (expected 56; anything over 310 total is FOR VICTOR).
2. Step (c): S BndI twin at `sInRepTS` with `prob_le_bind` (`nX = 2`), then BndO.
3. The final theorem with the route-(3) fixed part `fixNX_le`.

## Session 31 (the coordinator's order: OUT-C's twin through the 26 blocks, then (c), then the final theorem)

Merged `claude/seal-j8` (gated sj8-g60..g62): merge commit `aa55e2fea`; the main line was already contained. No `agy/*`
branch was announced for merge.

### Design for OUT-C (recorded; replaces the session-30 plan's single-split idea)

`hoff_of_split` (one inserted block) does not fit OUT-C: every block of S's block computation (`TwPrim.prj` of
`TwTerm.blkOCJT` at `auLeaf lrV2OC.oc`, i.e. `BlkRep.jcBlkOC` with `SrcSkip.jcSrcOCs` and the terminal part) RE-ASKS a
prefix of its own run operations (the source part replays a prefix of `jcPreOps`, `SrcSkip.jcSrcOCs_log`; the terminal
part's bind replays `jTowerOps`' four absorbs and draws, `TermPos.jcBindBlockOC_eq`), and interleaves tag-keyed Merkle
queries and `K_open`-keyed tower transcripts. So the log is accounted ENTRY BY ENTRY and the accounts compose along
binds (`PosCh`): every entry is a non-link, an already-logged query, an on-chain link, or one of `nX` counted positions.
The run-transcript calls are on-chain relative to a global operation sequence `W` (at the twin: its output prefix) once
`W`'s items begin the realized items (`hW`).

Twin design (next session): a guarded `jcBlkOC` (before a block: `|pre| ≤ nB j` and the asked sequence plus
`stage ++ pre` stays paddable to OUT-C's header count and squeeze count with every operation fitting; after the terminal
part: the same for the tower operations), stopping on failure with output `asked ++ pad ++ padD`-part (so `asked` is a
prefix of the output and the output has `RtGood`), the final decode by `posOC` and `decOutS`, output `asked ++` OUT-C's
part steps on the decoded segment when its shape holds. Counted positions: the position tags only, `2 + 26·2 + 2 = 56`.

### Gated sred-g50: `PosCh.lean`, `KeyFrS.lean`

Gate sred-g50 PASSED (NONVACUITY OK, AXIOMS OK incl. J4/J5 corpus checks; output SHA-256
`95d051ade268944adc81850b9b9427f446878d090588eae9261248c6149f68d1`; it also built root import `8274845d0`), commit
`d36dc4fad`, root import `883b32094` (built by the next gate).

- `PosCh` (generic, then `chainEncB`): `OkE`, **`PosC`**, `posC_nil`, `posC_mono`, `posC_count`, **`posC_append`**,
  `TrpC`, `trpC_ret`, `trpC_mono`, **`trpC_bind`**; **`hoff_of_posC`** (THE MULTI-BLOCK SPLIT LEMMA: `PosC nX` of the
  replay's log after the adversary's at every oracle gives `hoff` of `FDoomK.FirstKind.prob_le_bind` at `nX`); `preW`,
  `AtW`, `atW_mono`, `preW_log_succ`, `preW_run_succ`, `preW_log_chain`; **`jcNewOC_trpC`**, **`jOpsOC_trpC`**,
  **`jOpsOC_trpC'`**, **`reask_trpC`** (source part / bind), **`keys_trpC`** (keyed outside the run key),
  `count_trpC` (position tag). Fixture: `FDoomB.fxRBad` meets `PosC 1` (hoff at 1); failure control: not `PosC 0`
  (via `fx_rc_fail`).
- `KeyFrS`: `ebind_keysQ`, `qvBnd_keysQ`, `qvRestore_keysQ`, `outReadOC_keysQ`, `decOpensOC_keysQ`, `decJOutOC_keysQ`,
  `expandOutOCR_keysQ`, **`decodeOutOC_keysQ`**, `decodeJBlockOCA_keysQ`, **`decFrameOCA_keysQ`**, `tagK_ne`; at S
  **`decFrS_keysQ`**, **`decOutS_keysQ`**, **`stageK_ne`**, `decFrS_ldec_none`, `decOutS_ldec_none`.

Audit ("at S" = S's actual objects): `decFrS_*` at `decFrameOCA lrV2OC (cfg.pubAt s)` (the S pass `vOCS`'s frame
decoder), `decOutS_*` at `DecOutS.decOutS` (`lrV2OC`), keys `cfg.P₀.stageTag` / `cfg.key` (`keySepS`). No v1 object.
No premise carries a conclusion; nothing FOR VICTOR (constant unchanged: `FixNXS.fixNX_le`, `nX_OUT = 56` expected).

### Status of the brief's items

1. OUT-C's twin: split lemma DONE (`hoff_of_posC`); key lemmas DONE for the frame decoder and `decOutS`; NOT yet: the
   terminal part's keys (the bind's anchor and the plan digest under `some K_open`: `TailKs.jOpsOC_allQ_key`; the tower
   tail at S, i.e. `firstOCTA lrV2OC`'s `repT` = `jcFirstReplayOCT (auLeaf lrV2OC.oc)` and `jcLaterChainOCT`: every
   query at `some K_open` (= `blockKey`, pinned `jV1OpeningTranscript`) or a tower tag key (pinned
   `jV2TowerTags`), needing a key-preservation invariant on the batch transcripts, about 300 lines), the guarded twin,
   its agreement on accepting runs, and the S instantiation (`nX = 56`).
2. Step (c): NOT started. The coordinator asked (P2 batch-1 review): state S's IN-C opening-failure bound so that it
   applies to `SWOpen.StInOpenFailG` at `cxS` (or a one-line bridge), and post its name and type for the privacy lane.
3. Final theorem: NOT restated (waits on (c)).

## Plan for the next session (replaces the session-30 plan)

0. Root import of `PosCh`, `KeyFrS` is committed; the next gate builds it.
1. Terminal-part keys at S (anchor, plan digest, tower tail with the batch-key invariant), then the guarded OUT-C twin
   (`PosCh` triples per block: stage `jOpsOC_trpC'`, source `reask_trpC`, frame `jOpsOC_trpC'`, terminal part = bind
   `reask_trpC` + keys, tower `jOpsOC_trpC'`; decoders `keys_trpC`; position tags `count_trpC 2`), its agreement on
   accepting runs, S instantiation, post `nX_OUT = 56` (anything over 310 total is FOR VICTOR).
2. Step (c) with the coordinator's addition: S's IN-C opening-failure bound stated at `SWOpen.StInOpenFailG … cxS`
   (Neon's `hSide`/`εS`), name and type posted on the log; then BndO.
3. The final theorem with `fixNX_le`.

## Session 32 (the coordinator's order: terminal-part keys, the OUT-C twin, step (c), the final theorem; ruling: the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g63..g65): merge commit `d8855d915`; the main line was already contained. No `agy/*`
branch was announced for merge.

### Gated sred-g51: `JRunSoundClosure/KeyTailS.lean` (item 1)

Gate sred-g51 PASSED (NONVACUITY OK 936, AXIOMS OK 1669 modules / 56,532 declarations; output SHA-256
`ab3fbaf6cf13d8e8c455c8e3ba7c72b7a6e780a2084f814afd1f0206784cfaa7`; it also built root import `883b32094`), commit
`9da057a86`, root import `48c0b4ee8`.
- Per-oracle twin triples `HT` (keys of the log in `Kp`, post-condition of the twin's value), `ht_wRet`, `ht_wLift`,
  `ht_wBind`, `ht_wOBind`, `ht_wOGuard`, **`ht_rep`** (projection an `SrcSkip.RepP` replay), `ht_new`, `jcNewOC_kl`.
- Column loops at an authenticator (`oldColsA_keysQ`, `laterColsA_keysQ`, `baseColsA_keysQ`), `auLeaf_keysQ`.
- The batch-key invariant (`TwK kO tags`): `ht_replayT`, `ht_verifyBaseT`, **`ht_laterChainT`**, `ht_firstT0`,
  **`ht_firstReplayT`**, **`ht_tailT`** (`tailT`: the first rung's recording replay, then the later chain),
  `contextT_keys` (plan digest), `firstDecodeOC_keysQ`, `termTowerT_eq` (`rfl`: decode, bind, digest, tail).
- At S: `pubAt_tags`, `pubAt_blockKey` (`rfl`), `twK_ne_pinned`, **`twK_ne_key`**, `hauS`, **`tailS_keys`**,
  **`tailS_ldec_none`**, `contextS_ldec_none`, `decTowerS_ldec_none`.

### sred-g52: `JRunSoundClosure/PosBlkS.lean` (item 2, the per-piece accounts of a block)

Gate sred-g52 PASSED (NONVACUITY OK 937, AXIOMS OK 1670 modules / 56,551 declarations; output SHA-256
`b84bc43effe2fb83791f4f9add13c16c5f70b1c1754bc0d0983428be6a84e551`; it also built root import `48c0b4ee8`), commit
`1345fac1f`, root import `076f8dc6a` (built by the next gate).

- `TrpW` (a `PosCh.TrpC` on a twin's value), `trpW_mono`, `trpW_wRet`, `trpW_wLift`, `trpW_wBind`, `trpW_wOBind`;
  `trpC_ne`, `preW_key`.
- **`opsN_trpW`** (stage absorbs, frame and tower operations within the cap), **`src_trpW`** (source part),
  **`bind_trpC`** (the bind: re-ask of the four absorbs and draws, then the anchor under `some K_open`),
  **`term_trpW`** (the whole terminal part, generic), **`termS_trpW`** (at S's objects). Every piece: NO counted
  position. Premises are prefix facts of `W` (`hops`, `hbo`) and `hW`, which the guarded twin's output gives.

Audit ("at S"): `termS_trpW` at `auLeaf lrV2OC.oc`, `(cfg.pubAt sJ).tags`, `jCfgV2 (cfg.pubAt sJ).blockKey …`,
`firstOCTA lrV2OC (cfg.pubAt s)`, run key `cfg.key` via `cfg.hkeys`. No v1 object. No premise carries a conclusion.
Constant unchanged (`FixNXS.fixNX_le`, `nX_OUT = 56` expected).

### Coordinator ruling received (item 4)

The final theorem is to be stated at the verdict-checked protocol `SUV` (`JPrivacy/DeployedV2V.lean`, the privacy lane's,
with (ii) verify SV accepts → `s.verdict ≤ 1` ∧ verify S accepts, (iii) equal verifiers on `verdict ≤ 1`); discharge
`hcOutSd`'s verdict conjunct from (ii), no new premise. Take that file when the log announces it gated.

### Status of the brief's items

1. Terminal-part keys at S: DONE (gated sred-g51), anchor keys inside `bind_trpC`.
2. OUT-C twin: per-piece accounts DONE (PosBlkS). NOT yet: the guarded block (checks `|pre| ≤ nB j`, then after the
   source `6 + |va| + |vh| ≤ nB j`; stops and pads otherwise), its composition (stage `opsN_trpW` at `n = 2`, source
   `src_trpW`, pre `opsN_trpW`, terminal `termS_trpW`, tower `opsN_trpW`; position `m + |stage ++ pre ++ tower|`), the
   26-block loop with the position tags (`count_trpC 2`) and frame decoders (`KeyFrS.decFrS_ldec_none`), OUT-C's
   decode (`decOutS_ldec_none`), S's OUT-C stage prover by queries (the `jcsRepO` twin with `posOC`, `decOS`,
   `decFrameOCA`, `decOutS`), agreement on accepting runs (needs the caps from acceptance, `sRS_hnB`), the padding to
   OUT-C's profile shape, and `hoff` via `PosCh.hoff_of_posC` at `nX = 56`.
3. Step (c): NOT started (the `StInOpenFailG … cxS` bound for the privacy lane still owed).
4. Final theorem: NOT restated; at `SUV` per the ruling.

## Plan for the next session (replaces the session-31 plan)

0. Root import of `PosBlkS` (`076f8dc6a`) is built by the next gate (sred-g53).
1. Guarded block twin and its composition triple from `PosBlkS`; then the loop, S's OUT-C stage prover by queries and
   the twin; agreement on accepting runs; `hoff` at `nX_OUT = 56` (anything over 310 total is FOR VICTOR).
2. Step (c) with the `StInOpenFailG … cxS` bound posted for the privacy lane.
3. The final theorem at `SUV` with `fixNX_le`, verdict conjunct from the privacy lane's (ii).

## Session 33 (the coordinator's order: the IN-C interface for the privacy lane first, then the guarded OUT-C twin, step (c), the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g66, including the reviewed `agy/priv` @ `41dc11657`): merge commit `a604e3a9b`; the
main line was already contained. `JPrivacy/DeployedV2V.lean` (the verdict-checked protocol) was not yet announced gated.

### Interface posted for the privacy lane (statement only, NOT proved, NOT gated)

Posted on the log first. New file `JRunSoundClosure/OpnIS.lean` (namespace `…JRunSoundClosure.OpnIS`):
- (A) `jcsOpenEvInG U cx epX key domain hs hL Cl Vi hdrLen lc h Q e rA rH S E R B I BT JT l segs A ops G :=
  RunAcc … G ∧ Cl G ∧ ¬ SWOpen.JcsOpenInOkG U cx epX … G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G)
  domain key) (ops (A.run G)))`, and `JcsOpenBndInG … ε := prH (jcsOpenEvInG …) ≤ ε` (twins of `Stages.OpenEv`'s,
  `CloseIn` replaced by `Cl`);
- (B) `cbInS_open_bound`: from `JcsOpenBndInG … (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S …
  A ops ε`, `prH (RunAcc ∧ CensusOK (jcXr xJ … (wLog A)) ∧ Cl ∧ StInOpenFailG U cx epX … (jCsIOI U jcsEv xJ Rt.rootPos
  epX) G (A.runLog G).2 (opTrace …)) ≤ ε` — exactly the body of the privacy lane's `SWStg.CbInXG`; premises as
  `CBOpen.cbIn_open_bound`'s plus the census-to-`StgTrueAtC` step at `cx` (a twin of `PerInC.jcspi_inc_trueAtC`; asked
  the privacy lane whether `SWRun` has it);
- (C) `jcsOpenBndInS`: (A)'s premise at `cxS (cfg.pubAt s).maskTag Lq h64`, `SWEp.endpointClaimS …`,
  `Cl := CloseInJS … (wLog (jcProver Adv (sInRepS Lq cfg s)))`, `viDS cfg`, `pDS cfg`, S's run objects, the prover
  `jcProver Adv (sInRepS Lq cfg s)`, bound `epsInS qa := (qa·4,456,492 + 12,845,060 + 614·40 + 2·4,456,452)·2^-128`
  (route (3), `nX = 2`; the units already in `FixNXS.fixNX_le`). The tag argument is to be confirmed against S's IN-C
  opening rule when proved.

### Gated sred-g53: `JRunSoundClosure/GBlkS.lean` (item 2, the guarded block)

Gate sred-g53 PASSED (NONVACUITY OK 942, AXIOMS OK 1675 modules / 56,742 declarations; output SHA-256
`84f42b89f7531dc818b14365a6b928bb82208fdf62d2440a9153b001683525b7`; it also built root import `076f8dc6a`), commit
`97ba75aa1`, root import `f513f397c`.
- **`gBlk`**: the caller's flag `p1` and `|pre| ≤ nB j` before anything; stage absorbs, source part, frame operations;
  then the caller's flag `p2 sc` and `6 + |va| + |vh| ≤ nB j`; on success the terminal part and the tower operations,
  output `stage ++ (pre ++ tower)`, `true`; on the second guard's failure output `stage ++ pre` (all asked), `false`; on
  the first's nothing asked. So every operation asked is output (the design point: the source part's re-asks and the
  frame operations are on chain even when the block stops).
- **`gBlk_log_ok`**, **`gBlk_run_ok`** (both guards passing at the realized source value: `jcBlkOC`'s log and value);
  `trpC_pin`, `trpC_prj`, `pfx_left`, `pfx_drop`, `tower_split`, `opsN_trpC`;
- **`gBlk_trp`** (generic: when the block's output begins the rest of `W`, `PosC 0` and position `m + |output|`;
  premises `hsrc`, `hterm`: the components' re-ask / position-keeping facts);
- at S: `termS`, **`gBlkS`**, **`gBlkS_trp`** (component premises discharged by `SrcSkip.jcSrcOCs_log` and
  `PosBlkS.termS_trpW`). Fixture: flag off asks nothing (`fx_off_log`); failure control: flag on asks the two stage
  absorbs (`fx_on_log`).

Audit ("at S"): `gBlkS` at `jpS cfg sJ`, `fun _ => 23`, `(cfg.pubAt s).blockDigest`, `nBS cfg sJ`,
`jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0`, `jcTermOCHT (auLeaf lrV2OC.oc) (cfg.pubAt sJ).tags (jCfgV2 …)
(firstOCTA lrV2OC (cfg.pubAt s)) (nBS cfg sJ)` — the parameters of `SBHBr.vOCS`'s block computation. No v1 object.

### Gated sred-g54: `JRunSoundClosure/GLoopS.lean` (item 2, the guarded loop)

Gate sred-g54 PASSED (NONVACUITY OK 943, AXIOMS OK 1676 modules / 56,763 declarations; output SHA-256
`57aa01b8650a589b9b5a8c939916e3a35d9e460f059b7d6ad7d5d574033c9e19`; it also built root import `f513f397c`), commit
`c84b78934`, root import `c1fe1c683` (built by the next gate).

- **`gStep`**, **`gLoop`** (`RepOC.jcLoopOC` with a guarded block receiving the asked operations and an alive flag;
  nothing asked after the first block that stopped); `gStep_mono`, **`gLoop_mono`**; `trpC_ldec`;
- **`gStep_trp`** (one step: at most `2` counted positions, the position tag's peeks), **`gLoop_trp`** (`2·n`);
- at S: **`gLoopS`** (frame decoder `decFrameOCA lrV2OC (cfg.pubAt s)`, `posOC`, `gBlkS` with flags read from the
  asked operations), **`gLoopS_trp`** (premises discharged by `posOC_bounded`, `KeyFrS.decFrS_ldec_none`,
  `GBlkS.gBlkS_trp`). Fixture: one live step over a present segment logs exactly the two peeks (`fx_step_len`); failure
  control: not within `1` (`fx_step_not1`).

No premise carries a conclusion; nothing FOR VICTOR (constant unchanged, `nX_OUT = 56` still expected: IN-C's `2`,
the loop's `26·2`, OUT-C's decode `2`).

### Status of the brief's items

1. Interface entry: DONE (posted; statement only).
2. OUT-C twin: guarded block DONE (g53); guarded loop DONE (g54). NOT yet: the top level, the OUT-C items lemma,
   agreement on accepting runs (incl. a loop agreement lemma), `hoff` at `nX = 56` (plan below).
3. Step (c): NOT started; owes the posted `OpnIS` bound.
4. Final theorem at SUV: NOT restated (waits on (c) and the privacy lane's `DeployedV2V`).

## Plan for the next session (replaces the session-32 plan)

0. Root import of `GLoopS` (`c1fe1c683`) is built by the next gate (sred-g55).
1. The top level of OUT-C's twin and S's OUT-C stage prover by queries:
   - `sOutRepS` (S's OUT-C stage prover: `SBX.inPreD`'s prefix with `posOC`/`decOS`, then `RepOC.jcLoopOC` with
     `decFrameOCA lrV2OC` and `prj (blkOCJT …)` through 26 blocks, then `posOC` and `DecOutS.decOutS`, output
     `y.2 ++ rtOutcFrame … ++ stageRootOps … ++ fullOps …` as `Stages.RunPvO.jcsRepO`);
   - its twin: IN-C shape check (`RepTwI.okS`) with padding; `GLoopS.gLoopS` with the flags `f1`/`f2` = "the asked
     operations plus stage ++ pre (resp. plus the tower operations) stay paddable to OUT-C's header count `hdrLenS cfg
     sJ 26` and its squeeze count, every operation fitting `Lq`"; padding by squeezes then empty absorbs; OUT-C's decode
     with a shape check (`StageOpen.ProfO.jso_outc_partOk`), else a constructed OUT-C datum (`RepTwI.padD`'s twin);
   - the OUT-C items lemma (the `RepTwI.items_inC` twin from `StageOpen.ProfO`/`TrO`: on an output of OUT-C's profile
     shape the profile transcript's items are the output's `opItems`), giving `hW` at `W :=` the twin's output;
   - `hoff` at `nX = 56` via `PosCh.hoff_of_posC` (IN-C prefix 2 via `count_trpC`, loop `gLoopS_trp` at `n = 26`,
     OUT-C decode 2, decoders via `trpC_ldec`);
   - agreement on accepting runs (guards pass: the caps from `SBPar`/`sRS_hnB`, paddability exact on the honest
     schedule; `gBlk_log_ok`/`gBlk_run_ok` per block, a loop agreement lemma `gLoop` vs `jcLoopOC`).
2. Step (c): `OpnIS` (A)-(C) as posted, then BndO at the OUT-C twin.
3. The final theorem at `SUV` with `fixNX_le`, verdict conjunct from `DeployedV2V` (ii).

## Session 34 (the coordinator's order: item 2's top level, then step (c) with `OpnIS` (A)-(C) and BndO, then the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g67): merge commit `dca87be4e`; the main line was already contained. No `agy/*` branch
was announced for merge; `JPrivacy/DeployedV2V.lean` not yet announced gated.

### Gated sred-g55: `JRunSoundClosure/OutTwS.lean` (item 2, the top level and `hoff` at `nX = 56`)

Gate sred-g55 PASSED (NONVACUITY OK 945, AXIOMS OK 1678 modules / 56,851 declarations; output SHA-256
`357ab7fb7aff1e97e755469ccd15d2a8ef177c8d5eddf5f66ef587c1973985f3`; it also built root import `c1fe1c683`), commit
`5d77710a2`, root import `54ce32ba6`.

- Padding: `Pad hl hq L a` (adding the missing squeezes keeps at most `hl` operations, at most `hq` squeezes, every
  operation within `L`), `padH`, `fin`, `fin_length`, `fin_sq`, `fin_fit`, `fin_exact`, **`pad_pfx`** (prefix-closed),
  `pad_shape`, `tower_mem`, **`tower_shape`** (the tower's operations are paddable whatever the terminal transcript, so
  the second flag is computed before the terminal part runs).
- **`sOutRep`** (OUT-C's stage prover by queries: `SBX.inPreD`'s prefix, `RepOC.jcLoopOC` through `nb` blocks, the
  position tag, OUT-C's decoder; output `y.2 ++` OUT-C's part steps on the decoded datum, `[]` where a segment or decode
  is missing), `okIn`, `selD`, `outT`, **`sOutRepT`** (the padded twin: IN-C kept when shaped and paddable, the guarded
  loop `GLoopS.gLoop`, then the position tag and the decoder; output ALWAYS `outT a dd = fin a ++` part steps on a
  shaped datum).
- **`sOutRepT_out`** (output `outT a dd`, `hdr <+: a`, `Pad a`, `dd` shaped), **`outT_items`** (the OUT-C items lemma:
  the profile transcript's items on `outT a dd` are its items, `ProfI.jso_rtTr_I` at `jsoPfI hl hq pO`), `trpC_seq`,
  **`sOutRepT_trp`** (`PosC (2·nb + 4)`), **`sOutRepT_hoff`** (any kind at OUT-C's profile on the code's chain).
- Generic: `gBlk_out`, `fl1`/`fl2` (the flags), **`gBlk_pad`**, **`gLoop_pad`** (the guarded block/loop keep the asked
  operations paddable).
- At S: `blkS` (`SBHBr.blkRepS`'s block computation), **`sOutRepS`**, `f1S`, `f2S`, **`sOutRepTS`**, and
  **`sOutRepTS_hoff`**: for every `hl hq pO` with S's header paddable (`hP0`) and `preSq ≤ pre` (`hps`), every kind at
  `jsoPfI hl hq pO` on the code's chain: at most `56` off-chain positions (IN-C's `2`, the loop's `26·2`, OUT-C's `2`).
  `nX_OUT = 56` confirmed; the constant is unchanged (`FixNXS.fixNX_le`).

Audit ("at S" = S's actual objects): `sOutRepS`/`sOutRepTS` use `clsHdrOf cfg.hw s`, `(cfg.pubAt s).stmtDigest`,
`posOC`, `decOS Lq cfg s`, `decFrameOCA lrV2OC (cfg.pubAt s)`, `decOutS Lq cfg s`, S's OUT-C verifier
`(cfg.pubAt s).output` (the one `WireVerify.stageSteps` runs), `inOpsJ (viDS cfg) (pDS cfg) rcCx0`,
`prj (blkOCJT (auLeaf lrV2OC.oc) (jpS cfg sJ) …)`, `GBlkS.gBlkS`. No v1 object. `hl`, `hq`, `pO` are universally
quantified (the kinds' profile at S picks them); `hP0`, `hps` are public count facts of that profile.

### Gated sred-g56: `JRunSoundClosure/OutAgS.lean` (item 2, the loop agreement lemma)

Gate sred-g56 PASSED (NONVACUITY OK 946, AXIOMS OK 1679 modules / 56,866 declarations; output SHA-256
`2cdb9eadcb5b57c91e83bd30dc215a7c11a7bdbfc35b11413ed91b9fb69a91ba`; it also built root import `54ce32ba6`), commit
`018cac7cf`, root import `30ce1005d` (built by the next gate).

- `jcLoopOC_step_mono`, `gbF` (the guarded block with the flags `fl1`, `fl2`), `CapAt` (block `j`'s caps from the stage
  prover's state: when its frame decodes, `|pre| ≤ nB j` and `6 + |va| + |vh| ≤ nB j` at the realized source value
  `GBlkS.scAt`);
- **`gLoop_agree`** (THE LOOP AGREEMENT LEMMA): with `CapAt` at every step of the stage prover's loop and its final
  operations a prefix of a paddable `W0`, the guarded loop has `jcLoopOC`'s log and its value alive (each flag passes by
  `pad_pfx`, the tower's by `tower_shape`; per block `GBlkS.gBlk_log_ok`/`gBlk_run_ok`). Fixture: one step's agreement
  (`fx_agree1`); failure control: a dead loop stays dead (`fx_dead`).

No premise carries a conclusion (`CapAt`, `Pad W0` are facts of accepted runs, to be discharged at S); nothing FOR
VICTOR; the constant is unchanged.

### Status of the brief's items

1. Item 2 top level: S's OUT-C stage prover by queries (`sOutRepS`) DONE; its padded twin (`sOutRepTS`) DONE; the OUT-C
   items lemma (`outT_items`) DONE; `hoff` at `nX = 56` (`sOutRepTS_hoff`) DONE; the loop agreement lemma
   (`gLoop_agree`) DONE (generic). NOT yet: agreement on accepting runs AT S (`sOutRepTS` vs `sOutRepS` on every
   `RunTrace` of S's objects), which needs, on S's traces:
   (a) the counts: the stage prover's operations through the 26 blocks number `hl` with `hq` squeezes (pick
       `hl := 8 + 2 + (jIncPart (pDS cfg)).len + jBlksLen (nBS cfg sJ) 26` and `hq` := their squeeze count; S's twin of
       `HdrSq.jcBlkD_count` / `HdrRep.jcRep_hsq` for `blkS`), giving `Pad W0` and `hP0` (header paddable);
   (b) `CapAt` along the loop from acceptance (`SBPar.sRS_hnB` and the frame caps, through `RepOC.jcRepOC_runH`-style
       trace equations at S: `iRL_pos`, `decFrameOCA_run`);
   (c) IN-C: `okS_of_acc` (exists) and `Pad (hdr ++ bind ++ inOps)` from (a) by `pad_pfx`;
   (d) OUT-C's tail: the decoded OUT-C datum has `jIncPart pO`'s shape (`ProfO.jso_outc_partOk` at S's OUT-C contracts
       `pA`, `pH` for `(cfg.pubAt s).output`), so `selD` keeps it and `fin_exact` removes the padding.
   Estimate 500-800 lines, one to two sessions.
2. Step (c): NOT started (`OpnIS` (A)-(C) as posted, unchanged; then BndO at `sOutRepTS` with `prob_le_bind`,
   `hoff := sOutRepTS_hoff`).
3. Final theorem at SUV: NOT started (`DeployedV2V` not yet announced gated).

## Plan for the next session (replaces the session-33 plan)

0. Root import of `OutAgS` (`30ce1005d`) is built by the next gate (sred-g57).
1. Agreement at S (item 1 (a)-(d) above): first the counts (a), then caps (b), then the trace theorem
   `sOutRepTS_agree_trace` (twin of `RepTwIT.sInRepTS_agree_trace`).
2. Step (c): `OpnIS` (A)-(C) as posted (post any type change on the log first), then BndO with `prob_le_bind` at the
   twins (`sInRepTS_hoff` at `nX = 2`, `sOutRepTS_hoff` at `nX = 56`).
3. The final theorem at SUV with `FixNXS.fixNX_le`, verdict conjunct from `DeployedV2V` (ii), once announced gated.

## Session 35 (the coordinator's order: agreement on accepting runs at S (a)-(d), then step (c), then the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g68..g70): merge commit `be67bb46a` (root-import conflict: both sides kept, no
duplicates); the main line was already contained. No `agy/*` branch was announced for merge; `JPrivacy/DeployedV2V.lean`
not yet announced gated.

### Gated sred-g57: `JRunSoundClosure/OutCntS.lean`, `OutAgTS.lean` (item 1 (a)-(c))

Gate sred-g57 PASSED (NONVACUITY OK 952, AXIOMS OK 1685 modules / 56,961 declarations; output SHA-256
`3a7d4c7aa441147a64eaf04b0b854b5d315eb61b4b7172482ae9f68e90039cb6`; it also built root import `30ce1005d` and the
merge), commit `d59a9a125`, root import `dad66f70e` (built by the next gate).

- `OutCntS` (on every trace `T : TrS Lq hL20 cfg sJ s l segs G`, i.e. `SBTrace.JTraceG` at S's entry, run record, stage
  steps and joint tower at `s`, block parameters `jpS cfg sJ`, later chain `laterChainR lrV2`, first rung `fHS cfg sJ`):
  `sqBlks`, **`blockRun_sqG`** (generic: a block stage's ops have `HdrSq.jcBlkSq` squeezes), **`jpre_sqG`** (generic:
  twin of `jpre_lengthG` for squeezes); `hlS cfg sJ = 8 + 2 + (jIncPart (pDS cfg)).len + jBlksLen (nBS cfg sJ) 26`,
  `hqS cfg sJ = (jIncPart (pDS cfg)).sq + sqBlks (jcBlkSq (jpS cfg sJ) 23 jCntA jCntH) 26` (statement-free);
  `W0S T = preOpsG (rtSJ …) 23 T 26`; **`w0S_len`**, **`w0S_sq`**, `w0S_fit`, **`w0S_pad`** (`Pad (hlS) (hqS) Lq (W0S T)`,
  exact); `okS_trace`; **`loopS_trace`** (S's stage-prover loop on the trace); `blkS_eq` (`blkS` = `jcBlkOC` at
  `jcSrcOCs`, `termS`); **`capAtS`** (`OutAgS.CapAt` at every block, from `sRS_hnB`, `jcBlkOps_splitG`, `jcSrcRepsG`).
- `OutAgTS`: `jcLoopOC_mono`; **`sOutRepT_agree`** (generic agreement of the twin with `gbF` and the stage prover with
  `jcBlkOC`); **`sOutRepTS_agree_trace`** (at S): for every trace `T` and `hOut : RtPartOk Lq (jIncPart pO)
  (rtOutcData (cfg.pubAt s).output T.outSeg)`, `(sOutRepTS … pO (hlS cfg sJ) (hqS cfg sJ) (segs G)).runLog G =
  (sOutRepS … pO (segs G)).runLog G` (premises also `hhf`, public, and `hL20`).

Effect on `sOutRepTS_hoff`'s premises: at `(hl, hq) := (hlS cfg sJ, hqS cfg sJ)`, `hP0` (S's header paddable) follows by
`OutTwS.pad_pfx` from `w0S_pad` on any trace (the header is a prefix of `W0S T`); as a statement-free fact it is
`8 ≤ hlS`-style arithmetic (`sqN hdr = 0`, header fits by `hhf`), to be stated when `hoff` is used; `hps` is a fact of
`pO` (`jso_pO_pre`-style, `preSq ≤ pre` for OUT-C's part). Both public.

Audit ("at S"): `TrS` at `sES`/`sRS cfg (icsDS hL20 cfg)`/`sIS`/`sJTS` at `s`, `jpS cfg sJ`, `laterChainR lrV2`,
`(cfg.pubAt sJ).tags`, `jCfgV2 (cfg.pubAt sJ).blockKey …`, `fHS cfg sJ` (as `SBHBr.replaysS`); decoders `decOS`,
`decFrameOCA lrV2OC`, `decOutS`; blocks `blkRepS`. No v1 object. No premise carries a conclusion; nothing FOR VICTOR
(constant unchanged).

### Item (d) plan (OUT-C's datum shape at S; not started in Lean)

`(cfg.pubAt s).output = LeafRuleExec.shdP_outcVR lrV2 P₀.stageTag P₀.statement P₀.weightsDigest P₀.outRow s.verdict`
(`outcVAtR`: v1's `outcVAt` with `maskVerify := maskFieldR lrV2 tag 8`, `pcsVerify`/`bVerify` through `pcsAtR lrV2`).
Pieces: (1) `jso_outc_partOkR`: twin of `ProfO.jso_outc_partOk` generic in the leaf rule (`RtIncLJ.rt_mask_trR`,
`PcsOkLJ.RtPcsL.tr`), part `jsoPOR`; (2) S's contracts `pA`/`pH := PcsOkLJ.rcPcsAtR … tag 12 2 256 rows (rfl)`;
`hcnt` (`nA = 29`, `nH = 10`), `hgt`, `hgeomLO` from v1's generic `rc_outcSlots_counts`, `rc_outcGeom_gt`,
`rc_outcBounds` (the `bp`/`geom`/`lay` fields of `outcVAtR` are `outcVAt`'s); (3) a statement-free `pOS cfg` (`jsoPOR`
at verdict `0`) with `jIncPart` equal at every verdict (`rc_outcV_geom`, `rc_shapeLen_congr`, `rc_outcV_draws`, as
`rcOutcAt.hpre`/`hpsq`); (4) the forward OUT-C step (`stageStepsPub … .outC = some → jOutcVerify … = .ok`, twin of
`Stages.RunRd.jcsr_outC_ok`); (5) the decoder's shape on `T.outSeg` (`OutWire.decodeJointOut_spec` →
`decodeStage (gOut V)` → `RunPvO.jcspo_dec_shape`, `CoreShape` → `SlotsShape` and the group counts). Estimate 300-450
lines, one session.

### sred-g58: `JRunSoundClosure/OutShS.lean` (item 1 (d): OUT-C's datum shape at S)

Gate sred-g58 PASSED (NONVACUITY OK 953, AXIOMS OK 1686 modules / 56,981 declarations; output SHA-256
`1d9bbad974f97924fd9ed015b53d6e055f74c44992c9385d39980b8f8980b4ad`; it also built root import `dad66f70e`), commit
`421518ba0`, root import `81501f130` (built by the next gate).

- Generic in the leaf rule: `JsoPcsAR`, `JsoPcsHR` (`PcsOkLJ.RtPcsL lr` at OUT-C's `A`/`H` verifiers), `jsoPOR` (twin of
  `ProfO.jsoPO`), **`jso_outc_partOkR`** (twin of `ProfO.jso_outc_partOk`: `M` by `RtIncLJ.rt_mask_trR`, openings by
  `RtPcsL.tr`); `stagePub_outCS` (the installed stage record's accepted OUT-C step is an accepted `jOutcVerify`).
- S's OUT-C verifier form `voG tag O geo v` (`LeafRuleExec.outcVAtR lrV2 … (rcVerdict O v) (shdP_outcGeo …) shdP_stgDim
  R13.blkDim 27 2 2 256 256`), contracts `pAG`/`pHG` (`rcPcsAtR lrV2 … O.lt 2 256`), `pOG`, **`pO_eqG`** (the part is
  verdict-free; proved at an abstract base `O` through `rc_outcLay_verdict`, `rc_outcDraws_verdict` — `rfl` on S's
  concrete data timed out); at S `oPubS`, `voS`, `pubAt_outputS` (`rfl`), `h15S`, **`pOS cfg`** (statement-free OUT-C
  part: `M` count 8, claim counts 29/10, groups `outcAGroups`/`outcHGroups`).
- **`hOutS`**: on every trace `T` of S, `RtPartOk Lq (jIncPart (pOS cfg)) (rtOutcData (cfg.pubAt s).output T.outSeg)`
  (from `T.houtC`; decoder shape via `T.hdecOut`, `OutWire.decodeJointOut_spec`, `RunPvO.jcspo_dec_shape`; counts and
  slot bounds from the generic `rc_outcSlots_counts`, `rc_outcBounds`, `rc_outcGeom_gt`).
- **`sOutRepTS_agree_traceS`**: ITEM 1 DONE AT S: for every trace `T` of S, `(sOutRepTS Lq cfg sJ s d0 (pOS cfg) (hlS cfg sJ)
  (hqS cfg sJ) (segs G)).runLog G = (sOutRepS Lq cfg sJ s d0 (pOS cfg) (segs G)).runLog G`; premises `hhf` (public,
  `FarDepSJ.hhf_of_pinS`), `hL20`.

Audit ("at S"): `voS` is `(cfg.pubAt s).output` by `rfl` (rule `lrV2`: `maskFieldR lrV2`, `pcsAtR lrV2`); the decoder is
S's `runStepsR lrV2` `decodeOut` (`expandOutR lrV2`); no v1 `maskField`/`pcsAt` in any S statement (the generic v1
lemmas used read only `bp`/`geom`/`lay`, which `outcVAtR` shares with `outcVAt`). No premise carries a conclusion;
nothing FOR VICTOR (constant unchanged).

Remaining public fact for using `sOutRepTS_hoff` at `(hlS, hqS, pOS)`: `hP0` (`Pad (hlS) (hqS) Lq (clsHdrOf …)`, i.e.
`8 + hqS ≤ hlS` and the header's fit by `hhf`; arithmetic: each part's squeezes are at most its operations) and `hps`
(`(jIncPart (pOS cfg)).preSq ≤ .pre`, from `pOS`'s single phase `11 + shapeLen` vs `2 + shapeSq`). Not yet stated.

### Status of the brief's items

1. Agreement at S: DONE (a)-(d). `OutShS.sOutRepTS_agree_traceS` (premises `hhf` public, `hL20`). `hP0`/`hps` at
   `(hlS, hqS, pOS)`: public arithmetic facts, not yet stated (see above).
2. Step (c): NOT started (`OpnIS` (A)-(C) as posted, then BndO with `prob_le_bind` at `sInRepTS` (`nX = 2`) and
   `sOutRepTS` (`nX = 56`) at the profile `jsoPfI (hlS) (hqS) (pOS)`, agreement from `RepTwIT.sInRepTS_agree_trace`
   and `OutShS.sOutRepTS_agree_traceS`). Note for (c): the twins take a FIXED statement `s`; at the final theorem the
   statement is the prover's `(P.run G).1`; the event must be split per statement or the twins read at `aF` families.
3. Final theorem at SUV: NOT started (`DeployedV2V` not announced gated).

## Plan for the next session (replaces the session-34 plan)

0. Root import of `OutShS` (`81501f130`) is built by the next gate (sred-g59).
1. `hP0`, `hps` at `(hlS cfg sJ, hqS cfg sJ, pOS cfg)` (arithmetic: squeezes ≤ operations per part and per block;
   `pOS`'s `2 + shapeSq ≤ 11 + shapeLen`).
2. Step (c): `OpnIS` (A)-(C) as posted (post any type change first), then BndO at the twins.
3. The final theorem at SUV with `FixNXS.fixNX_le`, verdict conjunct from `DeployedV2V` (ii), or over an abstract
   verify with (ii) as a parameter if it is still missing.

## Session 36 (the coordinator's order: hP0/hps, then DeployedV2V taken over from the privacy lane's draft, then step (c), then the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g73..g75): merge commit `2c5371790`; the main line was already contained. No `agy/*`
branch was announced for merge.

### Gated sred-g59: `JRunSoundClosure/OutPadS.lean`, `JPrivacy/DeployedV2V.lean`, `JRunSoundClosure/BndTwS.lean`

Gate sred-g59 PASSED (NONVACUITY OK 961, AXIOMS OK 1694 modules / 57,185 declarations; output SHA-256
`f53596ba62a2a909019cfd3aa3d77b79e0f557a85b379b274055bc96b494193e`; it also built root import `81501f130` and the
merge), commits `08ef10afd` (DeployedV2V), `08aad273f` (OutPadS, BndTwS), root import `e2e0e8fef` (built by the next
gate).

- `OutPadS` (item 1, DONE): `part_sq_le`, `shapeSq_le_defOffG`, `shapeSq_le_defOff`, `jcBlkSq_le`, `sqBlks_le_jBlksLen`,
  `jsoPOR_ps`; at S `hpsDS`, **`hpsOS`** (`hps` at `pOS`), **`hP0S`** (`Pad (hlS cfg sJ) (hqS cfg sJ) Lq (clsHdrOf cfg.hw s)`
  from `hhf s` alone), **`sOutRepTS_hoffS`** (`nX = 56` at `(hlS, hqS, pOS)`, premises `hL20`, `hs`, `hL`, `hhf`, `hC`:
  all public).
- `DeployedV2V` (taken over from the privacy lane's uncommitted draft, read only from its worktree): `entryAtV`
  (transcript only when `s.verdict ≤ 1`, docstring cites `classify.rs:1473`, and `:1551` for `new_chunk_prover`),
  `jDeployedShieldProtocolSV`, `jDeployedShieldProtocolSUV`; (i) `jDeployedSV_prove`, `jDeployedSUV_prove`
  (definitional; closed by `dsimp only` because a bare `rfl` timed out at `whnf`); (ii) `jDeployedSV_verify_sound`,
  `jDeployedSV_verify_some_sound`, `jDeployedSUV_verify_sound`, `jDeployedSUV_verify_some_sound`; (iii)
  `jDeployedSV_verify_eq_of_le`, `jDeployedSUV_verify_eq_of_le`; `*_verify_true_iff`, `*_verify_false_of_gt`,
  `jDeployedSV/SUV_prove_ok_verifies`, field equalities, `jDeployedSUV_opensIn_of`. Changes against the draft: (1) its
  `2^64` wraparound section (`jDeployedS_verdict_wrap_eq` and four private lemmas) did not compile on this branch
  (kernel deep recursion, an unknown `Exec.StageV.StageCore`, a `whnf` timeout): removed, stated as an argument in the
  docstring; (2) its non-vacuity used `jDeployedConfigSHdr`, `jAdmRun`, `jAdmTok`, which exist only as uncommitted edits
  of `DeployedV2Inst.lean` in the privacy lane's worktree: replaced by a fixture on the committed
  `jDeployedConfigS jZeroRun`: at `fxStmt0` (verdict 0) `entryAtV` builds the transcript and `SV`/`SUV` verify equals
  `S` verify at every oracle and frame list; at the same fixture with verdict 2 (`fxStmt2`) no transcript and
  `SV`/`SUV` refuse at every oracle and frame list. An unconditional ACCEPTING receipt fixture is not available in the
  tree (honest acceptance at the leaf rule is the J8 lane's open b1 item).
- `BndTwS` (step (c), the probability step): **`prob_le_twinX`** (twin bound with `nX` counted positions),
  `atStmt`, `sndOC`, `bind_atStmt_runLog`, **`offAt_congr`**, **`hoff_stmt`**, **`prob_le_twinStmt`** (the kind's event
  at the stage prover read at the prover's OWN statement, one `bndB K qa qR nX` term: no union over statements);
  `sInRepT_bounded`, `qRIS`, **`sInRepTS_bounded`**; **`bndInS`** (IN-C at S: every kind at `jsoPfI 10 0 (pDS cfg)`
  on the code's chain, every prover `P : OC (ClsStmt × frames)` of `qa` queries: `Pr[RunAcc at the aF families of P ∧
  K.Ev (P.bind (atStmt (sInRepS Lq cfg)))] ≤ bndB K qa (qRIS cfg) 2`; premises `hp` (header pin), `hs`, `hL`, `hC`).

Constant note (correction to post, within `2^33`, not FOR VICTOR): `FixNXS.fixNX_le` charges IN-C's collisions at
replay size `613` (`614·40`). At S the IN-C twin decodes by queries, so its query bound is `qRIS = 1 + 8 + 2 + 14,080 +
(2 + 602) = 14,695`; the collision term becomes `14,696·40 = 587,840` units (+563,280). OUT-C's twin bound `qROS`
(not yet proved) includes the frame decoders, the position peeks and `decOutS` (11,008) on top of `oO = 1,241,905`;
at `32` units per query the increase is `32·(qROS − 1,241,905)`. Room in `fixNX_le`: `1,134,790,546` units.

Audit ("at S"): `bndInS` uses `sES`/`sRS cfg (icsDS hL20 cfg)`/`sIS` read at `P`'s statement (`FinASJ.aF`),
`sInRepS`/`sInRepTS` (`decOS` at `lrV2OC`, `posOC`, `clsHdrOf cfg.hw s`), `sInRepTS_agree_trace` at
`cfg.baseEntry`. No v1 object. No premise carries a conclusion; nothing FOR VICTOR.

### Status of the brief's items

1. `hP0`, `hps`: DONE (`OutPadS`).
2. DeployedV2V: DONE (gated, see above).
3. Step (c): the probability step DONE generically (`prob_le_twinStmt`) and for IN-C at S (`bndInS`). NOT yet:
   (a) OUT-C's twin query bound `qROS` and `bndOutS` (agreement needs a `JTraceG` at S's families from `RunAcc` at the
   `aF` families, as `SBX`/`SBHBr` do; `hoff` by `sOutRepTS_hoffS`); (b) the event inclusion at S (the `OpnIS` (A)-(C)
   bound): S twins of `XI` (extraction at `SWExt.cxS`, salted, `SaltXJ.sOpenX_fail_run`), `AlvI`/`ClmI` (IN-C),
   `ClmO` (OUT-C), the kinds data valid at `lrV2`'s readers (`jso_DI_valid`/`jso_DO_valid` twins); estimate 1,500-2,500
   lines; (c) `fixNX_le` re-stated with `qRIS`, `qROS`.
4. Final theorem at SUV: NOT started (needs 3).

## Plan for the next session (replaces the session-35 plan)

0. Root imports of `OutPadS`, `DeployedV2V`, `BndTwS` (committed after g59) are built by the next gate (sred-g60).
1. `qROS` (OUT-C twin query bound) and `bndOutS` (OUT-C probability step at the prover's statement, `nX = 56`).
2. The fixed part re-stated with `qRIS`, `qROS` (post the numbers).
3. The S cover twins for (A)-(C) (extraction at `cxS`, kinds data at `lrV2`, `ClmI`/`ClmO`), then BndI/BndO at S.
4. The final theorem at SUV with `DeployedV2V` (ii).

## Session 37 (the coordinator's order: qROS and bndOutS, then the OpnIS (A)-(C) event inclusion, then fixNX_le restated, then the final theorem at SUV)

Merged `claude/seal-j8` (gated sj8-g76..g78; fast-forward to `1d3fcfd84`, which already contained this branch at
`601a3007f`); the main line was already contained. `claude/seal-j7c`, `claude/seal-j7b`, `claude/seal-j7` announced no
new gated work since the restart (J7c's `60365d783` is the earlier `agy-j7c-g1` batch the coordinator moved the branch
to; its fixes are J7c's first item), so they were not merged. No `agy/*` branch was announced for merge.

### Gated sred-g60: `JRunSoundClosure/BndOutS.lean`, `JRunSoundClosure/FixNXS2.lean`

Gate sred-g60 PASSED (NONVACUITY OK 967, AXIOMS OK 1700 modules / 57,279 declarations; output SHA-256
`7de9ea702816755047848fcf5b8c870ae110905c1c39693f62277d15f0f5f35f`; it also built root import `e2e0e8fef` and the
merge of `claude/seal-j8`), commit `3c04d165a` (`git diff` of both files against it empty), root import `4edfa4cc1`
(built by the next gate).

- `BndOutS` (item 1, DONE): generic **`gBlk_bounded`** (the guarded block asks at most `jcBlkOC`'s budget),
  **`gStep_bounded`**, **`gLoop_bounded`** (`n·c`), **`sOutRepT_bounded`**; at S **`gBlkS_bounded`** (`47,742`,
  `QCntS.qbS_eq`), `qROS := 1,353,577`, **`qROS_eq`** (`1 + 8 + 2 + 14,080 + (2 + 602) + 26·(2 + 3,328 + 47,742) + (2 +
  11,008)`), `qROS_pre` (`qROS = QCntS.qPreS`: the twin asks what the recording pass asks), **`sOutRepTS_bounded`**
  (every block statement, statement, default source, part, profile counts and segment list), `hlS_const`, `hqS_const`
  (OUT-C's profile counts are statement-free, through `SBPar.jpS_const`); **`bndOutS`** (OUT-C at S, at the prover's own
  statement): for every kind at `jsoPfI (hlS cfg s0) (hqS cfg s0) (pOS cfg)` on the code's chain and every prover `P`
  of `qa` queries, `Pr[RunAcc at S's families read at P's statement (aF sES/sRS/sBS/sIS/sBTS/sJTS, aSg P) ∧ K.Ev
  (P.bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg)))] ≤ bndB K qa qROS 56`. Agreement on accepted runs:
  `OutShS.sOutRepTS_agree_traceS` on the trace of the run at the prover's statement (the trace's block parameters are
  `jpS cfg s` and its tower `fHS cfg s`, both read at that statement: `sBS`/`sBTS` unfold to them); `hoff`:
  `OutTwS.sOutRepTS_hoff` with `OutPadS.hP0S s0 s` and `hpsOS`. Premises `hs`, `hL`, `hhf`, `hC`, `hL20`: public.
- `FixNXS2` (item 3, DONE): **`fixNX2_eq`**: `ocsBase + 2·12,845,060 + 14,696·40 + 32·1,353,578 + 58·4,456,452 =
  7,459,280,830` units of `2^-128` (`+563,280` IN-C, `+3,573,504` OUT-C against `FixNXS.fixNX_eq`); **`fixNX2_le`**:
  `≤ 2^33`, about `2^-95.20` (`log2 = 32.7964`); `fixNX2_room`: `1,130,653,762` units left; `fixNX2_qRIS` (`qRIS cfg =
  14,695`), `fixNX2_qROS`. Not FOR VICTOR (within `2^33`).

Audit ("at S"): `bndOutS` reads `sES`/`sRS cfg (icsDS hL20 cfg)`/`sBS`/`sIS`/`sBTS`/`sJTS` at `P`'s statement,
`sOutRepS`/`sOutRepTS` at `(s, s)` (`jpS cfg s`, `decOS`, `decFrameOCA lrV2OC`, `decOutS`, `blkS`/`gBlkS` at
`auLeaf lrV2OC.oc`, `firstOCTA lrV2OC`, `jCfgV2`), the part `pOS cfg` (S's OUT-C verifier `outcVAtR lrV2`). No v1 object.
No premise carries a conclusion.

### Item 2 (the OpnIS (A)-(C) event inclusion): inventory and plan (not started in Lean)

The v1 template is `StageOpen.BndI.jso_bndI` (and `BndO.jso_bndO`): on an accepted trace, the stage prover's
operations (`jcRep_run`), the twin's output, the profile's goodness, then the cover `AlvI.jso_coverI` (three kinds
doomed-and-alive, or no doomed `M`/`opA` entrant) and the good case `ClmI.jso_clmI`, outside the twin's two extraction
events (`XI`). At S every leaf-dependent step changes; available on this branch at the salted leaf: `RtIncLJ`
(`RtIncL`, `rt_mask_trR`, `jInc_opsR`, `MaskOkL`), `PcsOkLJ` (`RtPcsL`), `AliveSJ` (`RhXOkCS`, `eb_opB_aliveS`,
`ex_xB_aliveS`), `OpXCSJ` (`RkPcsAtL`, `jfx_inc_opXCS`), `SaltXJ.sOpenX_fail_run`, `SWExt.cxS`, `SWOpen`
(`JcsOpenInOkG`, `StInOpenFailG`). None of `AliveI`/`AlvI`/`ClmI`/`XI` has an S twin yet. Files, in order:
1. `OpnXS` (~400 lines): `XI` at `cxS`: `jso_xokI_A`/`_H`/`jso_xmokI`/`jso_xokEI` twins outside the salted
   extraction event of the IN-C twin `sInRepTS` (`sOpenX_fail_run`; constant `OpenCSJ.ocs_sx_u126`, unchanged);
2. `OpnAlS` (~600 lines): `AliveI.jso_inc_opA`/`opH`/`M`/`opX` at `RtIncL lrV2` (`rt_mask_trR`, `RtPcsL`,
   `jfx_inc_opXCS`), `AlvI.jso_alI_*`/`jso_coverI` twins (kinds data valid at `lrV2`'s readers: `jso_DI_valid` twin);
3. `OpnClS` (~500 lines): `ClmI.jso_clmI` twin: `JcsOpenInOkG` at `cxS`, `SWEp.endpointClaimS`;
4. `OpnIS` (~300 lines): (A) `jcsOpenEvInG`/`JcsOpenBndInG`, (C) `jcsOpenBndInS` (kinds by `BndTwS.bndInS` at
   `nX = 2`, extraction terms), (B) `cbInS_open_bound` (needs the census-to-`StgTrueAtC` step at `cx`: asked of J7c,
   SWRun);
5. OUT-C: `ClmO` twin and `jcsOpenBndOutS` by `BndOutS.bndOutS`.
Estimate unchanged: 1,500-2,500 lines, three to four sessions.

### Status of the brief's items

1. `qROS`, `bndOutS`: DONE (gated).
2. OpnIS (A)-(C): NOT started in Lean (plan above).
3. `fixNX_le` restated: DONE (`FixNXS2.fixNX2_le`: `7,459,280,830 ≤ 2^33`, about `2^-95.20`).
4. Final theorem at SUV: NOT started (needs 2).

## Plan for the next session (replaces the session-36 plan)

0. Root imports of `BndOutS`, `FixNXS2` (committed after this gate) are built by the next gate (sred-g61).
1. Item 2 in the order above: `OpnXS`, `OpnAlS`, `OpnClS`, `OpnIS`, then OUT-C's.
2. The final theorem at SUV with `FixNXS2.fixNX2_le`, `DeployedV2V` (ii), `bndInS`, `bndOutS`.

## Session 38 (the coordinator's order: the OpnIS (A)-(C) event inclusion, the XwLS charge in the restated fixed part, then the final theorem at SUV)

Merged the announced gated lane work: `claude/seal-j7c` @ `f640c88ce` (sj7c-g9: SWTru, SWInCP), `claude/seal-j7b` @
`0fb2ec19d` (sj7b-g10r: SBLw/SBLs/SBVw and the rest of the batch), `claude/seal-j7` @ `9f67a4897` (sj7-g53: BatZ*,
BatRA), `claude/seal-j8` @ `3fa815b26` (sj8-g79: JHonest/OpenRJ); the main line was already contained. No root-import
conflict, no duplicate import line. No `agy/*` branch was announced for merge.

Gate sred-g61 PASSED on the merged tree (NONVACUITY OK 995, AXIOMS OK 1728 modules / 57,534 declarations; output
SHA-256 `e7ab53f2705b31f0e4910178c6f280c2fe7d87ba59d892df040fdd187f4ccf61`; it built root import `4edfa4cc1` and the four
merges).

### Gated sred-g62: `JRunSoundClosure/FixNXS3.lean`, `JRunSoundClosure/OpnXS.lean`

Gate sred-g62 PASSED (NONVACUITY OK 997, AXIOMS OK 1730 modules / 57,568 declarations; output SHA-256
`1b3fad6afc6e182f35cf7d253a43e8540d21506ea04c3d6ce4719664fb4ee089`), commit `82d2fe99e` (`git diff` of both files
against it empty), root import `221ce7aad` (built by sred-g63).

- `FixNXS3` (item 2, DONE): **`xw_units`** (one later rung's `XwLS` bound `4·(collBound T + (2T² + 2T)/|Dig|)` is at
  most `16·qa + 16` units of `2^-128` for `qa < 2^100`, `T ≤ qa + 2^63`: below `2^64` total queries `collBound ≤ 1`,
  the quadratic term `≤ 3`; above, `T ≤ 2·qa`), **`xwLS_units`** (the event itself, through `CenSrcSJ.xwLS_bound`),
  **`xw26_units`** (26 rungs: `416·qa + 416`); **`fixNX3_eq`**: `ocsBase + 2·12,845,060 + 14,696·(40 + 16) + (32 +
  16)·1,353,578 + 58·4,456,452 + 26·16 = 7,481,173,630` units; **`fixNX3_le`** `≤ 2^33` (log2 `32.8006`, about
  `2^-95.20`); `fixNX3_room` `1,108,760,962`; `fixNX3_delta` (`+416` XwLS, `+16·14,696` IN-C and `+16·1,353,578` OUT-C
  extraction terms against `FixNXS2`); **`fixNX3_perQ`**: per query `52,346,368 + 416 + 32 = 52,346,816 ≤ 2^28`.
  Constant note: the extraction terms are new accounting found while writing `OpnXS` (S's openings have one salted
  extraction event per row count: IN-C four where v1 charged two, OUT-C three where v1 charged one). Within `2^33`:
  not FOR VICTOR.
- `OpnXS` (item 1, piece 1, DONE): §1 generic: `wkS` (the verifier's salted Merkle work on an opening's columns),
  **`XOpS`** (one opening's salted extraction event: root named by the prover's output, opens under
  `saltedMerkleEncB` of `rows`-word columns, queries asked, `sOpenX` at the cut does not return it), **`xOpS_u126`**
  (`≤ u126 q 2`), `wkS_queries`; §2 the facts outside it: **`RhXOkS`**/**`xokS_AH`** (`A`, `H`: verifying columns
  under `colLeafR lrV2` are `SWExt.cxS`'s at the header's root, the cut and bytes `stgCsvG` reads through the stage
  view), `cxS_of_ext`, **`RhXMOkS`**/**`xokS_M`** (`M`: from `RtIncLJ.MaskOkL lrV2`, `colsG cxS` at every sampled
  index), **`xokS_X`** (the endpoint: `AliveSJ.RhXOkCS` with the root named by the output); §3
  `inPreD_log_ret`, `inPreD_run_dec`, **`sInRepXS`** (S's IN-C stage prover with the decoded segment and the statement
  in its output), **`sInRepXS_log`** (always `sInRepS`'s log), **`bindX_log`** (at the prover's own statement, the log
  of `P.bind (atStmt (sInRepS Lq cfg))`, `bndInS`'s prover), **`sInRepXS_bounded`** (`qRIS cfg`),
  **`sInRepXS_trace`** (on every `RunTrace` of S's entry/run record/stage steps at `s`: output `(some T.inSeg, s)`).
  NV: `u126 (2^64) 2 < 1`, `fx_sOpenX_none`, `fx_rhXOkS_nil`.

Audit ("at S"): `sInRepXS` is `RepTwI.sInRepS`'s computation (`clsHdrOf cfg.hw s`, `(cfg.pubAt s).stmtDigest`,
`posOC`, `decOS Lq cfg s`, `inOpsJ (viDS cfg) (pDS cfg) rcCx0`, `stgInS cfg s`); the trace lemma is at
`iEH (entryAt base …)`, `iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s)`, `iI (cfg.pubAt s)`; the facts read `cxS`
(salted, single query), `colLeafR lrV2`, `MaskOkL lrV2`. No v1 object. No premise carries a conclusion.

### Gated sred-g63: `JRunSoundClosure/OpnAlS.lean`

Gate sred-g63 PASSED (NONVACUITY OK 998, AXIOMS OK 1731 modules / 57,622 declarations; output SHA-256
`a0df3628d244b1ecdfd6ad1c2b95814dfa81156d799057d6e54824ea1e470df7`; it also built root import `221ce7aad`), commit
`336aeab7f` (`git diff` against it empty), root import `1765dea99` (built by the next gate).

- `OpnAlS` (item 1, piece 2a): **`uxS`** (`SWExt.uxG` at `cxS` on the cut the header shows at the opening's position:
  `stgCsvG`'s matrix through the stage view), **`uxS_cut`**, **`rkOpenS`** (`rkOpen` with `Ux := uxS`),
  `rkOpenS_cut`; **`rh_opB_aliveS`** (`RunHalOpB.rh_opB_alive` at `PcsOkL lrV2` given `OpnXS.RhXOkS`, the proof of
  `AliveSJ.eb_opB_aliveS` with the matrix step reading `cxS`), **`RhOpWSc`**, `rh_opB_ofSc`; `M`: **`colsMS`**
  (`colsG cxS`, `stgMsvG`'s table), **`rkMaskS`**, `rkMaskS_cut`, **`rh_M_aliveS`** (`RunHalM.rh_M_alive` at
  `MaskOkL lrV2` through `SBMk.maskL_subSt_of_ok'`, given `OpnXS.RhXMOkS`). NV: `fx_uxS_nil` (zero matrix on the
  empty log), `fx_rhXOkS_nil`.

### Item 1 inventory for the next pieces (OpnAlS, OpnClS)

The v1 cover consumes `RhOpW` (RunHalOpB: `PcsOk` at the v1 leaf, `hcolX` at `colX`) through `rh_opB_alive` /
`rh_KB_al` on the kinds data `jsoDI = ebData … abRdIn …` whose `A`/`H` openings are `rkOpen` (matrix `UxW`, v1's
`colX`) and whose `M` kind reads `colsC`. At S:
1. DONE (g63): `rkOpenS`, `uxS_cut`, `RhOpWSc`, `rh_opB_aliveS`;
2. DONE (g63): `rkMaskS`, `rkMaskS_cut`, `rh_M_aliveS` (a `RhMW` twin structure `RhMWS` is still to add with the
   `hal_M` twin);
3. `ebDataS` (twin of `RunEpBOpen.ebData` with `rkOpenS`, the `cxS` `M` table, `AliveSJ.ebOpenS` for the endpoint) and
   `ebDataS_valid` (twin of `ebData_valid`; the cut readers), then `jsoDIS` and `jso_DIS_valid`;
4. `AliveI` twins at `RtIncL lrV2` (`jIncVerify_ok`, `rt_mask_trR`, `RtPcsL`), `AlvI` twins and `jso_coverIS`;
5. `OpnClS` (`ClmI` twin at `cxS`), `OpnIS` (A)-(C) with `BndTwS.bndInS` and four `xOpS_u126` terms.
The kinds' probability layer (`bndInS`) is stated at `jsoRdI`/`jsoPfI` for any `KindRun`, so the S kinds data plugs
into it unchanged.

### Status of the brief's items

1. OpnIS event inclusion: piece 1 (`OpnXS`) DONE (gated g62); piece 2a (`OpnAlS`: the `A`/`H`/`M` alive twins) DONE
   (gated g63); `ebDataS` and validity, the `AliveI`/`AlvI` twins, `OpnClS`, `OpnIS`, the OUT-C twins NOT started
   (inventory above; about 1,000-1,700 lines left).
2. XwLS charge: DONE (`FixNXS3.fixNX3_le`, with the extraction terms).
3. Final theorem at SUV: NOT started (needs 1).

## Plan for the next session (replaces the session-37 plan)

0. Root import of `OpnAlS` (committed after sred-g63) is built by the next gate (sred-g64).
1. Item 1 in the order of the inventory: `ebDataS` (`RunEpBOpen.ebData` twin with `rkOpenS`, `rkMaskS`,
   `AliveSJ.ebOpenS`) and `ebDataS_valid`, `jsoDIS`/`jso_DIS_valid`, the `AliveI` twins at `RtIncL lrV2`, the `AlvI`
   twins and `jso_coverIS`, `OpnClS`, `OpnIS` (A)-(C) (four `xOpS_u126` terms at `P.bind (atStmt (sInRepXS Lq cfg))`,
   facts transferred by `bindX_log`), then OUT-C's.
2. The final theorem at SUV with `FixNXS3.fixNX3_le`, `DeployedV2V` (ii), `bndInS`, `bndOutS`.

## Session 39 (the coordinator's order: item 1's rest (ebDataS, AliveI/AlvI twins, OpnClS, OpnIS (A)-(C), OUT-C twins), then the final theorem at SUV)

Merged `claude/seal-j7` @ `0398f9b4a` (contains `claude/seal-j7c` @ `a8b9eff7f` sj7c-g10, `claude/seal-j8` @ `711e9a6ce`
sj8-g81..g84, `claude/seal-j7b` @ `59a96e865` sj7b-g11/g12) and `claude/seal-j7b` @ `29fae98d4` (sj7b-g13). No
root-import conflict, no duplicate import line. Gate sred-g64 PASSED on the merged tree (1840 source modules,
NONVACUITY OK 1023; it built root import `1765dea99`).

### Gated sred-g65: `JRunSoundClosure/OpnDS.lean`, `OpnIcS.lean`, `OpnCvS.lean`

Gate sred-g65 PASSED (NONVACUITY OK 1026, AXIOMS OK 1759 modules / 57,962 declarations; output SHA-256 prefix
`31d53da2fa2b8a86`), commit `2b25477c6` (`git diff` of the three files against it empty), root import `a60bd9c9b`.

- `OpnDS` (item 1 piece 2b): **`ebOpXS`**, **`ebDataS`** (the kinds data at S: `M` := `OpnAlS.rkMaskS`, `A`/`H` :=
  `OpnAlS.rkOpenS`, part 0's closing opening := `AliveSJ.ebOpenS rdx g hr`, later closing openings `rkOpenS`),
  `ebDataS_opX_zero/_succ`, `rkOpenS_valid`, `ebOpenS_valid`, **`ebDataS_valid`**; **`RhMWS`** / `rh_M_ofS`; `EsXW`,
  **`es_hal_opB`**, **`es_hal_M`**; **`jsoDIS`** (IN-C's kinds data at S, extra parameter `hr : 32 + 8·rX ≤ Lq`),
  **`jso_DIS_valid`** (at `I : RtIncL lrV2`, `RkPcsAtL lrV2` geometry). NV: endpoint/stage openings valid, depth 17 not.
- `OpnIcS` (piece 2c): **`jso_inc_opAS`**, **`jso_inc_opHS`**, **`jso_inc_MS`** (AliveI twins at `RtIncL lrV2`,
  `rt_mask_trR lrV2`, `MaskOkL lrV2` via `w16r2MCheckR_ok_iff`; conclusions `RhOpWSc` / `RhMWS` given `RhXOkS` /
  `RhXMOkS`). The endpoint twin is the gated `OpXCSJ.jfx_inc_opXCS`.
- `OpnCvS` (piece 2d): **`jso_alI_BS`**, **`jso_alI_MS`**, **`jso_alI_AS`**, **`jso_coverIS`** (IN-C's cover at
  `jsoDIS`; extraction facts in the form `OpnXS.xokS_AH` / `xokS_M` / `xokS_X` deliver them).

### Gated sred-g66: `JRunSoundClosure/OpnClS.lean`, `OpnIS.lean` (parts (A), (B))

Gate sred-g66 PASSED (NONVACUITY OK 1028, AXIOMS OK 1761 modules / 57,989 declarations; output SHA-256 prefix
`6f84de5fe767c75d`), commit `ef42a5faa` (`git diff` of both files empty), root import `c65e594d2`. `OpnISp`
(`cbInG_mem`, `cbInG_open_boundP`: (B) pointwise, for oracle-indexed objects): gate sred-g67 PASSED (NONVACUITY OK
1029, AXIOMS OK 1762 modules / 57,993 declarations; it built root import `c65e594d2`), commit `adb1130df`; its root
import is built by the next gate.

- `OpnClS` (piece 3): generic in the extractor **`ssh_AHAtG`**, **`ssh_MAtG`**; at S `wr_rkOpenS_sem`,
  `wr_rkMaskS_sem`, `ssh_ebOpenS_sem`, `wrOSem_ebEpS`, `exUxS_hdr`, `exUxS_cut_self`, `epUxVS_view`; **`jso_clmI_AHS`**,
  **`jso_clmI_MS`**, `jsoCsvES`, **`jso_clmI_EpS`**, **`jso_clmIS`**: `SWOpen.JcsOpenInOkG U (cxS tag Lq h64)
  (SWEp.endpointClaimS tag Lq h64 key domain hs hL hrS U) key domain hs hL Vi (hl + 2) ogStage.lc ogStage.h ogStage.Q
  ogStage.e I.pA.rows I.pH.rows p.S G lg (opTrace … (ops o))` in the good case (no doomed `M`/`opA` at `jsoDIS`).
- `OpnIS` (A): **`jcsOpenEvInG`**, **`JcsOpenBndInG`** (as posted in session 33); (B): `InTrueStepG` (the
  census-to-`StgTrueAtC` step at the window prover, an implication proved at v1 by `CBOpen.cbIn_trueAtC`),
  **`cbInG_open_bound`** (`Pr[SWStg.CbInXG …] ≤ ε` from `JcsOpenBndInG … ε` and `InTrueStepG`).

Audit ("at S"): every S object is S's (`cxS`, `colLeafR lrV2` via `RhXOkS`, `MaskOkL lrV2`, `RtIncL lrV2`,
`endpointClaimS`, the checked salted `ebOpenS`); no v1 leaf object in an "at S" statement. No premise carries a
conclusion. Constant unchanged (`FixNXS3.fixNX3_le`, 7,481,173,630 ≤ 2^33).

### Type change for (C), posted on the log

`SWInCS.XinSdS` (J7c, gated) is `SWStg.CbInXG` at the WINDOW prover `(ApSS …).bind (ret ∘ f)` with run objects read
at `sOfA … G` (they vary with the oracle). So (C) is restated: the bound on `fun G => jcsOpenEvInG (S objects at
sOfA … G) … (ApSS …).bind (ret ∘ f) ops G` (header 12, rA 41), not at `jcProver Adv (sInRepS …)`. `OpnISp.cbInG_mem`
(drafted, checked) gives the pointwise inclusion for oracle-indexed objects. (C)'s proof is the BndI twin at the
window prover: cover (`OpnCvS.jso_coverIS`) and good case (`OpnClS.jso_clmIS`) on accepted runs, kinds by
`BndTwS.bndInS` at the replay `P.bind (atStmt (sInRepS …))` (route (3): cuts at the window prover's absorbed roots are
unchanged by the appended replay), four `OpnXS.xOpS_u126` terms. Not started.

### Status of the brief's items

1. Item 1: ebDataS and validity DONE (g65); AliveI/AlvI twins DONE (g65); OpnClS DONE (g66); OpnIS (A), (B) DONE
   (g66; pointwise (B) in g67); (C) NOT started (type change posted: window prover); OUT-C twins (ClmO/BndO at S) NOT
   started.
2. Item 3 (final theorem at SUV): NOT started; premise list with owners posted on the log (09:09Z). `co` is NOT the
   only missing input: `vd` (J7b, VD not ready), (C) and OUT-C (this lane), `InTrueStepG` at S (owner question).

## Plan for the next session (replaces the session-38 plan)

0. Root import of `OpnISp` (committed after sred-g67) is built by the next gate (sred-g68).
1. FIRST `KcS.lean`: `kcS Lq cfg sJ0 decOut d0 o0` (instance choices posted 09:11Z: vOCS's continuation after IN-C,
   then a query-free projection to `(T.tr2, T.wc, fr)`); check `hPreW` / `hPre_no_trace` at it (a replay query that
   can trace into `forestJ1` would be a FINDING); post the gated name for J7b's `co`.
2. (C) `jcsOpenBndInS` at the window prover `(ApSS ..).bind (ret ∘ f)` (BndI twin): on accepted runs, the stage's
   operations prefix (`hopsA` form, J7c's `SWTr.pre0T`), cover `OpnCvS.jso_coverIS`, good case `OpnClS.jso_clmIS`,
   extraction facts `OpnXS.xokS_*` outside `XOpS` at the window prover, kinds by `BndTwS.bndInS` (route (3)).
3. `InTrueStepG` at S if the coordinator assigns it here (twin of `CBOpen.cbIn_trueAtC` at `sIS` / `RtSS`).
4. OUT-C: `ClmO` / `BndO` twins at S with `BndOutS.bndOutS`.
5. Final theorem at SUV with `FixNXS3.fixNX3_le`, `DeployedV2V` (ii), `PreOC := SBX.PreOCS kc`, `vOC := SBHBr.vOCS`.

## Session 40 (the coordinator's order: kcS first (J7b's co waits on it), then OpnIS (C) at the window prover, the OUT-C twins, the final theorem at SUV)

### FINDING (design correction, no constant change): the posted kcS cannot be a query-free projection of vOCS

The session-39 post (09:11Z) defined `kc` as `vOCS`'s continuation followed by a query-free projection to
`(T.tr2, T.wc, fr)`. That cannot meet `J7CenOpS.hPreM`:
- `T.wc` is `projectWide` of the finished census, whose records carry challenge-derived points
  (`JGeom.TermClaim.point`, values); `vOCS`'s value (`SBHBr.OutS`: per-block operation lists, roots, cores) does not
  hold them, so no query-free function of it yields `T.wc`;
- `T.tr2` is the transcript after OUT-C's stage verify (`T.houtC`); `vOCS` stops at the OUT-C decode (`outOCF`) and
  drops the loop's final transcript.
So `kc` re-runs, BY QUERIES, the run verifier's tail after the decoded IN-C segment (the privacy lane's
`QLVAcc.StepsOC` components): root bind, IN-C, the 26 block steps (`QLVAcc.blockStepOC`), the OUT-C decode, OUT-C,
then the census push/finish/evaluation and `decodeJoint` (pure). Its queries are the verifier's own queries (re-asked),
not new kinds; the joint tower is NOT run.

### Gated sred-g68: `JRunSoundClosure/KcS.lean`

Gate sred-g68 PASSED (NONVACUITY OK 1030, AXIOMS OK 1763 modules / 58,019 declarations; output SHA-256 prefix
`352a7c3eae52c374`; it built root import `ed29a43b7`), commit `0d397906b` (`git diff` of the file empty), root import
`1f35dca7e`. Posted for J7b on the log (09:27Z).

- generic: **`kcTailOC R B X segs tr0 d`**, **`kcTailOC_run`** (`RunsAt G Rr Bb St BT JT X` and any `RunTrace T`:
  run = `some (T.tr2, T.wc, T.proof)`), `foldRange_chain`, `pureR_state`, `pureR_evalClaims`;
  `pureR_iRL_const`, `pureB_iB_const` (the oracle-free parts of S's records are oracle-independent, generic `V`);
- at S: `frZ`, **`kcProj`**, `kcProj_some`, **`kcS Lq cfg Xs Rp Bp`** (type `ClsStmt Hdr × JFrames → Tr →
  JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op → OC (QB Lq) Dig (Tr × List SiteJ × LaterP)`, SBX.PreOCS's kc
  type), **`RpS Lq hL20 cfg`**, **`BpS Lq cfg`**, `hR_S`, `hB_S`, **`kcS_hPreM`**, **`kcS_hPreMS`**:
  `(SBX.PreOCS Lq cfg (kcS Lq cfg Xs (RpS ..) (BpS ..)) (s, frames)).run G = some (T.tr2, T.root, T.wc, fr)` on every
  trace of S's families (`cfg.pubAt s`, `icsDS hL20 cfg s`) with `decodeJoint .. T.proof = some (fr, tail)`, from
  `hX : RunsAt G (iRL ..) (iB ..) (iI ..) (iBTL ..) (iJTL ..) (Xs s)` and public `hs`, `hL`.

Audit: S's actual objects (`iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s)`, `iB/iI/iBTL lrV2/iJTL lrV2 (cfg.pubAt s)`,
`entryAt cfg.baseEntry ..`, `decOS`, `OutWire.shield3bOutJointGeo`); no v1 object. `hX` is a component fact (each
query computation computes its step), not a conclusion; `hR`/`hB` are discharged (`hR_S`, `hB_S`).

### Open on kcS (for co)
- `Xs` (S's hashing steps by queries) with `hX` at every `s`, `G`: twin of the privacy lane's `QLVerify.vStepsOC` /
  `vStepsOC_runs` at S's records (adapted signature: `decodeIn` = `FarDepSJ.iRL_decodeIn`'s `decInJS lrV2OC`,
  `decodeOut` mapped to bytes, `inC` on `s.1`; blocks at `(cfg.pubAt s).blocksAt`, whose verifiers take the oracle as
  an argument (`jBlockSteps`), so the block components are `vStepsOC`'s at `Pb k := ((cfg.pubAt s).blocksAt k)`'s
  parameters). NOT started. Owner: this lane unless reassigned.
- `qPre` / `hPre`: `KcSB.kcS_bounded` (gated sred-g69) gives the continuation's budget from a
  `QLVAcc.BoundedBy` of `Xs`; the prefix's budget and the numeric `≤ 2^25` follow once `Xs`'s costs are fixed (the
  privacy lane's `QLVerifyC.vCosts` / `QLTopB` numbers are the twin).
- `hPreW` / `hPre_no_trace` are about the replay's queries, now the verifier's own: the block towers' and stages'
  Merkle/transcript queries under the pinned v2 keys. To check: no replay query absorbs `fr.nextRoot` (the joint tower
  is not run; the OUT-C decode's hashing must be checked) and none traces into `forestJ1` (key separation `kJ`).
  If either fails it is a FINDING.

### Status of the brief's items
1. kcS: DONE (g68: definition, `kcS_hPreM`/`kcS_hPreMS`; g69: budget). Remaining input `hX` (concrete `XsS`): NOT
   started (this lane, per ruling 2).
2. OpnIS (C) at the window prover: NOT started.
3. OUT-C twins: NOT started.
4. Final theorem at SUV: NOT started.

### Coordinator rulings (about 09:29Z), recorded
1. FINDING J7c-5 option (b): J7c states `hcOutSd` at `OutSat' := verdict ≤ 1 → OutSatA`. The final theorem at SUV
   states the UNWEAKENED relation; inside it, prove "SUV accepts → verdict ≤ 1 (DeployedV2V (ii)) → OutSat' gives
   OutSatA", with no new premise.
2. kc design correction accepted. This lane owns the concrete `Xs` (twin of `QLVerify.vStepsOC` / `vStepsOC_runs` at
   S's adapted records). J7b writes `co` against `kcS_hPreMS` with `hX` named.

### Gated sred-g69: `JRunSoundClosure/KcSB.lean`

Gate sred-g69 PASSED (NONVACUITY OK 1031, AXIOMS OK 1764 modules / 58,027 declarations; output SHA-256 prefix
`9b299dd523e8fa88`; it built root import `1f35dca7e`), commit `7e3b14c0c` (`git diff` empty), root import `58ce8c6fa`
(built by the next gate). Budget answer posted (09:30Z).

- **`kcTailB cs`**, **`kcTailOC_bounded`** (under `QLVAcc.BoundedBy R B X cs`, from a decoded segment with
  `cs.PIn d.1`), **`kcS_bounded`** (`(kcS ..).Bounded (kcTailB cs + 0)` given `hb : ∀ s, BoundedBy (Rp s) (Bp s)
  (Xs s) cs`, `hIn : ∀ d, cs.PIn d`); NV `fxCs`, `fxB_two` (317), `fxB_three` (343).
- Constant: kc's budget enters NO term of `fixNX3_le`. `J7CenOpS.bound` is `qa·fjQ·uJ + fjC·uJ` with `qPre` only
  through `hqPre : qPre ≤ 2^25`; the `(32 + 16)·1,353,578` term of `fixNX3_eq` is OUT-C's stage prover count, not kc.
  At the privacy lane's verifier costs (`QLTopB.acceptB_const_eq`: 1,217,439; `blockB` 44,102 per block) `kcTailB ≤
  1,217,439`, so `qPre ≤ 14,695 + 1,217,439 = 1,232,134 ≤ 2^25` once `Xs := ` the `vStepsOC` twin (costs `vCosts`).
  Total unchanged: 7,481,173,630 ≤ 2^33.
- hPreW (`Vw2AS` = `xLatS` at `cutAt absAny fr.nextRoot`): the replay does not run the joint tower; it reads only
  W2-role (s2J) tree queries, and the replay's Merkle queries are stage/block roles. Expected to hold by tag
  separation; NOT proved. hPre_no_trace (`forestJ1`, key `kJ`): expected by key separation; NOT proved.

## Plan for the next session (replaces the session-39 plan)
0. Root import of `KcSB` (committed after sred-g69) is built by the next gate (sred-g70).
1. `Xs` at S (`XsS`): twin of `QLVerify.vStepsOC` at the adapted signature (`decodeIn := decInJS lrV2OC`, `decodeOut`
   mapped to bytes, `inC` on `s.1`), block parameters `(cfg.pubAt s).blocksAt k`; `hX` by `vStepsOC_runs`' pattern
   plus `adaptR`/`adaptI`/`iRL_decodeIn`. Then `BoundedBy` at `vCosts` and `qPre ≤ 2^25` numerically.
2. hPreW / hPre_no_trace for the replay (tag / key separation); a failure is a FINDING.
3. (C) `jcsOpenBndInS` at the window prover `(ApSS ..).bind (ret ∘ f)` (BndI twin; cover `OpnCvS.jso_coverIS`, good
   case `OpnClS.jso_clmIS`, extraction `OpnXS.xokS_*`, kinds by `BndTwS.bndInS`, four `xOpS_u126` terms). J7c's (f)
   waits on it.
4. OUT-C twins (ClmO/BndO at S with `BndOutS.bndOutS`).
5. Final theorem at SUV with `fixNX3_le`, ruling 1 above (unweakened OutSatA, verdict ≤ 1 from DeployedV2V (ii)
   inside), `PreOC := SBX.PreOCS (kcS .. XsS RpS BpS)`; premise list with owners; every premise satisfiable.

## Session 41 (the coordinator's order: OpnIS (C) at the window prover first, then XsS with hX, hPreW / hPre_no_trace, the OUT-C twins, the final theorem at SUV)

Merged `claude/seal-j7` @ `17609b8e7`, `claude/seal-j7c` @ `347f7a0ff`, `claude/seal-j7b` @ `5bd60d938`, `claude/seal-j8`
@ `1e2910834`; the main line was contained. No root-import conflict, no duplicate import line. Gate sred-g70 PASSED on
the merged tree (NONVACUITY OK 1067, AXIOMS OK 1800 modules / 58,487 declarations; it built root import `58ce8c6fa`).

### Gated sred-g71: `JRunSoundClosure/OpnICg.lean`, `JRunSoundClosure/OpnInBS.lean` (OpnIS part (C))

Gate sred-g71 PASSED (NONVACUITY OK 1069, AXIOMS OK 1802 modules / 58,567 declarations; output SHA-256 prefix
`498a5ad0ba660eda`), commit `27258bf10` (`git diff` of both files empty), root import `f184f58db` (built by the next
gate). Posted for J7c's (f) on the log (10:07Z).

- `OpnICg` (generic): **`AbsIn`** (every absorb of a trace is absorbed by a query of a log), `absIn_mono`,
  `absIn_append`, **`cutEq_of_absIn`** (`CutEq absOf τ (P ++ X) P`), **`jOpsOC_absIn`** (replaying operations by queries
  absorbs every absorb of their trace), `absOfC_absorb`; **`kr_dm_cutEq`**, **`kr_al_cutEq`** (a kind's doomed /
  alive facts move between logs cut alike, by the kind's `hcut`); `cutO_app`, **`rhXOkS_app`**, **`rhXMOkS_app`**,
  **`rhXOkCS_app`** (the extraction facts move to `P ++ X` once their root is absorbed in `P`); **`inPreD_runE`**,
  **`inPreD_logE`** (explicit run and log on a decoded segment 0), **`inPreD_absIn`**.
- `OpnInBS` (at S): `rcPcsAtR_stage` (ONE-SIDED, on the rule-`lr` record's fields; the 2026-12-08 hazard forbids a
  v1/rule-`lr` field defeq), **`shdP_IinR_pA`**, **`shdP_IinR_pH`**; `decS_trace`, `pre0T_S`, `RPS` / `RXS` (the
  IN-C replay at the prover's statement, without / with its segment), **`logS_ext`** (accepted run: the window
  prover's log is the replay's log followed by more queries; the replay's log absorbs IN-C's transcript; the replay
  outputs the run's prefix then block `0`'s stage absorbs); `rowsA_S` (41), `rowsH_S` (76), `nF_S` (8), `pS_S` (4),
  `hrA_S`, `hrH_S`, `hrX_S`, `hrM_S`, `runAcc_aF_of` (generic, the converse of `SWInCS.runAcc_aF`: an `exact` across
  aF and fixed-statement families timed out at whnf, as the hazard line says); `DIS`, **`DIS_valid`**, `KBS`, `KMS`,
  `KAS`, `KEvS`, `XAS`, `XHS`, `XMS`, `XXS`; **`opnIC_mem`** (the opening event lies in the four salted extraction
  events at the replay with its segment and the three kinds' events at the replay on accepted runs); **`epsInS`**,
  **`jcsOpenBndInS`** (`Pr ≤ 4·u126 (qa + qRIS) 2 + bndB KB + bndB KM + bndB KA`, each `bndB K qa qRIS 2`):
  `SWTruS.xinSdS_bound`'s `hopen` at `rH := (icsDS hL20 cfg sJ0).pH.rows`, `S := (pDS cfg).S`.
- Inputs, none a conclusion: public `hhf`, `hs`, `hL`, `hL64`, `hK`, `hv`, `hp`; `hcan` (FinalCSJ3's); `hopsA`
  (window system's, J7c); `hA`, `hq`. Constant unchanged (FixNXS3's IN-C terms).
- Audit ("at S"): `cxS`, `epSS`, `icsDS`, `viDS`, `pDS`, `decOS`, `sInRepS`, `vOCS`; no v1 object; no v1/rule-`lr`
  defeq.
- HAZARD found (macOS, case-insensitive disk): a new file `OpnICS.lean` overwrote the gated `OpnIcS.lean` on copy;
  restored at once from `HEAD` (`git show`), before any build or commit; the S file is named `OpnInBS.lean`. Check
  `ls | grep -i <name>` before copying any new file.

### Status of the brief's items
1. OpnIS (C) at the window prover: DONE (g71).
2. XsS with hX: NOT started (scope below).
3. hPreW / hPre_no_trace: NOT started.
4. OUT-C twins: NOT started.
5. Final theorem at SUV: NOT started.

### Item 2 scope (read this session)
`hX : RunsAt G (iRL lrV2 V Ic G) (iB V G) (iI V G) (iBTL lrV2 V G) (iJTL lrV2 V G) (Xs s)` at `V := cfg.pubAt s`. The
privacy lane's `QLVerify.vStepsOC` / `vStepsOC_runs` is at `Layout PublicBlock` and at `vInst lr G V Pb` (block
verifiers rebuilt at `liftH G`). At S: `iRL = adaptR (runStepsR lrV2 (liftH G) V) (jDecInIL ..)` (decodeIn: use
`FarDepSJ.iRL_decodeIn`; decodeOut: mapped to bytes), `iI = adaptI` (inC on `s.1`), `iB = jBlockSteps (liftH G)
V.blocksAt` with `V.blocksAt k = blockVerifierR lrV2 cfg.P₀.H ..` (the stored oracle sits only in the first-rung
verifier; `jBlockSteps` reads `P`, `srcA`, `srcH`, `towerOk`, so `Pb k := (V.blocksAt k).P`), `iBTL = wireBlockTowerR
lrV2 (liftH G) V` (rebuilds `first` at `liftH G`), `iJTL = adaptJT .. (wireJointTowerR ..)`. Plan: an S file `XsS`
with the twin `vStepsOCS` (components from vOCS's existing OC pieces where they exist: `decOS`, `decFrameOCA lrV2OC`,
`posOC`, jOpsOC) and `vStepsOCS_runs` field by field, then `BoundedBy` at `QLVerifyC.vCosts` and the numeric
`qPre ≤ 14,695 + 1,217,439 ≤ 2^25`.

Item 2 probes (checked, not gated): at `V := cfg.pubAt s`, `V.input.maskVerify = maskFieldR lrV2 cfg.P₀.stageTag 4` and
`V.input.pcsVerify … = pcsAtR lrV2 cfg.P₀.stageTag V.input.lay.logN 2 256 …` hold by `rfl` (`QLVerify.vStepsOC_runs`'s
`hMi`, `hPi`); the block mask `(V.blocksAt k).P.maskVerify` is NOT `rfl`-equal to `maskFieldR lrV2 _ 23`
(`V.blocksAt k = blockVerifierR lrV2 C.H … (jPkR lrV2 C.stageTag …)`): use `SBPar.jPkR_hPm` (as `SBHs2.prS_hPm`).

## Plan for the next session (replaces the session-40 plan)
0. Root import `f184f58db` (OpnICg, OpnInBS) is built by the next gate (sred-g72).
1. Item 2, new file `XsS.lean` (check `ls | grep -i xss` first: case-insensitive disk): `vStepsOCS` over
   `SigJ PB (viDS cfg) (pDS cfg)`: `pos := posOC`, `decodeIn := decOS Lq cfg s`, `bindRoot`/`absorbStage` by
   `jOpsOC`, `decodeFrame := decFrameOCA lrV2OC V` (`SBAuS.decFrameOCA_run`), `decodeOut := decodeOutOC … mapped to
   bytes`, block fields as `QLVerify.vStepsOC`'s at `Pb k := (V.blocksAt k).P`, `inC` on `s.1`, `joint` decoding the
   bytes then `jointAttOC` (as `SigAd.adaptJT`); `vStepsOCS_runs` field by field (the block fields from
   `vStepsOC_runs`' generic lemmas: `absSrcOC_run`, `absMOC_run`, `chalOC_run`, `jcSlotsLoopOC_run`,
   `maskFieldOC_run` with `SBPar.jPkR_hPm`; `towerVerifyOC_run` (wireBlockTowerR rebuilds `first` at `liftH G`)).
   Then `BoundedBy` at `QLVerifyC.vCosts` and `qPre ≤ 14,695 + 1,217,439 ≤ 2^25`.
2. hPreW / hPre_no_trace (tag / key separation); a failure is a FINDING.
3. OUT-C twins (ClmO/BndO at S with `BndOutS.bndOutS`; J7c's `SWOutLS.XoutSdS` is the OUT-C side event, rA 76).
4. Final theorem at SUV with `fixNX3_le`, ruling J7c-5 (b), `PreOC := SBX.PreOCS (kcS .. XsS RpS BpS)`; premise list
   with owners; every premise satisfiable.

## Session 42 (the coordinator's order: OUT-C's opening bound (C) at the window prover, then XsS with hX, hPreW / hPre_no_trace, the hSide check against fixNX3_le, the final theorem at SUV)

Merged `claude/seal-j7c` @ `1dc6fa5af` (it contains `claude/seal-j7` @ `8b5f6a2fb`, `claude/seal-j7b` @ `b9ad1818b`,
`claude/seal-j8` @ `7f43bddd7`); the main line was contained. Root-import conflict only; both sides kept, no duplicate
line. Gate sred-g72 PASSED on the merged tree (NONVACUITY OK 1100, AXIOMS OK 1833 modules / 59,013 declarations; output
SHA-256 prefix `a11562e6be3c89be`; it built root import `f184f58db`).

### Gated sred-g73: `JRunSoundClosure/OpnOS.lean`, `JRunSoundClosure/SideFitS3.lean`

Gate sred-g73 PASSED (NONVACUITY OK 1102, AXIOMS OK 1835 modules / 59,033 declarations; SHA-256 prefix
`af8e0954cdee6c75`), commit `ab7ff0ea4` (`git diff` of both files empty), root import `a5714c014`.

- `OpnOS` (item 1, OUT-C parts (A), (B)): **`jcsOpenEvOutG`** (RunAcc and not `SWOutF.JcsOpenOutOkG` at `Vo`, at the
  prover's log and transcript), **`JcsOpenBndOutG`**, `jcsOpenOutOkG_nil`, `jcsOpenEvOutG_nil`; **`OutTrueStepF`**
  (census-to-`StgTrueAt` at one oracle, at the family `F`), **`cbOutF_mem`** (`SWOutXSF.CbOutXF` member and the step
  give a `jcsOpenEvOutG` member at header `hdrO`, the stage code geometry), **`cbOutF_open_boundP`**.
- `SideFitS3` (item 4): **`evF_units`** (J7's first-rung side event `EvFirstAHS`: `≤ (8·qa + 8)·uJ`, half of
  `FixNXS3.xw_units`), `sQ3 = 8,913,632`, `sF3 = 297,543,202`, **`sideS3_fixed`**, **`sideS3_fixNX3`**,
  **`sideS3_perQ`**, **`fixS3_final`** (per query `52,347,024 ≤ 2^28`, fixed `7,461,525,368 ≤ 2^33`),
  `fixS3_vs_fixNX3`, `fixS3_fail`.

### Item 4 result (posted 10:21Z)

In units of `2^-128`: `εI = epsInS` = `qa·(4,456,492 + 16) + (12,845,060 + 2·4,456,452 + 14,696·56)`; `εO` (OUT-C (C):
three `u126 (qa + qROS) 2`, three `bndB K qa qROS 56`) = `qa·(4,456,484 + 16) + (12,845,060 + 56·4,456,452 +
1,353,578·48)`; `εL = 16·qa + 16` per block; `εF = 8·qa + 8` per block (not listed in `fixNX3_eq`). Without `εF` the
fixed parts are exactly `fixNX3_eq`'s terms beyond `ocsBase` (`349,959,472`). `hSide_S_SG`'s `hc` holds at `εS :=
(sQ3·qa + sF3)·uJ`: `sideN` (`52,416,478`) absorbs the old opening charges and the joint tower's `19,648,470` (no side
event at S's `XwS`). `FinalCSJ3.badSU_leS` at that allowance: per query `52,347,024`, fixed `7,461,525,368` (=
`fixNX3`'s `7,481,173,630 − 19,648,470 + 208`, about `2^-95.20`). Not FOR VICTOR. Open: the ENNReal unit lemmas
`epsInS ≤ (…)·uJ`, `εO ≤ (…)·uJ` (this lane, for the final theorem; the kinds' units through `OpenCSJ.ocs_*_t`).

### Gated sred-g74: `JRunSoundClosure/OpnOLg.lean`

Gate sred-g74 PASSED (NONVACUITY OK 1103, AXIOMS OK 1836 modules / 59,039 declarations; SHA-256 prefix
`898ca850c087969b`; it built root import `a5714c014`), commit `c31228e71` (`git diff` empty), root import `dd0441b92`.

- **`vSingOCT_log_sOutRep`** (generic): once segment `0` decodes, the recording single pass `vSingOCT` and OUT-C's stage
  prover `OutTwS.sOutRep` at the same prefix, `prjB blkOCT` and the same OUT-C decoder have the same log.
- **`logO_eqS`** (at S): with `decOut := decOutS Lq cfg` (the final instance's), once segment `0` decodes at the
  prover's statement, `((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (ret ∘ f))`'s log EQUALS `(aProj s0
  A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 pO)`'s log (`bndOutS`'s replay). `blkS` is statement-free by `rfl`
  (checked: `(cfg.pubAt s).tags/blockKey/nttLog`, `blkS Lq cfg sJ s d0 = blkS Lq cfg sJ' s d0`). So OUT-C's kinds'
  facts at the replay's log ARE facts at the window prover's log: no cut argument (unlike IN-C's `OpnICg`).

### Status of the brief's items
1. OUT-C (C): (A), (B) DONE (g73); the log identity DONE (g74). NOT yet: the pieces below.
2. XsS with hX: NOT started.
3. hPreW / hPre_no_trace: NOT started (depends on XsS's queries).
4. hSide check against fixNX3_le: DONE (g73, posted).
5. Final theorem at SUV: NOT started.

## Plan for the next session (replaces the session-41 plan)
0. Root import of `OpnOLg` (committed after sred-g74) is built by the next gate (sred-g75).
1. OUT-C (C), remaining pieces, in order (each a new file; check `ls | grep -i <name>` first):
   a. `OpnOcS` (~450 lines): the AliveO twins at S (`StageOpen.AliveO.jso_outc_opA/opH/M` at `jsoPOR lrV2`,
      `OutShS.pAG/pHG` = `rcPcsAtR lrV2 … O.lt` so `OpnInBS.rcPcsAtR_stage … rfl` gives `RkPcsAtL ogStage`; mask
      `maskFieldR lrV2 tag S` via `RtIncLJ.rt_mask_trR`, `MaskOkL lrV2`); template `OpnIcS` (IN-C's).
   b. `OpnDOS` (~100): `jsoDOS := OpnDS.ebDataS … (jsoPfI hl hq (pOS cfg)) (fun _ => jsoPsO …) (jsoAccO Vo hl p)
      (fun _ => Vo.lay.logupSumClaim) 0 hr` and `jso_DOS_valid` (template `jso_DIS_valid` / `ProfO.jso_DO_valid`;
      OUT-C has no endpoint, `hr` at rows `0`).
   c. `OpnCvOS` (~150): the cover (`ClmO.jso_coverO` twin, as `OpnCvS.jso_coverIS`).
   d. `OpnClOS` (~200): the good case (`ClmO.jso_clmO` twin at `cxS`, `OpnClS.ssh_AHAtG` / `ssh_MAtG`; conclusion
      `SWOutF.JcsOpenOutOkG` at the stage prover's transcript, then at the window prover's via `TrO.jso_outOk_ext`'s
      twin: the window prover's ops are the replay's prefix then more, J7c's `hopsO` form).
   e. `OpnOXS` (~150): the OUT-C replay with its segment (`sOutRepXS`, twin of `OpnXS.sInRepXS`: output the decoded
      OUT-C segment), its log = `sOutRepS`'s, bounded by `qROS`; the three `OpnXS.XOpS` events (`A`, `H`, `M` at rows
      `pAG.rows`, `pHG.rows`, `2·S + 4`).
   f. `OpnOutBS` (~400): `opnOC_mem` (on accepted runs: `logO_eqS`, the replay's run/ops on the trace via
      `OutAgTS.sOutRepTS_agree_traceS` and `OutTwS`, cover, good case, extraction facts by `OpnXS.xokS_AH` / `xokS_M`),
      `epsOutS := 3·u126 (qa + qROS) 2 + Σ bndB K qa qROS 56` (kinds by `BndOutS.bndOutS`), **`jcsOpenBndOutS`** at
      the window prover, `Vo := voS cfg (sOfA … G).verdict`, `rA = 76`, `hdrO` J7c's; post for J7c's `XoutSdF`.
2. Item 2 (XsS with hX), then item 3, as in the session-41 plan (unchanged).
3. The unit lemmas for `epsInS` / `εO`, then the final theorem at SUV with `fixS3_final` (allowance `sQ3`, `sF3`).

## Session 43 (the coordinator's order: OUT-C (C) to the end, then XsS with hX, hPreW / hPre_no_trace, hcan, the final theorem at SUV)

Merged `claude/seal-j7c` @ `825a72890` (contains `claude/seal-j7b` @ `3791367af`), `claude/seal-j7` @ `abb6888be`,
`claude/seal-j8` @ `7c7f32b2c`; the main line was contained. Root-import conflict only (both sides kept, no duplicate).
Gate sred-g75 PASSED on the merged tree (NONVACUITY OK 1119, AXIOMS OK 1852 modules / 59,281 declarations; output
SHA-256 `aa2d3c3c75ed94d5`; it built root import `dd0441b92`).

### OUT-C (C): design points found this session

- The kinds must be statement-free (`bndOutS` bounds one fixed kind), but OUT-C's slot reader `rsAccS Vo.bp` reads the
  verifier's `define`, which reads the verdict. So the kinds data `OpnClOS.jsoDOS` takes a header-read verifier
  reader `W` (at S: `vdWout (voS cfg)`, FINDING J7c-6's reader) and `lsc`; the cover / good case take `hW : W (τ.take
  (hl + pre)) = Vo` (from `SWOutSdS.vd_clsHdr` on the run's header) and `hlsc`, `hrA`, `hrH` (rows statement-free).
- `vd_clsHdr` needs the verdict below `256` (one header byte). The bounded event is therefore `OpnOutBS.JOvS` :=
  `verdict < 256 ∧ OpnOS.jcsOpenEvOutG …` at `voS cfg verdict`, header `hlS cfg sJ0 + 2`, `rA = 76`, `rH = 38`, `S = 8`.
  J7c's side event carries `v ≤ 1` (`not_outSatVS`), so `cbOutF_mem` composed with that gives membership. Not a
  finding: no constant moves, no premise carries a conclusion.
- The extraction events sit at the padded twin with its decoded segment (`OpnOXS.sOutRepTXS`, `qROS` queries): the
  unguarded stage prover's query count is not bounded. Its log is the twin's (`sOutRepTX_log`), the twin's is the
  stage prover's on traces (`OutShS.sOutRepTS_agree_traceS`), which is the window prover's (`OpnOLg.logO_eqS`).

### Gated sred-g76: `OpnAlOS`, `OpnClOS`, `OpnOXS`, `OpnOutBS` (OUT-C (C), item 1 DONE)

Gate sred-g76 PASSED (NONVACUITY OK 1123, AXIOMS OK 1856 modules / 59,359 declarations; SHA-256 prefix
`269a17a596ec25f6`), commit `cb442b99c` (`git diff` of the four files empty), root import `567c8df2a` (built by the
next gate). Checks were refused for about 40 minutes at the 40 GiB disk floor (39.9 free) before the disk cleared.

- `OpnAlOS` (piece a): **`jso_outc_opAS`**, **`jso_outc_opHS`**, **`jso_outc_MS`** (AliveO twins at `JsoPcsAR lrV2`,
  `RkPcsAtL lrV2`, `maskFieldR lrV2`, conclusions `RhOpWSc` / `RhMWS` given `RhXOkS` / `RhXMOkS`).
- `OpnClOS` (pieces b-d): **`jsoDOS W lsc …`** (ebDataS, header-read reader), **`jso_DOS_valid`**, **`es_hal_opB2`**,
  `rhOpWSc_congr`, `rhMWS_congr`, `rdW_eq`, **`jso_coverOS`**, **`jso_clmO_AHS`**, **`jso_clmO_MS`**, **`jso_clmOS`**
  (`SWOutF.JcsOpenOutOkG` at `cxS`).
- `OpnOXS` (piece e): generic **`sOutRepTX`**, `sOutRepTX_log`, `sOutRepTX_bounded`, `sOutRepTX_run`, `sOutRep_run`;
  at S **`sOutRepTXS`**, `sOutRepTXS_log`, **`sOutRepTXS_bounded`** (`qROS`), **`sOutRepTXS_trace`** (segment =
  `T.outSeg`; stage prover's run = `W0S T ++` OUT-C part steps; header prefix), **`bindXO_log`**.
- `OpnOutBS` (piece f): `pAO`, `pHO`, `rowsAO` (76), `rowsHO` (38), `kMO` (14), `DOS`, `DOS_valid`, `KBO`, `KMO`,
  `KAO`, `KEvO`, `RXO`, `XAO`/`XHO`/`XMO`, **`JOvS`**, **`opnOC_mem`**, **`epsOutS`**, **`jcsOpenBndOutS`**.
- Inputs, none a conclusion: public `hhf`, `hs`, `hL`, `hL64`, `hK`, `hv` (OUT-C profile valid: NOT yet discharged);
  `hdecO` (J7c's form); `hopsO` (window system's). Audit "at S": `voS`, `pAG`/`pHG` (`rcPcsAtR lrV2`), `cxS`,
  `maskFieldR lrV2`, `decOutS`, `sOutRepS`; no v1 object, no v1/rule-`lr` defeq.

### Status of the brief's items
1. OUT-C (C): DONE (g76), posted for J7c's εO.
2. XsS with hX: NOT started.
3. hPreW / hPre_no_trace: NOT started (the premises live in `CenCenTSJ` / `EvJointAS`).
4. hcan from decOS: NOT started.
5. Final theorem at SUV: NOT started. Ruling J7b-cen1 noted: switch `co` / `cenSU_le2` to J7b's `J7CenOpW` once it is
   announced gated.

## Plan for the next session (replaces the session-42 plan)
0. Root import `567c8df2a` is built by the next gate.
1. `hv` for OUT-C's profile: `(jsoPfI (hlS cfg s) (hqS cfg s) (pOS cfg)).Valid` (as IN-C's `jsoPfI 10 0 (pDS cfg)`),
   a public fact, needed by `jcsOpenBndOutS` and the final theorem.
2. Item 2 (XsS with hX), as in the session-41 plan.
3. hPreW / hPre_no_trace (a failure is a FINDING), hcan from `decOS`'s definition.
4. The ENNReal unit lemmas `epsInS ≤ …·uJ`, `epsOutS ≤ …·uJ`, then the final theorem at SUV with `fixS3_final`.

## Session 44 (the coordinator's order: hv for OUT-C, XsS with hX, hPreW / hPre_no_trace, hcan, the final theorem at SUV)

Merged `claude/seal-j7` @ `3a9fca97f` (contains `claude/seal-j7b` @ `108c8aee0`, `claude/seal-j7c` @ `30f46a030`) and
`claude/seal-j8` @ `cd463e4d0`; the main line was contained. Root-import conflict only (both sides kept, no duplicate).
Gate sred-g77 PASSED on the merged tree (NONVACUITY OK 1143, AXIOMS OK 1876 modules / 59,695 declarations; it built
root import `567c8df2a`).

Rulings received: J7b-cen2 (the final theorem's `co` switches to `J7CenOpP`, not `J7CenOpW`, once J7b announces it
gated); J7c-7 (the final instance's `vOC` becomes `vOCSE`). The vOCSE impact was posted on the log at 13:23Z:
- unchanged: `kcS` / `PreOCS`, the `sOutRepS` agreement, the hoff counts, FixNXS3 / SideFitS3;
- changes: `OpnOLg.logO_eqS` becomes a prefix identity, so `OpnOutBS.opnOC_mem` / `jcsOpenBndOutS` need a cut step;
- fallback: at most +41,376 units (fixed part at most 7,461,566,744 < 2^33); not FOR VICTOR.

### Gated sred-g78: `JRunSoundClosure/PfVS.lean` (item 1)
Gate PASSED (NONVACUITY OK 1144, AXIOMS OK 1877 / 59,709; SHA-256 prefix `d7a2e1c1df1c9324`), commit `fce9a2cdf`
(`git diff` empty), root import `8da30682a`.
- **`hvOS`**: OUT-C's `(jsoPfI (hlS cfg sJ) (hqS cfg sJ) (pOS cfg)).Valid`, no premise.
- **`hvIS`**: IN-C's `(jsoPfI 10 0 (pDS cfg)).Valid`, no premise.
- Closed counts at `voS cfg 0` through `SWNumO`'s single-sided lemmas:
  - `shapeLenO_S` 290, `shapeSqO_S` 173;
  - `pOS_len` 860, `pOS_sq` 708, `pOS_sqs`;
  - `hlS_eq` 40,990, `hqS_le`.

### Gated sred-g79: `JRunSoundClosure/XsG.lean`, `JRunSoundClosure/XsS.lean` (item 2)
Gate PASSED (NONVACUITY OK 1146, AXIOMS OK 1879 / 59,745; SHA-256 prefix `dd07fa14438c90a1`), commit `b5576802d`
(`git diff` empty), root import `5d74c529c` (built by the next gate).
- `XsG` (generic in the instance):
  - `jointJ`: decode the attachment's bytes, then `jointAttOC`;
  - **`XJ`**: `vStepsOC`'s components with `decInJS`, `vDecFrameOC`, OUT-C's decoder on bytes, IN-C on the shaped
    segment;
  - `vDecFrameOC_runV`, `jointJ_run`, **`XJ_runs`** (premises are field equations of the instance);
  - `jInSeg_slots`, **`cJ`** (`vCosts` retyped, `PIn := True`), **`XJ_bounded`**.
- `XsS` (at S):
  - `PbS`, **`XsS`**, **`hXS_runs`** (no premise; block mask via `SBPar.jPkR_hPm`, the rest `rfl`);
  - `gO_v`, `outcVB_v` (OUT-C costs are verdict-free), `cJ_voS`, **`csS`** (one statement-free cost record), `csS_eq`;
  - **`hbS`**, **`hInS`**;
  - **`kcTailS_le`** (`kcTailB ≤ 1,217,439` via `QLTopB.acceptB_shield` and `acceptB_const_eq`), **`fitS`**,
    `qPreCS_le` (1,232,134);
  - **`hPreS`**, **`hqPreS`**, **`hPreMS`** (J7CenOpS's `hPre` / `hqPre` / `hPreM` at the final replay; `hPreMS` needs
    only `hdom`).
- Hazards met:
  - an elaborator `rfl` on `(voS v).bp.draws` / `.geom` hit maximum recursion; go through `SWNumO` field lemmas;
  - a `rfl` between two `Costs` records with different `decIn` hit maximum recursion; use `simp only` unfolding per
    field.

### Item 3: FINDING red-W (posted 13:43Z)
`SBC0.PreWC` is not provable as typed; it is likely false for some `G`.
- The block W2 rung (`laterV2.w2`: `.w2`, rows 33, lanes 68, codeLog 18) has the joint W2's exact extraction shape
  (`s2J`), under the same `V.tags`.
- When `fr.nextRoot` is fresh, the label-free cut keeps the replay's block-tower queries.
- A prover-side node query linking `r` to a replay subtree changes the table.
- Options:
  - (a) restate on a prediction good event (recommended; constant unchanged);
  - (b) read the table on `advF`'s log only;
  - (c) give the joint W2 a distinct tag (protocol change).

`NoTraceC`: plausibly true under `noCollB` (only 47-byte squeeze-shaped queries matter: leaves are `32 + 8·rows`, nodes
64; the bind label is absorbed only by the joint; key pins exclude `kJ`). It needs a replay-wide query-shape invariant.
NOT started.

### Status of the brief's items
1. hv for OUT-C: DONE (g78; IN-C's too).
2. XsS with hX: DONE (g79; hb, hIn and the fit too; J7CenOpS's hPre, hqPre, hPreM at the final replay).
3. hPreW: FINDING red-W. hPre_no_trace: NOT started.
4. hcan from decOS: NOT started. It needs a canonicity lemma for `decodeInstalledJInR`'s cores and closes; none exists
   in the tree.
5. Final theorem at SUV: NOT started. It waits on J7b's `J7CenOpP` (ruling J7b-cen2), the red-W ruling, and J7c's
   `vOCSE` (ruling J7c-7).

## Plan for the next session (replaces the session-43 plan)
0. Root import `5d74c529c` (XsG, XsS) is built by the next gate.
1. Apply the coordinator's red-W ruling. Under (a): state the prediction event, bound it, and prove `PreWC` on the
   good event.
2. `NoTraceC`: a replay-wide query-shape invariant, in this order:
   - every 47-byte squeeze-shaped query is a replay transcript squeeze;
   - its trace-back stays on replay chains;
   - no bind label within 1,136 steps;
   - no `kJ` key;
   - the starts do not decode.
3. `hcan` from `decOS`: core and close canonicity of `decodeInstalledJInR`.
4. `vOCSE` (J7c-7): the cut step for `logO_eqS` / `opnOC_mem`.
5. Final theorem at SUV with `J7CenOpP`, `fixS3_final`, `PfVS.hvOS` / `hvIS`, `XsS`'s replay facts; post the premise
   list with owners; show every premise satisfiable.

### Session 44, continued: ruling red-W (a) (coordinator, about 13:46Z): the prediction event, gated sred-g80
- **`JRunSoundClosure/PredW.lean`** (GATED sred-g80):
  - `digs2` (offsets 0 and 32), `digsP qa P` (the first `qa` entries), `digsP_card` (at most `2·qa`);
  - **`PredW qa Lg := Sound.FreshHit (digsP qa) Lg`**;
  - **`predW_prob_le`**: `Pr ≤ (qa+qp)·(2·qa)/|Dig|`, from `Sound.freshHit_prob_le`;
  - **`predW_prob_le_256`**: `/2^256`;
  - non-vacuity: a two-entry member, the bound below 1 at `qa = qp = 1`; failure control: the empty log is not a member.
- Constant: at `qa + qp < 2^102` the term is at most `qa·2^-153`, so at most one unit of `2^-128` per query:
  - per query `52,347,024 → 52,347,025`;
  - fixed part `7,461,525,368`, unchanged (about `2^-95.20`); not FOR VICTOR.
  - The ENNReal units lemma is still to write (next session, with the final theorem).
- `PreWC` on the good event (plan, not proved). On `¬ PredW`, the W2 walk from `r` over `P ++ X` never uses an X
  entry:
  - the first X entry it could use answers a child digest of a P node query, which is excluded;
  - a non-fresh X entry repeats a P query, so P's first occurrence wins;
  - an X entry answering `r` itself comes after X's absorb of `r`, so the cut removes it. This needs the replay
    invariant "X answers a W2 root only after absorbing it" (shared with the `NoTraceC` query-shape invariant).

## Plan for the next session (replaces the plan above)
0. Root imports `5d74c529c` (XsG, XsS) and the PredW root import `14387aabd` are built by the next gate.
1. `PreWC` on `¬ PredW qa ((advF A).bind (PreOC ..))`, in J7b's guarded form once J7b posts it:
   - the walk lemma over `xLatS` / `colXS` at `cutAt absAny`;
   - the replay's root-after-absorb invariant.
2. `NoTraceC`: the replay-wide query-shape invariant (session-44 plan item 2).
3. The ENNReal units lemma for `predW_prob_le_256`, then `hcan` from `decOS`, the `vOCSE` cut step, and the final
   theorem at SUV with `J7CenOpP`.

## Session 45 (the coordinator's order: OUT-C's opening at vOCSE's log, the replay invariant / PreWC, NoTraceC, hcan, the final theorem at SUV)

Merged `claude/seal-j7b` @ `2cd73d314` (root-import conflict only; both sides kept, no duplicate), `claude/seal-j7c`
@ `83a0b72b2`, `claude/seal-j8` @ `0075d217a`; `claude/seal-j7` and the main line were contained. Gate sred-g81 PASSED on
the merged tree (it built root import `14387aabd`).

Coordinator message received mid-session: ruling on FINDING J7-rep1, the final instance's `vOC` becomes `vOCSE2` (J7's,
not yet posted). Answered on the log (14:03Z): my pieces do not change in substance (see item 1).

### Gated sred-g82: `JRunSoundClosure/OkOApp.lean`, `JRunSoundClosure/OpnOutW.lean` (item 1: the CUT STEP; no fallback)
Commit `517d75c47` (`git diff` empty), root import `26c2dc172` (built by sred-g83). Out SHA-256 prefix `e09a738c7afde7ef`.
- The argument: the cover is taken at `ApSS`'s log with the extended window's transcript; the kinds' and extraction
  cases are `OpnOutBS`'s events unchanged; only the good case (`JcsOpenOutOkG`) moves to the extended log. It reads the
  log only through `cxS` on root cuts; `sOpenX` accepts a found question only if it IS a node / leaf query (keys
  `tag.node` / `tag.leaf`); a root absorbed in the prefix is cut inside it, otherwise the cut is the whole prefix plus
  refused questions.
- `OkOApp`: `NoSQ`, `sNode_append`, `sDescP_append`, `sLeaf_append`, `sOpenX_append` (namespaced; `OwnLogSJ` has
  same-named lemmas in its own namespace), **`KeyOff`**, `keyOff_of_sep`, `keyOff_append`, `noSQ_of_off`,
  `cxS_append_key`, `cutAt_self_none`, `cxS_cutO_app`, `uxG_app`, `stgCsvG_app`, `stgMsvG_app`,
  **`jcsOpenOutOkG_app`** (iff).
- `OpnOutW`: **`JOvW`** (the event at a generic window `W`), **`opnOC_memW`**, **`jcsOpenBndOutW`** (inputs `hlogE`:
  `W`'s log is `ApSS`'s then a `KeyOff` part; `hopsO`), `repE_keys`, `hlogE_SE`, **`jcsOpenBndOutSE`** (at
  `(ApSE …).bind (ret ∘ id)`, `ropsS`; every window input discharged: `SWOpsO.hopsO_SE`, `PfVS.hvOS`,
  `SWDecO.hdecO_S`, `FarDepSJ.keySepS`). Bound `OpnOutBS.epsOutS`, unchanged.
- vOCSE2: only a new `hlogE` (its extra questions under the run key or `some kO`: needs `kO ≠ stageTag.leaf/node`, a
  pinned-key fact, and J7's prefix lemma).

### Gated sred-g83: `JRunSoundClosure/EpsUnS.lean` (item 5's unit lemmas)
Commit `efb0dd4e7` (`git diff` empty), root import `aa12058a7` (built by the next gate). Out SHA-256 prefix
`c5e45d9abbc4def1`.
- **`bndB_units`** (generic), **`epsOutS_units`** (`≤ (qa·4,456,500 + 327,378,116)·uJ`), **`epsInS_units`**
  (`≤ (qa·4,456,508 + 12,845,060 + 2·4,456,452 + (qRIS + 1)·56)·uJ`), **`predW_units`**
  (`(qa + qp)(2qa)/2^256 ≤ qa·uJ` for `qa + qp ≤ 2^127`). These are exactly `SideFitS3`'s `εO`, `εI` and the one unit
  per query of ruling red-W (a).

### Gated sred-g84: `JRunSoundClosure/HcanS.lean` (item 4)
Gate PASSED (1914 modules in the axioms scope; out SHA-256 prefix `337acf150208db43`; it built root import `aa12058a7`),
commit `960444d00` (`git diff` empty), root import `8f7aefb4b` (built by the next gate).
- `shapeIn_some_ok`, `gIn_gtS`, **`hcanS`**: `FinalCSJ3`'s `hcan` at S with no premise (decOS's run is
  `shapeIn` of `decodeInstalledJInR lrV2`; `decodeJointIn_stage`; `jcspo_dec_shape`; `jso_decodeStage_closes`).

### Status of the brief's items
1. OUT-C opening at vOCSE's log: DONE (cut step, constant unchanged). The IN-C twin at `ApSE` (`jcsOpenBndInS` is at
   `ApSS`; J7c's `Pr[XinSdSE]` needs it) is NOT done: `JcsOpenInOkG` also reads the endpoint semantics (`epxHnS`), so
   it needs an `epxHnS`-append lemma (template `OwnLogJ.epxAt_append_key`) besides `cxS_cutO_app`.
2. Replay invariant / PreWC on the good event: NOT started this session.
3. NoTraceC: NOT started.
4. hcan from decOS: DONE (sred-g84).
5. Final theorem at SUV: unit lemmas DONE. Premise list (owners) posted on the log. NOT done: the SUV wrapper
   (`SUV.verify` → verdict ≤ 1 ∧ `SU.verify`, `DeployedV2V`; and `JRelX` at SUV ↔ at SU, field equalities only, mind the
   cross-record defeq hazard), the theorem itself, and the satisfiability of every remaining premise.

## Plan for the next session (replaces the session-44 plan)
0. Root import `8f7aefb4b` (HcanS) is built by the next gate.
1. IN-C (C) at `ApSE`: `epxHnS`-append under `KeyOff`, `jcsOpenInOkG_app`, `opnIC_memW` / `jcsOpenBndInW`,
   `jcsOpenBndInSE` (template `OpnOutW`). Then `hlogE` at `vOCSE2` once J7 posts it (and `kO` off the stage tag).
2. The SUV wrapper `badSUV_leS` from `FinalCSJ3.badSU_leS` and `DeployedV2V.jDeployedSUV_verify_some_sound`.
3. PreWC on `¬ PredW` (walk lemma over `xLatS` / `colXS` at `cutAt absAny`; the replay's root-after-absorb invariant),
   NoTraceC (the replay-wide query-shape invariant).
4. The final theorem at SUV with `co` (J7b's `J7CenOpP`) as a parameter until gated; satisfiability of every premise.

## Session 46 (the coordinator's order: hlogE at vOCSE2 for OUT-C and IN-C, the SUV wrapper, PreWC on the good event, NoTraceC, the final theorem at SUV)

Merged `claude/seal-j7` @ `934e14fd9`, `claude/seal-j7c` @ `c60f9f7a6`, `claude/seal-j7b` @ `14f68aa7e`,
`claude/seal-j8` @ `1e8e8e638`; the main line was contained. No conflict. Gate sred-g85 PASSED on the merged tree (it
built root import `8f7aefb4b`).

### Gated sred-g86: `JRunSoundClosure/OpnOutE2.lean`, `JRunSoundClosure/OpnInW.lean` (item 1)
Gate PASSED (1925 modules in the axioms scope; out SHA-256 prefix `afce725af8ee0f43`), commit `ee9f9bf1b` (`git diff`
empty), root import `74bf4bef0` (built by sred-g87).
- `OpnOutE2`: `repL_keys`, `keyOff_of_key`, **`ApSE2`** (`runP (aProj s0 A) (vOCSE2 ..)`), `apSE2_run`,
  **`apSE2_bind_run`**, **`apSE2_log`**, **`hlogE_SE2`** (premise `hkO`: `some kO` off the stage tag's leaf and node
  keys), **`kO_offS`** (`hkO` at S's `kO := cfg.P₀.blockKey` from the pinned v2 keys: no new pin), **`jcsOpenBndOutSE2`**,
  **`jcsOpenBndOutSE2S`** (no premise beyond `jcsOpenBndOutSE`'s).
- `OpnInW`: no endpoint append lemma is needed. `OpnInBS`'s cover and good case are already taken at the window
  prover's log, which enters only as "the IN-C replay's log followed by more questions". So any window prover whose log
  is `ApSS`'s followed by ANY questions keeps the argument. **`JIvW`**, **`opnIC_memW`**, **`jcsOpenBndInW`**,
  `hlogI_SE`, `hlogI_SE2`, **`jcsOpenBndInSE`**, **`jcsOpenBndInSE2`** (its `hopsA` stated at `ApSE`, so J7c's
  `SWOpsI.hopsA_SE` applies unchanged).
- Constants unchanged (`epsOutS`, `epsInS`).

### Gated sred-g87: `JRunSoundClosure/FinSUV.lean` (item 2)
Gate PASSED (1926 modules; out SHA-256 prefix `3959aed22da9a5a4`), commit `dcd2d669b` (`git diff` empty), root import
`4ca6fda50` (built by the next gate).
- **`suv_verify_su`** (accepted at SUV ⇒ accepted at SU, at a statement of verdict `≤ 1`), `su_opensIn_suv`,
  **`jRelX_suv_of_su`**, `suv_opensOut_acc`;
- **`badSUV_leS`**: `FinalCSJ3.badSU_leS` at SUV over the bundle with `OutSat := SWOutSat.OutSatVS` (the run relation
  carries the verdict bound). Same bound; same inputs (`vd`, `hCen`, `ff`).

### Gated sred-g88: `JRunSoundClosure/PreWG.lean` (item 3)
Gate PASSED (1927 modules; out SHA-256 prefix `7d1f6afee65b43de`), commit `23ea40ecd` (`git diff` empty), root import
`d083a86bf` (built by the next gate).
- generic (any salted encoding): **`findPre_append_of`**, `sNode_append_of`, `sLeaf_append_of`,
  **`sDescP_append_of`**, `sDescP_end`, **`sOpenX_append_of`**;
- the bounded encoding: **`digs2_nodeQ`** (a node's children are its `PredW.digs2` digests), `sNode_children`;
- at the W2 table: **`xAns_of_good`**, **`vw2AS_append_good`**, `runLog_ans`, **`preWC_good`** (the guarded `hPreW`
  shape: on `¬ PredW qa` of the combined log, `Vw2AS` on the combined log = on the prover's log).
- Its one input `hroot`: every replay question before the replay's absorb of `r` that is answered by `r` has a prover
  question answered by `r`. This is the replay's own invariant at `PreOCS`. OPEN.
- Proposal for `hroot` (not done): the prover can choose `r` equal to a transcript digest the replay computes. If the
  prover also asked that question, `hroot` holds. Otherwise the replay's first such question is a fresh query answered
  by the prover's chosen `r`. Fold this into the prediction event: `F` = `digsP` plus the root decoded from the
  prover's output, which the log prefix determines. The bound stays under one unit per query. Constant unchanged.

### Status of the brief's items
1. `hlogE` at vOCSE2 (OUT-C) and the IN-C opening at ApSE / vOCSE2: DONE (g86).
2. SUV wrapper: DONE (g87).
3. PreWC on the good event: DONE generically and at the W2 table (g88), modulo `hroot` at `PreOCS` (OPEN).
4. NoTraceC: NOT started.
5. Final theorem at SUV: NOT stated. `co` (J7b's guarded census op) is still not gated (FINDING J7b-cen4 is being
   rebuilt). Premise list with owners: see the log entry of this session.

## Plan for the next session (replaces the session-45 plan)
0. Root imports `4ca6fda50` (FinSUV) and `d083a86bf` (PreWG) are built by the next gate.
1. `hroot` at `PreOCS`: either show it from the replay's structure, or widen `PredW` with the prover's root (post it).
2. NoTraceC: the replay-wide query-shape invariant (session-44 plan item 2).
3. The final theorem at SUV: `knowledgeSound_of_runSoundX` at SUV with `suv_opensOut_acc`, `extSU`, `badSUV_leS`, and
   `co` := J7b's guarded census op once gated (cenSU twin needed). Then show every premise satisfiable.

## Session 47 (the coordinator's order: the widened PredW and hroot at PreOCS, NoTraceC, the cenSU twin, the final theorem at SUV; mid-session ask: a guarded hFirstJ_AS for J7b)

Merged `claude/seal-j7` @ `4320ce82f` (contains `claude/seal-j7c` and `claude/seal-j7b`) and `claude/seal-j8` @
`3120ba432`; the main line was contained. No conflict. Gate sred-g89 PASSED on the merged tree (built root imports
`4ca6fda50`, `d083a86bf`; out SHA-256 prefix `b158d51566a16cee`).

### Gated sred-g90: `PredWR.lean`, `RootFS.lean`, `CenFjSubSP.lean`, `CenFirstASG.lean` (item 1 and the ask)
Gate PASSED (1940 modules in the axioms scope; NONVACUITY OK 1205; out SHA-256 prefix `34b3d23a4e932bd2`), commit
`183da2edd` (`git diff` empty), root import `336eb0141` (built by the next gate).
- `PredWR` (the single widening, ruling 14:33Z): `outOfLog`, `outOfLog_append`, `rtOf`, `rtOf_append`,
  **`PredWR qa rt`** `:= FreshHit (digsP qa ∪ rt)`, `predW_le_predWR`, `predWR_card` (`≤ 2qa + 1`),
  **`predWR_prob_le_256`** (`(qa + qp)(2qa + 1)/2^256`), **`predWR_units`** (`≤ qa·uJ` at `1 ≤ qa`,
  `qa + qp ≤ 2^126`: one unit per query, constant unchanged), `rootAns_good`, **`preWC_goodR`** (`preWC_good` with
  `hroot` discharged for ANY replay, given a reader naming `r` on every extension of the prover's log).
- `RootFS` (`hroot` at S): the OUT-C endpoint's attachment is a pure function of the frame bytes (`rdJHeader_rest`:
  the header reads exactly `runHeader` bytes; `rdRestore_rest` / `jDecOpens_rest`: the retained openings' remaining
  bytes do not depend on the expansion; **`attB`**, `attB_of_endpoint`, **`attB_of_out`**); **`rootFS`**,
  **`rootFS_of_dec`**; **`rtRootS Vs A`**; **`preWCS`**: the guarded `hPreW` at S for EVERY replay, no premise beyond
  `A.Bounded qa`.
- `CenFjSubSP.jointFirstBad_sub_ev_jointSP`: `jointFirstBad_sub_ev_jointS` with its replay inputs at the one oracle
  `G` (proof verbatim; 1459 lines, a mechanical copy of a gated proof).
- `CenFirstASG`: **`hFirstJ_ASG`** (guarded `hPreW` at `s = (A.run G).1` and `¬ PredWR`; bound unchanged on the
  event `∧ ¬ PredWR`), **`prH_guard`** (charge `Pr[PredWR]` once), **`predWR_bind_le`**.

### NoTraceC (item 2): analysis, NOT started in Lean
- `Ks_J` accepts every key, so every replay query is decoded by `forestJ1`. `traceFirstFromSq` needs a squeeze under
  `kJ` (none if the replay's keys differ from `kJ`: run key, tag keys; KeySepJ). `traceBindAbs` starts from ANY
  squeeze and traces back (fuel 1136) to a `"joint-classifier-final-source-root"` absorb.
- Non-transcript replay queries cannot decode as squeezes: a squeeze link is exactly 47 bytes (`decodeLink`: 32 + 15),
  a salted leaf is `32 + 8·rows`, a node or frontier query 64. Prover-chosen salts make leaves decode as links, so this
  length argument is load-bearing.
- Transcript squeezes (run key): under `noCollB`, the trace back follows the replay's own transcript chain (the first
  answer of a chain digest is the same question), whose absorb labels are code-fixed; none is the final-source-root
  label (that absorb is in `bindJoint`, after OUT-C). Needs a chain invariant over `PreOCS` (template: KeysQ's `AllQ`,
  plus the transcript link property). Estimated 1-2 sessions.

### Status of the brief's items
1. Widened PredW and `hroot` at PreOCS: DONE (g90), for every replay.
2. NoTraceC: analysis only (above).
3. cenSU twin: NOT started (waits on J7b's log-read census op type).
4. Final theorem at SUV: NOT stated (co not gated). Premise list as session 46's, with `hPreW` now DISCHARGED at S
   by `RootFS.preWCS` and `Pr[PredWR]` charged once via `CenFirstASG.prH_guard`.

## Plan for the next session (replaces the session-46 plan)
0. Root import `336eb0141` is built by the next gate.
1. NoTraceC: (a) generic: a query whose `ldec` item is not a squeeze gives both `none`; a squeeze not under `kJ` gives
   `traceFirstFromSq = none`; (b) `AllQ` over `PreOCS`: every non-transcript query has length `≠ 47`; (c) the transcript
   chain invariant and the label set for `traceBindAbs`.
2. The cenSU twin once J7b posts the log-read census op; the final theorem at SUV with `co` as a parameter; show
   every premise satisfiable.

## Session 48 (the coordinator's order: NoTraceC (chain invariant over PreOCS), the cenSU twin, the final theorem at SUV)

Merged `claude/seal-j7c` @ `cd566fc35` and `claude/seal-j7` @ `2798d6288` (`claude/seal-j8` and the main line were
contained). No conflict. Gate sred-g91 PASSED on the merged tree (1967 modules; built root import `336eb0141`).

### The argument (replaces the session-47 analysis)
`traceBindAbs` returns `some` only if `decBindOps` parses the traced absorbs, and a parsed bind segment ENDS with a
`joint-classifier-final-part-count` or `joint-classifier-term-point` absorb. The traced items end with the item decoded
from the query that `findPre` finds at the squeeze's state `d`; under collision freedom that is the replay's own query
answered by `d`. So a replay squeeze is harmless when its state is the answer of a logged query that does not decode as
such an absorb, whatever lies further back (no chain walk to the start is needed). `traceFirstFromSq` needs the key to
be `some kJ`. Only 47-byte queries decode as squeezes (the length argument for the Merkle queries). Fits are real
obligations: an absorb past `L` answers `zeroDig` with no query, and a squeeze right after it could be traced through a
prover entry answered `zeroDig` (hPre_no_trace is stated at every oracle).

### Gated sred-g92: `JRunSoundClosure/NoTrG.lean` (NoTraceC part 1, generic)
Gate PASSED (1968 modules; NONVACUITY OK 1233; out SHA-256 prefix `617dbce9fa452035`), commit `328331a2e` (`git diff`
empty), root import `9ad2518c4` (built by g93).
- `BadL`, `decTermOps_tp`, `decTermsOps_split`, `decSiteOps_split`, `decSitesOps_last`, **`decBindOps_last`**;
  `traceBackUntil_last`, `absPairsOf_last`;
- `BadAbs`, `ShapeOK`, `NoSq`, **`NTq kJ Q y`**, `ntq_mono`, **`noSq_of_len`**, **`traceBindAbs_none`**,
  **`traceFirstFromSq_none`**; `NTAfter`, `ntAfter_append`, **`noTrace_of_ntAfter`** (hPre_no_trace's exact form);
- triples **`TrpN kJ Pre x Post`**, `trpN_ret`, `trpN_bind`, `trpN_mono`, `trpN_ask`, `AppM`, **`trpN_allQ`**;
  **`TrOK kJ lg t`** (key not `some kJ`; state = answer of a logged `ShapeOK` query), `OpOK L op` (fits, label not
  `BadL`), **`jOpsOC_trp`** (`L < 2^64`, `47 ≤ L`), `jcOpsN_trp`, **`jcNewOC_trp`**, **`posOC_trp`**.

### Gated sred-g93: `JRunSoundClosure/NoTrK.lean`, `JRunSoundClosure/NoTrS.lean` (parts 2-3)
Gate PASSED (1970 modules; NONVACUITY OK 1235; out SHA-256 prefix `5a18c3cdc9465904`), commit `e958011f2` (`git diff`
empty), root import `f2b116903` (built by g94).
- NoTrK (generic): `trpN_obind`, `trpN_obind_ret`, **`NTX kJ Iv X`** (14 component triples of a `StepsOC`),
  `ofoldM_trpN`, **`blockStepOC_trpN`**, **`kcTailOC_trpN`**, **`inPreD_trpN`**, `noTrace_inPreD`.
- NoTrS (at S): `kcS_trpN`, `PreOCS_trpN`, **`noTrace_PreOCS`**: hPre_no_trace at `PreOCS Lq cfg (kcS Lq cfg Xs Rp
  Bp)` from `hL64 : Lq < 2^64`, `h47`, `hLJ`, `hs`, `hL`, `hkey`, `hhdr`, `hin` (bind + IN-C ops `OpOK`), `hdec` (decOS
  keeps every frame), `hX : ∀ s, NTX kJ (TrOK kJ) (Xs s)`. None carries a conclusion.

### Gated sred-g94: `JRunSoundClosure/NoTrP.lean` (part 4, first discharges at S)
Gate PASSED (1971 modules; NONVACUITY OK 1236; out SHA-256 prefix `33376ded59f1c7dc`; built root `f2b116903`), commit
`2ed14ff07` (`git diff` empty), root import `27667cd0a` (built by the next gate).
- `badL_len`, `opOK_abs`, `hbindS`, `hstageS`, **`hhdrS`** (from `FarDepSJ.JHdrPinS`, `hL20`), `hsrcS`, `jcSqOC_trp`;
  `jointKeyS`, **`hkeyNT`** (run key ≠ joint key from `cfg.hkeys`);
- at `XsS`: `xsS_pos`, `xsS_bindRoot`, `xsS_absorbStage`, `xsS_absorbA`, `xsS_absorbH`, `xsS_absorbM`,
  `xsS_challenges` (7 of NTX's 14 fields).

### Status of the brief's items
1. NoTraceC: REDUCED at S to named component facts (g93) and partly discharged (g94). OPEN (this lane): `hdec`
   (decOS's queries `NoSq`: salted leaf `32 + 8·len`, node `64`; template `KeyDecS`'s keysQ chain, with lengths),
   `hin`'s IN-C part (`inOpsJ` ops fit and labels, on every shaped segment), and NTX's `decodeFrame`, `decodeOut`
   (Merkle, `NoSq`), `slots` (`jcSlotsLoopOC`, fits from the geometry), `maskVerify` (`maskFieldOC`), `tower`
   (`towerVerifyOC`: fresh transcripts under `blockKey = jV1OpeningTranscript ≠ jJointOpeningTranscript`, Merkle at
   tag keys), `inC` (`incVerifyOC`), `outC` (`outcVerifyOC`). Also `hL64 : Lq < 2^64` becomes a final-theorem premise
   (public). Estimate 2-4 sessions.
2. cenSU twin: NOT started. J7b's census op is being restructured under ruling J7b-anc1 (the census window's
   computation becomes prover, then the replay Rb = PreOC then bindJointOC). Note for J7b: Rb's no-step premise is the
   same shape as hPre_no_trace; NoTrG's TrpN/TrOK calculus and NoTrK's NTX/kcTailOC_trpN/inPreD_trpN carry over by
   replacing `NTq` with the window-step predicate (it only needs prefix monotonicity).
3. Final theorem at SUV: NOT stated (co not gated).

## Plan for the next session (replaces the session-47 plan)
0. Root import `27667cd0a` (NoTrP) is built by the next gate.
1. NoTraceC remaining fields, cheapest first: `hdec` and NTX `decodeFrame` / `decodeOut` (length-tracking copies of
   the keysQ chains of `KeyDecS` / `KeyFrS`: every Merkle query has length `≠ 47`); `maskVerify`; `slots`; `inC`,
   `outC`; `tower` last. Then `hin`'s IN-C ops. Assemble `NTX kJ (TrOK kJ) (XsS Lq cfg s)` and `noTrace_PreOCS` at
   `Xs := XsS`, `kJ := cfg.P₀.jointKey`.
2. The cenSU twin once J7b posts the census op (after the anc1 restructure); the final theorem at SUV with `co` as a
   parameter; satisfiability of every premise.

## Session 49 (the coordinator's order: J7b first, then hdec / decodeFrame / decodeOut, the remaining NTX fields, NoTraceC at S, the cenSU twin, the final theorem at SUV; mid-session: PredWR' lift, hPreK / hPreT)

Merged `claude/seal-j7` @ `d44b21d70` (contains j7b, j7c, j8; root-import conflict kept both lines) and later
`claude/seal-j7b` @ `abe5ff195` (SBPw), no conflict.

### Gated sred-g95: `NoTrW.lean`, `NoTrF.lean` (item 0: J7b's question of 15:14Z)
Gate PASSED (1988 modules in axioms scope; NONVACUITY OK 1253; out SHA-256 prefix `a6b7520b866e4096`; built NoTrP's
root `27667cd0a`), commit `051f1f229` (`git diff` empty), root import `911a79186` (built by g96).
- NoTrW: the triple calculus at ANY per-query predicate `N : Lg L → QB L → Prop`: `NAft`, **`TrpG`**, `trpG_*`,
  `trpG_monoN`, **`trpG_at`** (FR0's `hpos` shape after any prior log), **`NTXG`**, `blockStepOC_trpG`,
  `kcTailOC_trpG`, the transcript interface **`TrStep N TI Ok`**, `jOpsOC_trpG`, `jcNewOC_trpG`, `posOC_trpG`,
  `inPreD_trpG`; the NTq versions are instances (`trpN_iff` and `ntxG_of_ntx` by `Iff.rfl` / field copy, `trStep_ntq`).
- NoTrF: the census forest instance: `DeadS`, `deadS_link`, `deadS_start`, `NCen`, `chgF_zero_of_nCen`, `trStep_cen`,
  `cenStart`, `forestJ1_start_ne`. J7b then moved the census window to `SBNs.forestC` (links only at `some kJ`), so
  what the census needs is the log-free key clause (hPreK / hPreT), not NCen.

### Gated sred-g96: `NoTrD.lean`, `CenFirstASE.lean`, `RootPw.lean` (item 1; the PredWR' ruling)
Gate PASSED (1993 modules; NONVACUITY OK 1258; out SHA-256 prefix `8fc0d2eca0f59935`), commit `5c7ed2aed` (`git diff`
empty), root import `d5d5e5e96` (built by g97).
- NoTrD: `NL q := q.2.1.length ≠ 47`; S's decoders ask no 47-byte query (leaf `32 + 8·rows` by `rdManyFp_len`, node
  `64`): `decInJS_nl`, `decodeOutOC_nl`, `vDecFrameOC_nl`; **`hdecNT`** (= `noTrace_PreOCS`'s `hdec`, DISCHARGED),
  **`xsS_decodeFrame`**, **`xsS_decodeOut`**.
- CenFirstASE: **`hFirstJ_ASE`** = `hFirstJ_ASG` at any guard event `Pw` (proof verbatim).
- RootPw: **`preWCS'`** (guard `¬ PredWR'`, via `SBPw.predWR_le_predWR'`), **`hFirstJ_ASW`** (the guarded first rung
  at S under `PredWR' qa (rtRootS Vs A)` with `hPreW` DISCHARGED).
- Review of SBPw (J7b): correct. `predWR'_units` needs `1 ≤ qa`: the final theorem takes the adversary-budget premise
  `1 ≤ qa` (a 0-query adversary is covered at qa = 1 since `Bounded` is monotone); recorded as an adversary-budget
  premise.

### Gated sred-g97: `NoTrJk.lean`, `NoTrM.lean`
Gate PASSED (1995 modules; NONVACUITY OK 1260; out SHA-256 prefix `02eef72f6cef086d`), commit `69987c757` (`git diff`
empty), root import `aff3039dc` (builds in the next gate).
- NoTrJk: **`keySepJS cfg`** (stage tag, every tower role tag, run key, block key all separated from
  `some cfg.P₀.jointKey`, from `cfg.hkeys`), `tagK_ne_joint`, `roleK_ne_joint` (for J7b's hPreK and for J8).
- NoTrM: the mask check at any `(N, TI)` with `TrStep N TI (OpOK L)` and the Merkle kit `MerkOK N tag`:
  `maskVerifyOC_trpG`, `maskFieldOC_trpG`, `xsS_maskVerifyG`; instances **`xsS_maskVerify`** (NTX field, 10 of 14)
  and **`xsS_maskVerifyK`** (key clause, `NK kJ` / `TK kJ`, `trStep_key`, `merkOK_key`).

### Status of the brief's items
0. J7b: DONE (answered, generic calculus gated).
1. hdec, decodeFrame, decodeOut: DONE (g96).
2. NTX at XsS: 10 of 14 (pos, bindRoot, absorbStage/A/H/M, challenges, decodeFrame, decodeOut, maskVerify). OPEN:
   slots (`jcSlotsLoopOC`), inC (`incVerifyOC`: slot loop, mask, `checkOpeningOC`, `pcsAtOC`), outC
   (`outcVerifyOC`), tower (`towerVerifyOC`: fresh transcripts under `blockKey`, Merkle at role tags), and `hin`'s
   IN-C ops `OpOK`.
3. NoTraceC at S: waits on 2.
4. hPreK / hPreT for J7b (coordinator, 15:4xZ): CONFIRMED on the log; route = NoTrW at `N := NK kJ`,
   `TI := TK kJ`; mask done (g97); the other 13 fields at the key clause still to state (transcript-only fields via
   `TrStep`, decoders via `KeyDecS.decOS_keysQ` / `KeyFrS.decFrS_keysQ` / `decOutS_keysQ` + `tagK_ne_joint`).
5. cenSU twin, final theorem at SUV: NOT started (co not posted).

## Plan for the next session (replaces the session-48 plan)
0. Root import `aff3039dc` (NoTrJk, NoTrM) is built by the next gate.
1. Make slots / inC / outC / tower generic over `(N, TI)` with `TrStep` + `MerkOK` (+ a fresh-transcript kit for the
   tower's `blockKey` transcripts) so each gives both the NTq field and the key-clause field; then `hin`'s IN-C ops.
2. The key-clause NTXG at XsS (all 14), then **hPreK / hPreT at `PreOCS (kcS ..)`** via `inPreD_trpG`
   (start query at `cfg.key ≠ some kJ`); post "HPREK AT S DONE".
3. `noTrace_PreOCS` at `XsS` with every premise discharged; post "NOTRACEC AT S DONE".
4. cenSU twin on J7b's co; the final theorem at SUV with `PredWR'`, `1 ≤ qa`, `Lq < 2^64` classified.

## Session 50 (the coordinator's order: hPreK / hPreT at PreOCS first, the remaining NTX fields, NoTraceC at S, the cenSU twin, the final theorem at SUV; mid-session: J7b CO READY 16:01Z, FINDING J7b-hd1 ruled (a) 16:16Z, PreOCS2 note)

Merged `claude/seal-j7` / `claude/seal-j7b` twice (root-import conflict at `SiteTailJ` / `SBFjT`, `SBRb2`: kept both,
no duplicate). Gate sred-g98 PASSED on the first merged tree (2005 modules in axioms scope; NONVACUITY OK 1270; out
SHA-256 prefix `192bfbd177bc9acb`; built root `aff3039dc`).

### Gated sred-g99: `RedKW.lean`, `RedKT.lean`, `CenZS.lean` (items 1 and 4)
Gate PASSED (2035 modules, AXIOMS OK, 62499 decls; NONVACUITY OK 1302; out SHA-256 prefix `6f44c4db56efacbb`),
commit `af6daa4a3` (`git diff` empty), root import `b32d72fb8` (builds in the next gate).
- RedKW (generic in a key predicate `Kp`, NO fit assumed: an unfit absorb asks nothing and keeps the key): **`KeyW Kp Q
  x`** (structural), `kw_bind`, `kw_mono`, `kw_allQ`, **`kw_log`**, `kw_ebind`, `kw_ebindR`, `kw_obind`; `kw_ops`,
  `kw_new`, `kw_sq`, `kw_ab`, `kw_chVec`, `kw_idxLoop`, `kw_chIdx`, `kw_scLoop`, `kw_scVerify`; `kw_slotsLoop`,
  `kw_stSlotsLoop` (with `jcJStSlotStepX_t'`); `kw_groupDraws`, `kw_gdFold`, `kw_openCh`, `kw_checkOpening`,
  `kw_checkTokenEp`, `kw_rhos`, `kw_absorbVecs`, `colsCheckOC_mq`, `kw_pcsVerify`, `kw_pcsAt`; `kw_maskVerify`,
  `kw_maskField`; **`kw_incVerify`**, `kw_outcSlots`, **`kw_outcVerify`**.
- RedKT: per-oracle `KeyO`; `kw_bindBlock`, `kw_drawFields`, `kw_context`, `kw_absTerm`, `ko_firstReplay`,
  `ko_laterChain`, **`ko_tower`**; `KJ`, `trpK`, `trpK_allQ`, `vDecFrameOC_kq`; **`ntxK`** (all 14 fields of
  `NoTrW.NTXG (NK kJ) (TK kJ) (XsS Lq cfg s)`); `kcTailOC_trpGo`, `trK_ops`, `inPreD_trpK`, `preOCS_trpK`;
  **`hPreK_S`**, **`hPreT_S`** (posted "HPREK AT S DONE"). Inputs: `2^20 ≤ Lq` and the pinned keys only.
- CenZS (the cenSU twin, generic in the census data per the 16:16Z instruction): `cenRhs`, **`cenRhs_eq`**,
  `CenEvS`, **`cenSUZ_le`** (input `hB : prH CenEvS ≤ cenRhs q`), `cenB_of_Z` (`J7CenOpZ.bound` gives `hB` at S).
- Hazard found (now in this record): at OUT-C, any elaboration that met `ogeoA V` / `V.lay` (including
  `refuseIf (… ≠ V.lay.nFunctionals)`-adjacent steps) evaluated `outcLay` and timed out even at 6M heartbeats;
  `generalize ogeoA V = gA; generalize ogeoH V = gH; generalize V.lay = ly` right after `unfold outcVerifyOC` (as
  `QLVStageB.outcVerifyOC_bounded` does) fixes it.

### Status of the brief's items
1. hPreK / hPreT at `PreOCS (kcS ..)`: DONE (g99). Per the coordinator's PreOCS2 note they stay at PreOCS.
2. Remaining NTX fields at `NTq` (NoTraceC): NOT done. Analysis: the key clause needed no fit; `NTq` does (an unfit
   absorb answers `zeroDig` with no query, and a later squeeze from it may be traced). Fit obligations at S's
   geometry: (a) slots: `pb-term` absorbs `sp.terms` BEFORE `jcJSlotStepX` checks `terms.length = nPriv`, so the
   obligation is `48 + |labPbTerm| + 16·nPriv(s) ≤ Lq` for every slot `s` of `PbS cfg k` (and the round polynomial
   `16·(degree+1)`, degree from `slotShape`); (b) tower: `bindBlock`'s `va` / `vh` values absorbs (`16·|va|`, lengths
   from `finishClaims`), and the tower's fresh transcripts at `blockKey` need a `TrOK`-style invariant for the
   `blockKey` transcripts; (c) inC / outC: the PCS group vectors and proximity vector (lengths checked against the
   geometry before absorbing? to verify), the stage slot loops as (a). The generic route: `NoTrW.TrStep` + a fit
   invariant carried by the frame (from `decodeFrame`'s geometry) or a per-slot geometry bound at S.
3. NoTraceC at S: waits on 2.
4. cenSU twin: DONE generically (g99); co's S instance is J7b's.
5. Final theorem at SUV: NOT started.

## Plan for the next session (replaces the session-49 plan)
0. Root import `b32d72fb8` (RedKW, RedKT, CenZS) is built by the next gate.
1. NoTraceC's remaining NTX fields at `NTq` (slots, inC, outC, tower): first establish the fit facts at S's geometry
   listed above (cheapest: a uniform bound `nPriv(s), degree(s) ≤ c` for `PbS cfg k` and the stage `bp`s); if a fit
   depends on adversary data not checked before its absorb, report a FINDING with options (strengthen `NTX.slots`
   with a frame-shape invariant from `decodeFrame`, or a TrOK variant tolerating dropped absorbs).
2. `hin`'s IN-C ops, then `noTrace_PreOCS` at `XsS` with every premise discharged; post "NOTRACEC AT S DONE".
3. The final theorem at SUV with `cenSUZ_le` (co's bound as input), `PredWR'`, `1 ≤ qa`, `Lq < 2^64` classified; use
   J7c's dry run (`SWDry.dry_badSUV`, `vdDry`) as the template.

## Session 51 (the coordinator's order: NoTraceC's remaining NTq fields (slots, inC, outC, tower), NoTraceC at S, the punch-list items, the final theorem at SUV)

Merged `claude/seal-j7c` @ `378f8277b` (sj7c-g49: SWDryW, SWCenZ, SWDry2), `claude/seal-j7b` @ `0b8ef6878` (sj7b-g49,
contains j8 sj8-g116) and `claude/seal-j7` @ `e3d0954bc` (sj7-g100: BatPb, BatPbS); no conflict. Gate sred-g100
PASSED on the merged tree (2046 modules; NONVACUITY OK 1311; built root `b32d72fb8`).

### The pb-term question (item 1): NO FINDING
`SrcRep.jcSlotStepOC` (and the stage twin) asks every oracle read first, so the `pb-term` absorb of `sp.terms` comes
before the pure checks. But the executable model `ExecBlockVerify.slotStep` checks `slotDefChecks` (pinning `nPriv =
slotTerms P s`) and `exGuard (terms.length ≠ nPriv)` BEFORE the `pb-scalar` absorb, and the code does the same
(`private_block/argument.rs:2325`, the terminal count before `pb-scalar`; the wire decoder `run_fork_wire.rs`
`validate_fork` also checks `sp.terms.len() == lay.slot_terms(i)`). In the query form an over-long `sp.terms` only
makes the eager absorb unfit (no query, state `zeroDig`) on a path the pure step refuses, and the slot loop asks
nothing after a refused slot. On an accepted slot the absorb is `55 + 16·slotTerms P s` bytes, a geometry fact. The
sumcheck checks each round's length before its absorb. The openings: group vectors pass `groupCheck` (every one: the
count is checked and `rhos` returns one combination per group) and the proximity vector's length is checked, both
before their absorbs.

### Gated sred-g101: `JRunSoundClosure/RedSl.lean`, `JRunSoundClosure/RedSt.lean` (item 1: slots, inC, outC)
Gate PASSED (2048 modules; NONVACUITY OK 1313; out SHA-256 prefix `b0f14ddd2f1add9f`), commit `bf8aa1eb2` (`git diff`
empty), root import `d1169cfd0`.
- RedSl: `jcAbOC_trpGc` (absorb with a conditional fit), `jcScLoopOC_trpG`, `jcScVerifyOC_trpG`,
  `jcSlotStepX_terms` / `jcJSlotStepX_terms` / `jcJStSlotStepX_terms`, `SlFit`, `SOkG`, `slotPre_trpG`,
  **`jcSlotsLoopOC_trpG`**, **`jcStSlotsLoopOC_trpG`**, `slFit_out`, `slFit_PbS`, `xsS_slotsG`, **`xsS_slots`**.
- RedSt: `trpG_ebind`, `trpG_ebindR`, `trpG_false`, `EOkG`, `VOkG`, `groupCheck_len`, opening challenges
  (`groupDrawsOC_trpG` .. `checkTokenEpOC_trpG`), `rhosOC_trpG`, `foldAb_trpG`, **`pcsVerifyOC_trpG`**,
  **`pcsAtOC_trpG`**, `preW_trpG`, `absOK`, `rootAbsOps_ok`, `incHeadOps_ok`, `outcHeadOps_ok`,
  **`incVerifyOC_trpG`**, `outcSlotsOC_trpG`, **`outcVerifyOC_trpG`**, `slFit_inS`, `slFit_outS`, `inS_logN`,
  `inS_epLogN`, `outS_logN`, `xsS_inCG`, `xsS_outCG`, **`xsS_inC`**, **`xsS_outC`**.
- NTX fields at `XsS`: 13 of 14 (all but `tower`). Inputs: `Lq < 2^64`, `2^20 ≤ Lq` only.
- Hazard (now in this record): `omega` on a goal with `2 ^ 8` / `2 ^ 12` next to `hL20 : 2 ^ 20 ≤ Lq` hit maximum
  recursion depth; `exact le_trans (by norm_num) hL20` works. Unifying `(XsS ..).inC` with a lemma at `viDS cfg` also
  hit maximum recursion; `show` the `incVerifyOC (cfg.pubAt s).input ..` form, then `rw [FarDepSJ.pubAt_inputS]`.

### FINDINGS in this lane's own structures (fixed or being fixed in-lane; not FOR VICTOR)
- red-NT1 (FIXED, NoTrB below): `NoTrK.NTX.tower` / `NoTrW.NTXG.tower` quantify over EVERY source-claim triple `sc`.
  At S that field is unsatisfiable: with `va` and `vh` both too long for `Lq`, the bind's two value absorbs ask nothing
  and leave the run transcript at `zeroDig`; its draws then squeeze from a state that, at an oracle never answering
  `zeroDig`, is the answer of no logged query. The block step only passes `sc` with `B.sourceClaims k ac hc = some sc`,
  which at S pins `va.length + vh.length = nT` (`siteClaims` checks each count; `QLVerifyC.vSourceClaims_len`, as
  `XsG.XJ_bounded` uses). Fix: `NoTrB.NTXB` restricts the tower field to those `sc`.
- red-NT2 (FIXED in the assembly, discharge open): `NoTrS.noTrace_PreOCS`'s `hin` quantifies over every `JInSeg`.
  `JIncShaped` pins the core's shape and the closing opening's group COUNT, not its vectors' lengths, and IN-C's
  operations absorb them: unsatisfiable at S. Fix: `NoTrB.inPreD_trpND` reads the fit off the decoder's triple
  (`hdecI`: the decoder's post gives `OpOK` on the segment it returns; at S `RDPb.inS_fit` gives the fits on decoded
  segments).

### Gated sred-g102: `JRunSoundClosure/NoTrB.lean`
Gate PASSED (2049 modules; NONVACUITY OK 1314; out SHA-256 prefix `2c8d011478847834`), commit `4be329f86` (`git diff`
empty), root import in the next commit (built by the next gate).
- **`NTXB N Iv X B`**, `ntxB_of_ntxG`, **`blockStepOC_trpB`**, **`kcTailOC_trpB`**, **`inPreD_trpND`**, `kcS_trpB`,
  **`PreOCS_trpB`**, **`noTrace_PreOCS_B`** (`hX : ∀ s, NTXB (NTq kJ) (TrOK kJ) (Xs s) (Bp s)`, `hdecI` in place of
  `hin` / `hdec`; other inputs as `noTrace_PreOCS`).

### Status of the brief's items
1. NTq fields: slots, inC, outC DONE (g101). tower OPEN (plan below). pb-term: no finding.
2. NoTraceC at S: assembly restated over NTXB (g102). OPEN: `xsS_tower` (restricted), `hdecI` at S (= `NoTrD.hdecNT`
   + `RDPb.inS_fit` + a label lemma: no absorb label of `inOpsJ` is `BadL`; the IN-C labels checked so far are at most 12 bytes, the full list is to verify),
   then `noTrace_PreOCS_B` at `Xs := XsS Lq cfg`, `Rp := RpS ..`, `Bp := BpS ..`, `kJ := cfg.P₀.jointKey`.
3. Punch-list items (O's `hU bV hv nV hnV hA hV`, `kc := kcS`, `ff`): NOT started.
4. Final theorem at SUV: NOT started.

## Plan for the next session (replaces the session-50 plan)
0. Root imports `d1169cfd0` (RedSl, RedSt) and the NoTrB root import are built by the next gate.
1. `xsS_tower` at `NTq` for `sc` with `(BpS ..).sourceClaims k ac hc = some sc` (so `va.length + vh.length = nT`):
   tower decode (Merkle, `NL`), `jcBindBlockOC` (values fit from `nT`; the anchor transcript at `some K_open` starts
   with a start query: prove `TrOK` after a fresh transcript whose domain decodes as no link, `decide +kernel` on the
   concrete `ascii` domains), `jcContextOC`, `firstBlockReplayOC` / `replayOC` ×2 / `verifyBaseOC` (every absorb is
   guarded by a length check first: rounds count, `gens.length ≤ checks`, `msg.length = width`, `pads.length = pads`;
   carry `TrOK lg b.tr` through `Batch`), `absTermOC`. `K_open ≠ kJ` from `NoTrJk.keySepJS`.
2. `hdecI` at S; then `noTrace_PreOCS_B` at XsS with every premise discharged; post "NOTRACEC AT S DONE".
3. Punch-list items, then the final theorem at SUV from `SWDry2.dry2_badSUV` (other lanes' items as named parameters).

## Session 52 (the coordinator's order: xsS_tower, hdecI at S, NoTraceC at S, the punch-list items, the final theorem at SUV; mid-session: item 3b, the block D data)

Merged `claude/seal-j7c` @ `c11d6e64d` (sj7c-g51: SWDry3, SWOthP, SWRepS) and `claude/seal-j7` @ `2d219162d` (sj7-g101..103,
contains `claude/seal-j8` @ `5ec13058a`, sj8-g117); `claude/seal-j7b` already contained. No conflict. Gate sred-g103
PASSED on the merged tree (2061 modules; built roots `d1169cfd0`, `0ed567d5f`).

### Gated sred-g104: `RedTwP.lean`, `RedTwS.lean`, `RedDcI.lean` (items 1-3)
Gate PASSED (2064 modules, AXIOMS OK 63097 decls; NONVACUITY OK 1329; out SHA-256 prefix `45621a453f5fa8f4`), commit
`a808ac26a` (`git diff` empty), root import `2aaa4c51c` (built by sred-g105).
- RedTwP: `trpN_jcOGuard`, `trpN_jcOBind`, **`trpN_repP`** (any `SrcSkip.RepP` replay of `OpOK` operations is an `NTq`
  triple keeping `TrOK`), `trpN_repPO`, `trpN_repPT`, `jOps_trpN`, `trpN_nl`; `OpOK` of every rung's operation list
  (`absOKs`, `foldOps_ok`, `idxOps_ok`, `drawsOps_ok`, `firstT0Ops_ok`, `firstStartOps_ok`, `blockT3Ops_ok`,
  `laterT0Ops_ok`, `laterT3Ops_ok`); Merkle checks never 47 bytes (`authOC_nl`, `oldColsOC_nl`, `laterColsOC_nl`,
  `baseColsOC_nl`); **`firstReplayOC_trpN`**, **`replayOC_trpN`**, **`verifyBaseOC_trpN`** (BASE's message/pads
  length-checked before absorbing; fits `71 + 16·width`, `68 + 16·pads`), **`laterChainOC_trpN`**.
- RedTwS: `firstDecodeOC_nl`, `bindBlockOC_trpN` (value fit `71 + 16·(|va|+|vh|)`), `contextOC_trpN`, `absTermOC_trpN`,
  **`towerVerifyOC_trpN`** (any `BlockCfg` with `K_open ≠ kJ` and BASE fitting); at S `srcClaims_lenS`
  (`|va|+|vh| = nT` on a passed `sc`), `blockKey_ne_joint`, `towerFitS`, **`xsS_tower`**, **`ntxBS`** (all 14 NTXB
  fields at `XsS`, `kJ = cfg.P₀.jointKey`).
- RedDcI: `LabOK`, **`labOK_inOps`** (no IN-C absorb label is 27 or 33 bytes, every segment), **`hdecIS`**, `hLJS`,
  **`noTraceC_S`** (NoTraceC at S; premises `Lq < 2^64`, `2^20 ≤ Lq`, `hdom`, `hp`, all public). Posted "NOTRACEC AT S
  DONE".

### Gated sred-g105: `RedOq.lean`, `RedFin.lean` (item 4)
Gate PASSED (2066 modules; NONVACUITY OK 1331; out SHA-256 prefix `39977ac72ec64a9e`), commit `752144167` (`git diff`
empty), root import `35e3dcd5b` (built by sred-g106).
- RedOq: `J7OthQ` (`SWOthP.J7OthP` minus `hU bV hv nV hnV hA hV`), **`J7OthQ.toP`** (`nV := Σ_w (ℓ+1)`, `hnV` from
  `O.hℓ` via `CBFor2.chsW_fLen`).
- RedFin: `hVS` (213 windows, `bVE2S + 213·(NRS+1) + 1 ≤ 2^63`), **`dry5_badSUV`** (`dry4_badSUV` with `hdom` first and
  `hs`, `hL` from it; `kc := kcS …`; `ff := farFactsS_pin … hdom hp (HcanS.hcanS Lq cfg)`; `O := J7OthQ.toP O hU bVE2S
  (vOCSE2S_bounded … decOutS_bounded) (aProj_bounded s0 hA0) hVS`).

### Item 3b (block D data), started
- RedMs (gate sred-g106 PASSED, 2067 modules, NONVACUITY OK 1332, out SHA-256 prefix `f34c3efb7db8e9db`; commit
  `f7abf4892`, `git diff` empty; root import in the next commit, built by the next gate): `msXOf U Rm` (the functionals as Σ `mdot` on the rows), `hlinOf` (`hlin` by `rfl` for any
  rows).
- RD at S: J7's `BatRS.jcRJS (cfg.pubAt sJ).tags Lq h64 21 21 42 pos kr rows e Q` (salted `cxSR` extraction; `htieS`
  uses it with `kr := (PS).G.k`, `rows := a.rows + h.rows`); to pin `kr = 7`, `e`, `Q` and check `(PS).G.k = 7`.
- RmB at S: OPEN. `AsmJR.jcRmJ` reads v1's `Link.colsC` (unsalted): not usable at S (audit rule). Needs a salted
  mask-row extraction (the mask's leaves at `cfg.P₀.stageTag`, `maskFieldOC lrV2OC … 23`), the twin of `cxSR` for `M`;
  then `e2` (W2's radius) as J7's `jcRJS` `e`.

### Classified premise list of `dry5_badSUV` (the final theorem's punch list)
- Public (satisfiable at the deployed fixture / evaluated): `Lq`, `hL20`, `hL64`, `h64`, `hL2`, `R`, `hR`, `hWeights`,
  `hIn`, `hOut`, `cfg`, `hp`, `hdom`, `hPV`, `hVV`, `hEF`, `hPv`, `hd0`, `hnI`, `U`, `hU`, `hbij`, `hK` (`K = GF(p²)`),
  `qa`, `h1 : 1 ≤ qa`, `hqa : qa < 2^100`, `hA0 : A.Bounded qa` (adversary budget).
- Block D data (item 3b): `RD` (J7's `jcRJS`), `RmB` (open), `msX := msXOf U RmB` (hlin by `rfl`), `e2`; `dBase rJ tJ rB
  tB` (base data, J7c's dry-run inputs).
- Other lanes, named parameters: J7c: `gS gB hgI hgL hgO hgK`, window head facts `hS hSi hB hBi hBT`, `hposN`, the five
  window fields; J7: `O : J7OthQ` (incl. `hcFirst`), root pins `hcR hcT hcA hcP`; J7b: `co` at S (inside `dry2`'s type).
- Discharged here: `kc`, `ff`, `hs`, `hL`, O's `hU bV hv nV hnV hA hV`, NoTraceC at S (`noTraceC_S`, for J7b's
  transfer to PreOCS2).

### Status of the brief's items
1. `xsS_tower`: DONE (g104). 2. `hdecI` at S: DONE (g104). 3. NoTraceC at S: DONE (g104), posted.
4. Punch list (O's seven, `kc`, `ff`): DONE (g105), posted. 3b: `hlin`/`msX` done (g106); `RD` to pin; `RmB`, `e2` OPEN.
5. Final theorem at SUV: `dry5_badSUV` is the current form (a definition whose type is the theorem); the theorem with
   3b and the other lanes' items as named parameters is NOT yet stated separately.

## Plan for the next session (replaces the session-51 plan)
0. Root import `35e3dcd5b` (RedOq, RedFin) was built by sred-g106; RedMs's root import is built by the next gate.
1. Item 3b: S's salted mask-row table `RmS` (the `M` twin of `BatRX.cxSR`: leaves at `cfg.P₀.stageTag`, 23 slots, width
   512), `msX := msXOf U RmS`, `RD := BatRS.jcRJS … 7 rows e Q` with `kr = 7` checked against `(PS).G.k`, `e2`; ask J7
   for the mask extraction if it has one.
2. `dry6_badSUV`: `dry5_badSUV` at those data; then the final theorem at SUV with the other lanes' items as named
   parameters and each remaining premise shown satisfiable.

## Session 53 (the coordinator's order: salted RmS, RD at kr = 7 and e2, dry6 with the 3b data, the final theorem at SUV; mid-session: use J7's BatHgS.gk7)

Merged `claude/seal-j7b` @ `c60fa1618` (contains `claude/seal-j7c` @ `008e580d4`, `claude/seal-j8` @ `c9d00c44d`) and
`claude/seal-j7` @ `bd70f6cb1` (sj7-g106 `BatHgS.gk7`; J7c sj7c-g55 `SWRepA`/`SWRepB`). No conflict; no existing Lean
file changed.

### Item 1 (salted `RmS`): already supplied by J7b
J7b's `SBPo3.RmS U tag Lq h64 := fun _ cu rt => Link.mRowX U 23 (colsG (cxS tag Lq h64) 23 cu.2.1 rt.2.1)` (gated
sj7b-g19) is the `M` twin of `cxSR`: the salted extraction `SWExt.cxS` at depth 12, `2·23 + 4` words. With
`msX := SBFm.msXS U cfg.P₀.stageTag Lq h64` (the instance's `M` semantics, the form `SBFm.hcM_SS`'s `hmsX` asks) and
`hlin := SBPo3.hlinS`. `RedMs.msXOf` is not used at S (kept; harmless).

### Gated sred-g107: `RedPn.lean`, `RedFx.lean` (items 2-4)
Gate PASSED (2170 source modules; AXIOMS OK 2086 modules / 63460 decls; NONVACUITY OK 1353; out SHA-256 prefix
`9ecf279bb83d87a6`; also built root `09fc6a48d`), commit `bdc2e53d1` (`git diff` empty), root import `ababfd9eb`
(root `lake build ZK60Formal` already OK, sred-b109).
- RedPn: `jSegS_rows` (`G.a.rows + G.h.rows = 76`), `jSegS_k` (= J7's `BatHgS.gk7`), **`rdS tags Lq h64 : JcRD Lq 7
  (Fin (2^20+275)) (Fin (2^21)) := BatRS.jcRJS tags Lq h64 21 21 42 (fun j => j) 7 76 524150 256`**, `rdS_e` (= the
  installed `firstRungV2.radius`), `rdS_he` (`jcRJS_atG_src`'s radius premise), **`e2S := w2V2.radius`** (`= 114619`,
  `e2S_ud`: inside unique decoding), **`hL2S`**. `Q = 256` is the shield block layout's; the claim semantics does not
  depend on `Q` (pad columns weigh `0`, `Link.cwK`).
- RedFx: **`dry6_badSUV`** = J7c's `SWRepB.dry5_badSUV` (O at the pass's own listings, J7c-pos1 fixed) with `hs`, `hL`,
  `kc`, `ff`, O's seven fields (`RedOq.J7OthQ.toP`), `RD := rdS (cfg.pubAt sJ0).tags Lq h64`, `Rm := RmS`,
  `msX := msXS` (both at `cfg.P₀.stageTag`), `hlin := hlinS`, `hL2 := hL2S hL20`, `e2 := e2S`; **`soundSUV : type_of%
  @dry6_badSUV`** (the final theorem at SUV, a theorem); **`kSatS`** (`GF[u]/(u²−7)` meets `hU`, `hbij`, `hK`);
  **`pubSatSUV`** (every public premise together at `Lq = 2^20`, `jZeroRun`, `jDeployedConfigS jZeroRun`, `qa = 1`,
  the adversary returning at once).

### Classified premise list of `soundSUV`
- Public, all satisfiable together (`pubSatSUV`): `Lq hL20 hL64 h64`, `R hR hWeights hIn hOut`, `cfg hp hdom hPV hVV
  hEF hPv hio`, `d0 hd0` (any source), `o0 h0` (any core), `nI hnI`, `K U hU hbij hK`; free: statements `sJ0 s0`, coin
  values `dBase rJ tJ rB tB`.
- Adversary budget: `qa h1 hqa A hA0`.
- J7: `O : RedOq.J7OthQ …` (incl. `hcFirst`, at `RD := rdS`), root pins `hcR hcT hcA hcP`, `hcIO_SE2F`'s window inputs
  `o Zh sH eI sk εmax hoff hWr hw hok`.
- J7c: `gS gB hgI hgL hgO hgK`, head facts `hS hSi hB hBi hBT`, `hposN`, `hFn` (new in SWRepB), the five window fields
  `hcLaterF hcMF hcScF hcRelF hcLkF`.
- J7b: `co`.
- Discharged here: `hs hL kc ff`, O's `hU bV hv nV hnV hA hV`, `RD Rm msX hlin hL2 e2`.
- Note for J7: `BatSI.htieS` is stated at `RD := jcRJS … (PS).G.k ((PS).G.a.rows + (PS).G.h.rows) e Q`; at `soundSUV`
  the RD is `rdS` (literal `7`, `76`, `e = 524150`, `Q = 256`); `RedPn.jSegS_k` / `jSegS_rows` give the equalities.

### Status of the brief's items
1. Salted `RmS`: DONE (J7b's `SBPo3.RmS`). 2. `RD` at `kr = 7`, `e2`: DONE (g107). 3. `dry6` with 3b: DONE (g107).
4. Final theorem at SUV: `soundSUV` stated (g107), public premises satisfiable together (`pubSatSUV`); other lanes'
   items are named parameters (list above).

## Plan for the next session (replaces the session-52 plan)
0. Root imports of RedPn, RedFx (`ababfd9eb`) already built (sred-b109); the next gate re-checks them.
1. Follow the other lanes' deliveries (J7 hcFirst READY at `rdS`; J7c window fields, `hFn`; J7b `co`) and plug each into
   `soundSUV` as it lands (a `dry7` with the delivered fields applied), re-running `pubSatSUV`.

## Session 54 (the coordinator's order: the gS / gB pins at S (from J7c), hcIO's window inputs at S (from J7), the statement check, plug-ins)

Merged `claude/seal-j7b` @ `2061699ea` (contains `claude/seal-j7c` @ `2522c6297`: SWLpA sj7c-g56, SBGd sj7b-g58,
SBOk sj7b-g59) and `claude/seal-j8` @ `9efef2944` (SiteCurJ, SiteInCurJ, SiteInSlotJ). No conflict; no existing Lean file
changed. `claude/seal-j7` had nothing new.

### Gated sred-g108: `RedGs.lean`, `RedD7.lean` (items 1 and 2)
Gate PASSED (2178 source modules; AXIOMS OK 2094 modules / 63587 decls; NONVACUITY OK 1361; out SHA-256 prefix
`97677692d47d07ba`), commit `21e42c015` (`git diff` empty), root import `ebbdeb211` (builds in the next gate).
- RedGs: **`gcS`** (census component := `WdStgJ.wCen JRootT.run`: no range, no heads, cap `0`; the census is charged on
  its own forest by `co`, and `ConstJ.capN .census = 0`, as `WdStgJ.gSJ` at J), **`gSF`** (`SWDry.gSS` at `ApSE2`,
  `nE = nT = NRS`, the three `K_open` domains, PIN `7 69 551 (rsLat laterV2)`, census `gcS`), **`gSF_pins`** (= `hgI`,
  `hgL`, `hgO`, `hgK`), `gSF_cen`, **`gSF_cen_heads`** (census conjuncts of J7c's `hS`/`hSi` hold at once), **`oS`** /
  **`hoffS`** (`rfl`), **`hWrS`** (`BatWR.hWr_WS` at `prMS`, `hkeyS`, `jpS_shape`), `hcardS`, `sxS`, **`gBF Zh sH eI gT`**
  (`BatWX.gBJSS` at the final objects: prover `aProj s0 A`, `xJB`, `rdS`, `RmS`, `msXS`, `hL2S`, `e2S`, IO window
  `BatIo.wIOS … sxS`, window prover `ApSE2`, `fOutT o0`).
- RedD7: **`dry7_badSUV`** = `RedFx.dry6_badSUV` at `gS := gSF`, `gB := gBF … Zh sH eI gT`, the four pins, `o := oS`,
  `hoff`, `hWr := hWrS`, `hw := BatIoF.hw_SE2F` (root start `rfl`), which fixes `sk k = fun _ => sqSk (sxS k)`,
  `εmax k = scEps 1`; **`soundSUV7 : type_of% @dry7_badSUV`**.

### Parameter list of `soundSUV7` (shrunk by 12, plus `gT`)
Public (satisfiable together, `RedFx.pubSatSUV`): `Lq hL20 R hR cfg hp hL64 h64 K U hU hbij hK hdom hWeights hIn hOut
hPV hVV hEF hPv hio d0 hd0 o0 h0 nI hnI`; free: `sJ0 s0 dBase rJ tJ rB tB`; budget `qa h1 hqa A hA0`.
- This lane (open): `Zh sH eI hok`. Plan: `Zh k jo := parseR (WfS … (· + oS k)) jo.1.1`, `sH k := (hdrLen_k − 265·k) +
  (posH + 1)`, `eI k` a bound on `|stpsOps (vSJ pr jo)|` with `eI k ≤ hiSJ k` (O's `hdis`); `hok` by `CBEvR.okrb_of`
  with `BatWR.hokZ_WS` and the header form at `ApSE2`'s block output (`apSE2_run`, `SWPassE.apSE_run`, `outE_js`,
  `BatHd.vOCS_hdr` from `GoodOJ.1`); `hn : posH + 1 ≤ |ownX jo|` and `heI` still to be shown.
- J7: `gT` (its `hcFirst` tower family, `BatHdS.gTSF` at S's per-block constants), `O` (incl. `hcFirst`), `hcR hcT hcA hcP`.
- J7c: `hS hSi hB hBi hBT` (now at `gSF` / `gBF`), `hposN`, `hFn`, `hcLaterF hcMF hcScF hcRelF hcLkF`. J7b: `co`.

### Item 3: statement check (FINDING red-sc1, not a conclusion-carrying premise; for the coordinator)
- Event and extractor match: `soundSUV`'s event is `verify ∧ ¬ JRelX R P True G s (extSU … log s pf)` with `extSU`
  reading only the log, statement and receipt, i.e. `JExtractX.JRunSoundX`'s event at `E := extSU`, `Jrel := True`;
  `JExtractX.knowledgeSound_of_runSoundX` (with `shieldU1_circuitIff`, `FinSUV.suv_opensOut_acc`, `shdU1_blks_length`)
  turns `JRunSoundX` into `Statements.KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) εs`.
- Quantifiers: `soundSUV` is per adversary `A` (with `1 ≤ qa < 2^100`); `KnowledgeSound` needs every `q`, `A`. So every
  remaining parameter must be delivered as a function of `A` (each lane's item stated for every `A`), then a SUV twin of
  `FinalSJ.jDeployedSU_knowledgeSound` (`q = 0` through `qa = 1` and monotone `Bounded`; `q ≥ 2^100` by `jRunSoundX_one`)
  closes it. Not yet written.
- Error: `(52,347,024·q + 7,461,525,368)·2^-128` (`SideFitS3.fixS3_final`) ≤ `q·2^-100 + 2^-95` (fixed `2^-95.20`; at
  `q = 0` via `qa = 1`, `2^-95.19`). It does NOT meet `Statements.εsTarget q = q·2^-100 + 2^-100`; the D111 profile
  `q·2^-100 + 2^-95` exists only inline (FinalSJ's SU wrapper), not as a named εs.
- Top-level declaration the docs expect: `ZK60.ProductionReadyL (classifyModelP R) (classifyArithP R) P leak εc εs εs εzk`
  (as `JDeployedSeal.jDeployed_productionReadyL_sealed`). That seal is at v1 `WireVerifyHEndpointBridge.
  jDeployedShieldProtocol`; `soundSUV` is at `DeployedV2V.jDeployedShieldProtocolSUV`. A SUV seal (completeness,
  binding and zero knowledge at SUV, εs := the D111 profile) is needed.

## Plan for the next session (replaces the session-53 plan)
0. Root import `ebbdeb211` (RedGs, RedD7) builds in the next gate.
1. `hok` at S with `Zh`, `sH`, `eI` pinned (plan above); then `dry8` with them applied.
2. `ksSUV`: the SUV twin of `FinalSJ.jDeployedSU_knowledgeSound` from a for-every-`A` family of `soundSUV7`'s
   conclusion, at εs `q·2^-100 + 2^-95`.
3. Plug the other lanes' deliveries (J7 `gT`/`O`, J7c head facts and window fields, J7b `co`) as they land.

## Session 55 (the coordinator's ruling on FINDING red-sc1: εJ_d111, the KnowledgeSound twin, the SUV seal; Zh sH eI hok)

Merged `claude/seal-j7c` @ `6583da70a` (SWPosF, SWPosS, SWPosD) and `claude/seal-j7` @ `fe82c19b1` (BatXIn). No
conflict; no existing Lean file changed.

### Gated sred-g109: `FinD111.lean`, `RedKs.lean` (ruling items 2 and 1)
PASSED (2184 modules; AXIOMS OK 2100 / 63650; NONVACUITY OK 1367; out SHA-256 prefix `e04d4c33a7cfd84b`), commit
`d3ce75502`, root `9ae8b95c1`.
- `FinD111.εJ_d111 q := q·2^-100 + 2^-95` (`= TwinJT.εJ95`, `rfl`); `d111_bound` (the gated
  `(q·52,347,024 + 7,461,525,368)·2^-128 ≤ εJ_d111 q`, every `q`); `d111_bound_one` (a 0-query prover charged at
  `qa = 1`); the gap `d111_vs_target_gap` (`¬ εJ_d111 0 ≤ εsTarget 0`, recorded as D105's), `target_le_d111`,
  `d111_lt_d105`; `ksSUV_of` (per-adversary bound for `1 ≤ qa < 2^100` ⇒ `KnowledgeSound … SUV εJ_d111`).
  `Statements.εsTarget` untouched.
- `RedKs.ksSUV7`: the twin over `soundSUV7`, every lane item a family `∀ qa A, 1 ≤ qa → qa < 2^100 → A.Bounded qa → _`
  (the item's type read off `soundSUV7` by unification).

### Gated sred-g110: `RedHk.lean`, `RedD8.lean` (Zh sH eI hok; plug-in of J7c's posFn_SD)
PASSED (2186 modules; AXIOMS OK 2102 / 63667; NONVACUITY OK 1369; SHA-256 prefix `18e457390043aa33`), commit
`20a2e55d9`, root `429e7a6df`.
- `ZhS` (whole-step parse of the recorded header at `oS`), `sHS := (hdrLenS k − 265k) + (posH + 1)`,
  `eIS := hdrLenS k + 1389`, `eIS_le : eIS k ≤ hiSJ k` (for J7's hdis), `hokS` (premises `hL20 hL64 hd0 h0` only): the
  header form from `BatHd.vOCS_hdr`, the core's shape from `SBDc.vOCS_rec`, both keyed on GoodOJ's header length
  (a default output has an empty header). `CBEvR.okrb_of` with `BatWR.hokZ_WS`, `zhJ_parse`, `zhJ_len`, `vSJlen_S`.
- `RedD8.soundSUV8` (= soundSUV7 at ZhS sHS eIS hokS, `hposN hFn := SWPosD.posFn_SD … hd0 hBlkS`), `RedD8.ksSUV8`.

### Gated sred-g111: the SUV seal draft `FinSeal.lean` (ruling item 3)
PASSED (2187 modules; AXIOMS OK 2103 / 63674; NONVACUITY OK 1370; SHA-256 prefix `dc31cf0daff571b8`), commit
`deeea975b`, root `ba2d05144`.
`jDeployedSUV_productionReadyL : ProductionReadyL (classifyModelP R) (classifyArithP R) SUV (jPublishedLeak R geom)
εcTarget εJ_d111 εsTarget εzkTarget`, with `completeSUV_of_SV`, `zkSUV_of_S`, `semSUV_of_S` (transfers; ZK and semantic
read only the prover). Parameter needs:
- `complete`: DISCHARGED from J8's `CompleteSVJ.jDeployedSV_completeJ` (in tree) through `completeSUV_of_SV`; it brings
  public `hRValid`, `hPins : JConfigPinsS R cfg` and the privacy lane's `hFresh` (squeeze freshness on v2 sites).
- `binding` (`hbind : Binding … SUV εsTarget`, named parameter): v1's `jDeployed_binding` does NOT transfer. Equal
  provers are irrelevant (Binding reads only `opensIn`/`opensOut`). Output clause: unchanged (`opensUnit`, HidOut
  `Unit`), the v1 proof's second half applies verbatim. Input clause: SUV opens at radius 768 over
  `saltedMerkleEncB` (D109 leaf); needs a salted twin of `RunExtractOpenU.opensU_diff` (`2·768 + n + Q ≤ N` at
  `shdP_cin`) plus `ExecMerkleSalted.SaltedMerkleEnc.merkle_binding`, then `collBound (q + 2(depth+1)) ≤ εsTarget q`
  (as `RunShapeProtocol.classifyUP_binding_target`). Unowned; the binding lane (J9) is the natural owner.
- `zk`/`semantic`: from `W : DeployedV2Witness.JDeployedDagFSSaltWitnessS …` (privacy lane, paused): still needs
  `pOC/hrun/hbd`, `FM/hP`, `D1`, `D2`, `build/hdecomp_some`, `dagSpec` (DeployedV2Witness header).
- `sound`: `RedD8.ks8`, the lanes' ∀-A items (list in the log entry).
- Not yet shown: the public premises of the seal satisfiable together at ONE run (pubSatSUV is at `jZeroRun`,
  `jConfigPinsS_adm` at `admRunS`).

## Plan for the next session (replaces the session-54 plan)
0. Root imports `9ae8b95c1`, `429e7a6df` (and FinSeal's) build in the next gate.
1. Merge J7b (`SBWb`), J7c (`SWBkT`), J8 (Site*Cur) when announced; plug delivered ∀-A items into `ks8`/`sealSUV8`.
2. Public premises of `sealSUV8` satisfiable together at one run (`admRunS` or `jZeroRun`).
3. If unowned after the coordinator's call: the salted radius-768 binding at SUV.
4. FINDING J7c-fn1 (hFn / hBlkS unsatisfiable for an adversary whose binds never reach the anchor): on the ruling,
   re-point RedFin/RedFx/RedD7/RedD8/FinSeal onto J7c's `dry5g_badSUV` / `posFn_SD2` (hFn's type FnS -> FnS2 only).

## Session 56 (the coordinator's order: merge the reviewed deliveries; re-point on J7c-fn1 (a); plug in posFn_closed, hS/hSi, binding, completeness; post the remaining parameters)

Merged (no existing Lean file changed; root-import conflicts kept both sides, no duplicates): `claude/seal-j7c` @
`6e07a1cd1` (SWFnA, SWFnB, SWTlA, SWTlS), `sol/seal-pos` @ `e0107853c` (SolPos*), `sol/seal-coll` @ `589362960`
(SolColl*, SolComp*, with `astra/seal-open` @ `ac72f38fa`, AstOpen*), `astra/seal-bind` @ `10beb7ae5` (AstBindS).
Merge commits `f489bfb5f`, `7f71e9fc3`.

### Gated sred-g112: the merged tree (also builds root `ba2d05144` / FinSeal)
PASSED (2235 source modules; AXIOMS OK 2151 / 64440; NONVACUITY OK 1418; out SHA-256 `138aee2119bedcb7…`) at
`7f71e9fc3`.

### Gated sred-g113: `RedG6.lean`, `RedG9.lean`, `FinSl9.lean` (items 2 and 3)
PASSED (2238 source modules; AXIOMS OK 2154 / 64458; NONVACUITY OK 1421; out SHA-256 `0eb49ea933ff1c6b…`), commit
`b11e62eb3`, root `e061f1432` (root module also built: `lake build ZK60Formal` OK).
- `RedG6.dry6g_badSUV` / `dry7g_badSUV` / `soundSUV7g`: RedFx/RedD7 re-pointed onto `SWFnA.dry5g_badSUV` (hFn at
  `FnS2`; every other argument unchanged).
- `RedG9.hSE` / `hSiE`: hS / hSi of dry5g at `RedGs.gSF` and `vOCSE`, from `SolPosStageS.hS` / `hSi` (every output) and
  `OC.run_bind` (`vOCSE2`'s output is `vOCSE`'s, so this is the fact of `hS_final` / `hSi_final`).
- `RedG9.dry9_badSUV` / `soundSUV9`: dry7g at ZhS sHS eIS hokS, hS := hSE, hSi := hSiE, hposN / hFn :=
  `SolPosFinalS.posFn_closed … hd0` (.1 / .2). `RedG9.ks9` / `ksSUV9`: KnowledgeSound at SUV, εJ_d111.
- `FinSl9.sealSUV9` / `jDeployedSUV_productionReadyL9`: ProductionReadyL at SUV; complete := `FinSeal.completeSUV_of_SV`
  of `SolCompClosedJ.jDeployedSV_complete … hRValid hPins (dom47S hdom)` (direction SV ⇒ SUV: same prover and
  verifier, full opening ⇒ radius-768 opening; hFresh gone); binding := `AstBindS.jDeployedSUV_binding` (hbind gone);
  sound := `RedG9.ks9`; zk / semantic unchanged (privacy lane's `W`).
- Non-vacuity: FinSl9 at `admRunS` (R.Valid, JConfigPinsS, hdom, start length ≠ 47 at the deployed config;
  failure control εJ_d111 2^100 ≥ 1); RedG9: SolPosFinalS's; RedG6: RedGs's.

### Remaining parameters of `ksSUV9` / `sealSUV9`, by owner (each a family over `(qa, A)`)
- window lane (J7): `gT`, `O`, `hcR`, `hcT`, `hcA`, `hcP`;
- census lane (J7b): `co`, `hcLaterF`, `hcMF`, `hcScF`, `hcRelF`, `hcLkF`;
- position lane (Sol): `hB`, `hBi`, `hBT`;
- privacy lane (Neon, seal only): `W` (zk, semantic);
- public: `hdom`, `hWeights`, `hIn`, `hOut`, `hd0`, `hPV`, `hVV`, `hEF`, `hPv`, `hnI`, `h0`, `hio`; seal also `hRValid`,
  `hPins`. Gone since session 55: `hS`, `hSi`, `hBlkS` (hposN / hFn), `hFresh`, `hbind`.

## Plan for the next session (replaces the session-55 plan)
0. Root imports `e061f1432` (RedG6 / RedG9 / FinSl9) build in the next gate (`lake build ZK60Formal` already OK).
1. Plug J7's gT (BatTk family, posted 21:48Z) / O / hcR..hcP, J7b's co and window fields, Sol's hB / hBi / hBT into
   `ks9` / `sealSUV9` as they are reviewed.
2. Public premises of `sealSUV9` satisfiable together at ONE run (`admRunS`: hdom, hRValid, hPins, hd0 at d0F are
   shown; hPV hVV hEF hPv hnI h0 hio still at `jZeroRun` only).

## Session 57 (the coordinator's order: merge J7 / J7b; the J7b-co1 re-point (ruling (a)); ksSUV10 / sealSUV10 with J7's and the position lane's pieces; the remaining parameters by owner; public premises at one run)

Merged (no existing Lean file changed; no root-import conflict, no duplicate lines): `claude/seal-j7` @ `cd0830f71`
(fast-forward; it already contained this lane's `ab46baa6b`, the position lane's reviewed `2f3ff16f2` and `2f37f135f`),
then `claude/seal-j7b` @ `fab0d0c5f` (SBRq, SBHq, SBCq, SBCqS), merge commit `e9ac9267d`. No newer position-lane work
was merged. `lake build ZK60Formal` on the merged tree: OK (5630 jobs; root `e061f1432` included).

### Gated sred-g114: the merged tree, `RedCh.lean`, `RedCh9.lean`, `RedK10.lean`, `FinSl10.lean` (items 1-4)
PASSED (2286 source modules; AXIOMS OK 2202 / 64925; NONVACUITY OK 1469; out SHA-256 `7701f39e64b77e10…`),
commit `7fdc82bf7`, root `ae53c45cb` (root lines built in this gate; `e061f1432` also built here).
- `RedCh.dry2h_badSUV` / `dry3h_badSUV` / `dry5h_badSUV`: twins of `SWDry2.dry2_badSUV`, `SWDry3.dry3_badSUV`,
  `SWFnA.dry5g_badSUV` with the binder `co` replaced by the census TERM `hCen` (`FinSUV.badSUV_leS`'s census slot at
  `XfS … (PreOCS kc)`); every other argument unchanged.
- `RedCh9.dry6h_badSUV`: `RedG6.dry6g_badSUV` over `dry5h`, the census slot at `kc := KcS.kcS ..` SUPPLIED by
  `SBCqS.cenSU_coS_kc Lq hL20 U hbij R cfg hU hL64 hdom hp hK s0 A qa hA0 hqa h1` (premises: chain binders only). The
  `co` binder is gone. `dry7h_badSUV`, `dry9h_badSUV` / `soundSUV9h`, `ks9h` / `ksSUV9h`: RedG6 / RedG9 without `co`.
- `RedK10.hhdB_L`: `(BatGTL.gTL … k .bind).heads () = SolPosBindS.bindHeads Lq cfg sJ0 k` (`rfl`).
- `RedK10.ks10` / `ksSUV10`: `ks9h` at `d0 := SBHs2.d0F b0` (`hd0 := SBHs2.d0F_hd0 b0`), with J7's `BatKs.ksJ7`
  plug-ins (`gT := BatGTL.gTL`, `O := BatOth.J7OthR.toQ … (BatHcO.hcFirst_O …)`, `hcR..hcP := rfl`) and the position
  lane's `hB := SolPosBindParseJ.hB_E … hhdB_L … (d0F_hd0 b0) h0`, `hBi := SolPosBindParseJ.hBi_E … hhdB_L`,
  `hBT := BatGTL.hBT_L` (= `SolLatHeadsS.hBT_E` at gTL). KnowledgeSound at SUV, `εJ_d111`.
- `FinSl10.sealSUV10` / `jDeployedSUV_productionReadyL10`: `FinSl9.sealSUV9` with `sound := RedK10.ks10`.
- `FinSl10.pubSatAdm`: every public premise of `sealSUV10` holds together at ONE run, `Lq = 2^20`, `R := admRunS`,
  `cfg := jDeployedConfigS admRunS`: sizes, hR, hRValid, hWeights, hIn, hOut, hPins, hp, hdom, hPV, hVV, hEF, hPv,
  hio, h0 (every core), hnI, the field (`RedFx.kSatS`). This closes the session-56 item.
- Non-vacuity: FinSl10 at `admRunS` (every public premise; failure control εJ_d111 2^100 ≥ 1); RedK10 / RedCh9:
  RedG9's; RedCh: SWCenZ's.

### Remaining parameters of `ksSUV10` / `sealSUV10`, by owner (each a family over `(qa, A)` with `1 ≤ qa < 2^100`, `A.Bounded qa`)
- window lane (J7): `OR` (`BatOth.J7OthR` at S: hroot, he, hdis, hround, hstab, eFst, eLat, heFst, heLat, bR, hRw,
  hRbud, hTwF, hTwL, hcovL; 15 fields);
- position lane (Sol): `csL`, `skL` (block `.later` windows' state / skeleton), and the five window fields
  `hcLaterF`, `hcMF`, `hcScF`, `hcRelF`, `hcLkF`;
- privacy lane (Neon, seal only): `W` (zk, semantic);
- public (all satisfiable together, `FinSl10.pubSatAdm`): `hdom`, `hWeights`, `hIn`, `hOut`, `hPV`, `hVV`, `hEF`,
  `hPv`, `hnI`, `h0`, `hio`, `hp`, `hR`, `hL20`, `hL64`, `h64`, `hU`, `hbij`, `hK`; seal also `hRValid`, `hPins`. Free
  data: `sJ0`, `b0`, `o0`, `s0`, `nI`, `dBase`, `rJ`, `tJ`, `rB`, `tB`, `geom`.
- Gone this session: `co` (census, via `cenSU_coS_kc`), `gT`, `O` (but `OR`), `hcR..hcP`, `hB`, `hBi`, `hBT`, `hd0`.

## Plan for the next session (replaces the session-56 plan)
1. Plug J7's `OR` (a `J7OthR` constructor at S, incl. `BatRtS.hroot_S`) into `ks10` / `sealSUV10` once gated and
   reviewed.
2. Plug the position lane's `csL` / `skL` and the five window fields once reviewed (only reviewed hashes).
3. Plug the privacy lane's `W` once delivered.

## Session 58 (the coordinator's rulings: J7b-m1 (a) the M side slot; J7b-sH1 (a) per-kind head starts; integration ksSUV11 / sealSUV11)

Merged (no existing Lean file changed; no root-import conflict, no duplicate lines): `claude/seal-j7` @ `8101e6d29`,
then `claude/seal-j7b` @ `83efa0576` (fast-forward; it already contained J7's `8101e6d29`). `lake build ZK60Formal`
on the merged tree: OK (5662 jobs).

### Gated sred-g115: `RedXm.lean`, `RedCm.lean` (ruling (a) on FINDING J7b-m1, both parts)
PASSED (2316 source modules; AXIOMS OK 2232 / 65239; NONVACUITY OK 1499; out SHA-256 `85b6bd87c182ab85…`),
commit `32312211a`, root import `d0206e9ff` (root `ZK60Formal` built after the gate: 5664 jobs, OK).
- `RedXm` (generic): `xMw xM` (the M slot: `xM k` at `(k, .m)`, nothing elsewhere), `XwM X xM w G := X w G ∨ xMw xM w G`,
  `XwM_m` (the slot holds from `xM k`), `sum_XwM_le` (`Σ_{w≠census} Pr[XwM] ≤ Σ_{w≠census} Pr[X] + Σ_k Pr[xM k]`),
  `hSide_XwM`; `J7WinS.withM W xM hSide'` (the window bundle with side family `XwM W.Xw xM` at a new allowance; the five
  side-concluding fields are W's weakened by `Or.inl`); `b4Prv_bounded`; `extTerm_le` (for `2 ≤ n ≤ qa + 1,357,161`,
  `qa < 2^100`: `26·(collBound n + (2n²+2n)/|Dig|) ≤ (qa+1)·2^-128`); `sQ4 := sQ3 + 1`, `sF4 := sF3 + 1`, `allowM`;
  `d111m_units` (`52,347,025`, `7,461,525,369`), `d111m_bound`, `d111m_bound_lit`, `d111m_bound_one`
  (`7,513,872,394 ≤ 2^33`), `ksSUV_ofM` (`FinD111.ksSUV_of` at the new allowance: KnowledgeSound at `εJ_d111`).
- `RedCm` (at S): `hrS`, `xMS b4 k := SBMs.EvXJS cfg.P₀.stageTag Lq 23 h64 (hrS ..) cfg.key cfg.domain hs hL (b4 k.1).A`
  (exactly the antecedent of the J7b lane's `SBMhK.hcM_SE2H` `hXw`, so `hXw := fun k G h => Or.inr h` at `XwM`);
  `xMS_le` (block k's prover `b4SSw .. (aProj s0 A) ..` asks at most `qa + qPreS`, so `Pr[xMS k] ≤ extract_fail_jmS`'s
  term at `q = qa + qPreS`); `hSide_MF` (`Σ_{w≠census} Pr[XwM XwFin xMS w] ≤ sideN·2^-128 + (sQ4·qa + sF4)·2^-128`);
  `toWinM` (`SWDry2.toWinF` through `withM`); `dry2m_badSUV` / `dry3m_badSUV` / `dry5m_badSUV`
  (`RedCh.dry2h/3h/5h` at `toWinM`, the IO field at `XwM`, `FinSUV.badSUV_leS` at `sQ4`, `sF4`; binders unchanged).
- THE NEW EXACT BOUND: per adversary, `Pr[bad] ≤ (qa·52,347,025 + 7,461,525,369)·2^-128 ≤ εJ_d111 qa`
  (was `52,347,024` / `7,461,525,368`); `0`-query provers: `7,513,872,394·2^-128 ≤ 2^-95`. The 26 extraction terms
  total at most `104·T²·2^-256 ≤ (qa+1)·2^-128` with `T = qa + 1,357,161`. NOT FOR VICTOR (εJ_d111 holds; the per-query
  term stays below `q·2^-100`: `52,347,025 ≤ 2^28`).
- Non-vacuity: RedXm (the charge at `qa = 1`, `n = 1,357,162`; the new bound at `q = 1`; failure control at `n = 2^110`);
  RedCm: RedXm's.

### FINDING red-sH2 (ruling (a) on J7b-sH1 is not a re-instantiation): STOPPED item 2
The tower windows of the final family carry the sHS family's LISTING: `BatGT.chsF` (BatGT.lean:217) is
`chsW (wdJT gSF (RedGs.gBF .. (RedHk.sHS cfg sJ0) .. (gTfam .. (OC.ret ()))))`, `BatGT.runS` runs the window pass with
`chsF`, `BatGT.gTFin` (so `BatGTL.gTL`) is `gTfam .. (runS ..)`, and `BatGT.chsW_gTFin` proves the family's listing is
`chsF` only at sHS. Changing M's and Lk's head starts changes their heads (`CBFix.bWd`: `heads := headsRB .. sH ..`,
nonempty exactly when OKRB holds, which at sHM / sHL it does on well-formed outputs), hence `chsW`, hence the run every
window field reads (`evWin` reads `runF .. chs`). So at a per-kind family `gBK` the tower windows `gTL` are no longer the
family's own fixed point: `gTFin`, `runS`, `chsF`, `chsW_gTFin` need twins at the gBK listing, and with them every
fact stated through them: `BatHcO.hcFirst_O` (via `chsW_gTFin`, `BatHdS.hwT_F`/`hwB_F` at `runS`, not checked),
`BatTwF.hTwF_S` (`runS`), `BatGTL.hwL_F`, the position lane's `SolPosRunS.blockHeads` (hardcodes `RedHk.sHS`) under
`SolPosBindParseJ.hB_E`/`hBi_E`, `SolLatHeadsS.hBT_*`, J7b's `SBKl.BlkFactsS` (stated with `chsW WdF` at sHS), plus the
direct twins `BatOkS.hBok_S` (gRunSM_ok takes one sH), `BatDisS.hgr_S`, `BatRwS.hBe_S`, `BatRtS.hroot_S`,
`BatCvF.hcovL_F`, `BatWF.*`. Generic per-window lemmas exist (`wMS_ok/_is`, `wLk_ok/_is`, `BatRwS.ePot_wMS`,
`RwJ.ePot_wLk`, `HpfxJ.headsRB_runG`), so no protocol or constant change is needed; it is a multi-lane twin of the
tower family. Options for the coordinator: (a) twin the tower family at the gBK listing (owners: J7 for BatGT/BatGTL/
BatHdS/BatTwF/BatHcO; the position lane for SolPosRunS/SolPosBindParseJ/SolLatHeadsS with an `sH` parameter; J7b for
BlkFactsS; the reduction lane for gBK, hBok/hdis/hRw/hroot/hcovL twins and the assembly); (b) give the tower kinds
a listing independent of the run-root kinds' heads (a ruling on the family design); (c) reopen J7b-sH1 option (b)
(M's and Lk's windows at IO's item start; changes their covers). Constant unchanged under every option.

### Item 3 (integration ksSUV11 / sealSUV11): NOT BUILT
It depends on item 2: at the sHS family `hcMF` / `hcLkF` are unsatisfiable (J7b-sH1), so a ksSUV11 there would carry an
unsatisfiable binder (audit rule). The pieces are ready to plug once the family is settled: item 1's chain
(`RedCm.dry5m_badSUV`, `RedXm.ksSUV_ofM`), J7's `BatOVF.ksJ7W` field list (OR := `BatOV.J7OthV.toR` with the OV fields),
J7b's `SBKr.csLB`/`skLB`/`hTl_B`, `SBKs.hskL_S`/`hpotL_S`, `SBFfS.hcRel_SE`/`hcSc_SE`, `SBMhK.hcM_SE2H`
(with `hXw := fun k G h => Or.inr h` at `XwM`), `SBLkH.hcLk_SE2H`.

## Plan for the next session (replaces the session-57 plan)
1. On the coordinator's ruling on FINDING red-sH2: build gBK and the reduction lane's twins (hBok_K via the per-window
   lemmas, hdis, hRw, hroot, hcovL, WdK_ok, he/hround/hstab/hℓ), then dry6m/dry7k/dry9k/ks9k over `RedCm.dry5m_badSUV`
   and `RedXm.ksSUV_ofM`.
2. Integration ksSUV11 / sealSUV11 once the tower-family twins (other lanes) are gated.

## Session 59 (the coordinator's rulings on FINDING red-sH2 (a) and J7's classification: items 13 and 11)

Merged: `claude/seal-j7` @ `c24bb142b` (fast-forward; it contains BatGTG, BatHcG, BatTfG, BatRkG, this lane's
`3e43c00c9` and `claude/seal-j7b` @ `e26e500f0`). `lake build ZK60Formal` on the merged tree: OK (5671 jobs).

### Gated sred-g116: `RedGk.lean`, `RedG9k.lean`, `RedK11.lean`, `FinSl11.lean` (items 1-4)
PASSED (2327 source modules; AXIOMS OK 2243 / 65338; NONVACUITY OK 1510; out SHA-256 `474dcc3cc7d1880b…`),
commit `dfc6b54d1`, root import `7875771c7` (root `ZK60Formal` built after the gate: 5675 jobs, OK).
- `RedGk` (generic): `bURB_congr` / `bWRB_congr` (`IsBUWinRB` / `IsBWinRB` at `w` read the family only through `w`'s six
  fields), `bURB_wdB_at` / `bWRB_wdB_at` (block window `(k, j)` of `HdisJ.wdB gS g hi` depends only on `g k j`).
  At S: `sHKS cfg sJ0` (`.m ↦ SBShF.sHM`, `.lk ↦ SBShF.sHL`, else `RedHk.sHS`; `sHKS_io/_m/_lk` by `rfl`);
  `kw_at gB sHK hkw j s (hsj : sHK j = s) gT k : gBF .. ZhS s eIS gT k j = gB gT k j`.
- `RedGk.dry6m_badSUV`: `RedCh9.dry6h_badSUV` over `RedCm.dry5m_badSUV` (M side slot; census by `cenSU_coS_kc`).
- `RedGk.dry7k_badSUV` / `soundSUV7k` (item 1, the dry7g twin, on the final chain): `dry7h` over `dry6m` with
  `gB gT` in place of `gBF .. Zh sH eI gT`; new binders `gB`, `sHK`, `hkw` (BatGTG's form), `hsIO : sHK .io = sHS`;
  `Zh/sH/eI` gone (IO inputs at `ZhS/sHS/eIS`; `hw := bURB_wdB_at .. .io (kw_at ..) (BatIoF.hw_SE2F ..)`).
- `RedGk.hwM_K` / `hwLk_K` (item 3): `SBMhK.hcM_SE2H`'s / `SBLkH.hcLk_SE2H`'s `hw` at `wdB gSF (gB gT) hiSJ`:
  `BatWB.hwM_BJ` at `sH := sHM` / `BatWX.hwLk_BJS` at `sH := sHL`, moved by `bWRB_wdB_at` + `kw_at` (inputs `hsM`,
  `hsL`, `rfl` at `sHKS`); also `hwSc_K` / `hwRel_K` (`BatWX.hwSc_BJS` / `hwRel_BJS` at `sHS`). `hXw` for M needs no
  new declaration: `fun k G h => RedXm.XwM_m _ (RedCm.xMS ..) k G h` (`Or.inr`).
- `RedG9k.dry9k_badSUV` / `ks9k` / `ksSUV9k` (item 2): `dry7k` at `gB := BatGTG.gBK .. (sHKS cfg sJ0)`,
  `hkw := fun _ _ _ => rfl`, `hsIO := rfl`, `hSE/hSiE`, `posFn_closed`, `hokS` (IO at `sHS`); `ks9k` via
  `RedXm.ksSUV_ofM` (εJ_d111). It is the ks9 / ks9h twin the assembly needs; `RedD8.ks8` (the older J7c position route) needs no twin.
- `RedK11.gBKS`, `ks11` / `ksSUV11` (item 4): `ks9k` at `d0 := d0F b0` with `gT := BatHcG.gTLG .. csL skL (gBKS A)`,
  `O := J7OthR.toQ .. (OR ..) .. (BatHcG.hcFirst_OG .. (gBKS A) sHKS rfl h0)`, `hcR..hcP := rfl`,
  `hBT := BatHcG.hBT_LG .. rfl`. `FinSl11.sealSUV11` / `jDeployedSUV_productionReadyL11`: `sealSUV10` with
  `sound := ks11`. Axioms: propext, Classical.choice, Quot.sound only.
- Non-vacuity: RedGk RedCm's (RedXm's); RedG9k / RedK11 RedG9's; FinSl11 FinSl10's (admRunS, control at 2^100).
- No new probability bound; per adversary `(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111 qa` (RedCm). No finding.

### Remaining binders of `sealSUV11` (each lane item a family over `(qa, A)`, `1 ≤ qa < 2^100`, `A.Bounded qa`)
- window lane (J7): `csL`, `skL`, `OR` (to be discharged by J7's ksJ7W twin at ks11: copy twins hTfOk_L / hTbOk_L
  at gTLG, hgb_L / hdis_S, BatRwS fields, BatWF, BatCvF; leaves `hTl`);
- position lane: `hB`, `hBi` at `gBKS A` (blockHeads with an sH argument; requested from Sol);
- census lane (J7b): `hcLaterF` (BlkFactsSR at gTLG); `hcMF`, `hcLkF`, `hcScF`, `hcRelF` (SBMhK / SBLkH /
  SBFfS producers; their `hw` inputs are now `RedGk.hwM_K / hwLk_K / hwSc_K / hwRel_K`, `hXw` by `Or.inr`);
- privacy lane: `W`;
- public (`FinSl10.pubSatAdm`, unchanged): hdom hWeights hIn hOut hPV hVV hEF hPv hnI h0 hio hRValid hPins, sizes,
  hp hU hbij hK hR; free data sJ0 b0 o0 s0 nI dBase rJ tJ rB tB geom. Adversary budget: inside ksSUV_ofM.

## Plan for the next session (replaces the session-58 plan)
1. Assemble `hcMF` and `hcLkF` at ks11's objects: `SBMhK.hcM_SE2H` with `Wd := wdB gSF (gBKS A gT) hiSJ`,
   `chs := chsW Wd`, `st := stT ..`, `hw := RedGk.hwM_K .. rfl`, `Xw := XwM XwFin (xMS .. b4F)`, `hXw := Or.inr`,
   `hmsX := rfl` (msXS), `hr := RedCm.hrS`; drop hcMF's FreshHitQ / NoCollL antecedents. Same for `SBLkH.hcLk_SE2H`
   with `hwLk_K`. Check the run `AsmInst.runP (aProj s0 A) vOCSE2` against `ApSE2` through `apSE2_run`, not `rfl`.
2. Plug J7's ksJ7W twin, the position lane's hB / hBi twins and J7b's hcLaterF / hcScF / hcRelF as they are gated.

## Session 60 (the coordinator's order: merge J7b; `hcMF`, `hcLkF`, `hcScF`, `hcRelF` at `ksJ7WPL`'s objects; `ks12` / `sealSUV12`)

Merged: `claude/seal-j7b` @ `21383b0a7` (fast-forward; it contains `claude/seal-j7` @ `44209289a`). `lake build
ZK60Formal` on the merged tree: OK (5691 jobs).

### Gated sred-g117: `RedK12.lean`, `FinSl12.lean` (items 1-3)
PASSED (2345 source modules; AXIOMS OK 2261 / 65450; NONVACUITY OK 1528; out SHA-256 `32ecb593cb9b81a5…`),
commit `8223e97e2`, root import `f03d2cada` (root `ZK60Formal` built after the gate: 5693 jobs, OK).
- `RedK12.ks12` / `ksSUV12`: `SBKlP.ksJ7WPL` with the four block window fields discharged, for every `(qa, A)`, at
  `ksJ7WPL`'s own objects (window family `wdB gSF (gBKS A gT) hiSJ`, `gT := BatHcG.gTLG .. csLB skLB (gBKS A)`, listing
  `chsW`, forest starts `stT`, final pass `vOCSE2`, window prover `ApSE2`, adversary `aProj s0 A`); `Wd`, `chs`, `sk`,
  `εmax`, `Xw` are left to unification with the field types (no new binder):
  - `hcMF := SBMhK.hcM_SE2H` at S's block instance (`b4SSw .. jcsEv xJB rdS .. RmS msXS ..`), `hr := RedCm.hrS`,
    `hhf := hhf_of_pinS`, `hd0 := SBHs2.d0F_hd0 b0`, `hmsX` by `rfl`, `hw := RedGk.hwM_K (gB := gBKS A) (hkw := rfl)
    (hsM := rfl) (gT := gTLG ..)`, `hXw := RedXm.XwM_m _ (RedCm.xMS .. b4F)` (the field's side family `XwM XwFin xMS`);
  - `hcLkF := SBLkH.hcLk_SE2H` with `hw := RedGk.hwLk_K .. (hsL := rfl)`, `hcard := RedGs.hcardS hK`,
    `hρA := BatRS.jcRJS_hρA .. 7 76 524150 256 le_rfl`, `hVA := BatRS.jcRJS_hVA ..` (`rdS`'s role data);
  - `hcScF := SBFfS.hcSc_SE` at `P := aProj s0 A`, `Ap := ApSE2 ..`, `fk := fOutT o0 ·`, S's window objects, `RedGs.oS`,
    `RedHk.ZhS/sHS/eIS`, `hoff/hWr` (`RedGs`), `hw := RedGk.hwSc_K .. (hsSc := rfl)`, `hrun/hlog := SWIoE.hrun_SE2/
    hlog_SE2` (the window log EXTENDS block `k`'s: a prefix fact), `hok := RedHk.hokS`, `hlin := SBPo3.hlinS`, `hio`;
  - `hcRelF := SBFfS.hcRel_SE` likewise with `hw := RedGk.hwRel_K .. (hsRel := rfl)`, `hrun/hlog :=
    SBMfS.hrunM_SE2/hlogM_SE2` (prefix), `hok := RedHk.hokS`, `hρA/hVA`, `hlin`.
  The fields' `¬ FreshHitQ` / `NoCollL` antecedents are not used by any of the four producers (each concludes from
  `RunAcc` and the block event), so they are ignored, not carried as binders. The window prover: every producer is
  stated at `OpnOutE2.ApSE2`, a reducible `abbrev` for `runP (aProj s0 A) (vOCSE2 ..)` with exactly the field's
  arguments, so the field's `AsmInst.runP (aProj s0 A) vOCSE2` is that term itself (no comparison of two different
  computations, no `rfl` across runs; `apSE2_run` was not needed). Elaboration: 3 s, 4.3 GiB.
- `FinSl12.sealSUV12` / `jDeployedSUV_productionReadyL12`: `sealSUV11`'s shape with `sound := RedK12.ks12`.
  Axioms: propext, Classical.choice, Quot.sound only.
- Non-vacuity: RedK12 SBKlP's (SBKr's); FinSl12 FinSl10's (admRunS, control at 2^100).
- No new probability bound. No finding.

### The binder list of `sealSUV12` (exact, from the elaborated type), by owner
`Hdr PB Θ Lq hL20 R cfg hp K [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] hL64 h64 U hU hbij hK sJ0 b0 o0 s0
nI hR geom hdom hWeights hIn hOut dBase rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio hF hRValid hPins W`.
- census lane (J7b): `hF : ∀ qa A, 1 ≤ qa → qa < 2^100 → A.Bounded qa → ∀ k, SBKlP.BlkFactsSG .. (SBKr.xFB cfg)
  (SBKr.J0B ..) .. (SBKr.tsLB ..) (RedK11.gBKS .. A) k` (the only remaining proof input of the soundness part);
- privacy lane: `W : JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB`;
- public (jointly satisfiable at one run by `FinSl10.pubSatAdm`, which covers `hRValid` and `hPins`): the sizes
  `hL20 hL64 h64`, `hR hRValid hWeights hIn hOut hPins hp hdom hPV hVV hEF hPv hio h0 hnI`, the field `K U hU hbij hK`;
  free data `Hdr PB Θ cfg sJ0 b0 o0 s0 nI geom dBase rJ tJ rB tB`.
- Gone since `sealSUV11`: `csL skL OR hB hBi hcLaterF` (the window lane and the census lane, through `ksJ7WPL`) and
  `hcMF hcScF hcRelF hcLkF` (this session).
- The bound is unchanged: the type is `ProductionReadyL .. εcTarget εJ_d111 εsTarget εzkTarget`, soundness through
  `RedXm.ksSUV_ofM`; per adversary `(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111 qa` (`RedCm`), NOT FOR VICTOR.

## Plan for the next session (replaces the session-59 plan)
1. When the census lane gates the provider `hF` (`∀ qa A .. k, SBKlP.BlkFactsSG .. (gBKS A) k`), plug it into
   `FinSl12.sealSUV12` in a new file (`FinSl13`), leaving only the public premises and `W`; check the provider's own
   premises at the final instance (prefix facts, every adversary) before plugging.
2. With the privacy lane's `W` construction, close the seal at `FinSl10.pubSatAdm`'s run.
