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


## Plan for the next session

1. Adaptive lift, step 1: `AdaptRelJ.lean` (`jrun_rel_inst5H4L_A`), then `AdaptRunJ.lean`.
2. Check `bVJ ... (pubAt s)` is statement-free; define `JDeployedRelParamsA`.
3. When the export lands: `JDeployedConstsJ.lean`, its generator and checker, and the fully pinned config.
