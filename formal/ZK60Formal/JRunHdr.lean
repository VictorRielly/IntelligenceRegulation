/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 3, part 1: **`HdrOK` in W16R2's `RtRun` pattern for J's run
order**: J's run transcript at block `k` is `runOps` of the run's operations before block `k`, in the Rust's order,
from the fresh keyed transcript, with a FIXED count; so a block prover that replays those operations meets
`HdrOK` (`JRunBridge.lean`), and `jrun_knowledge_hdr`'s `hHdr` reduces to the replay.

Read 2026-12-02 at head d2b1a6ce4 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/token_io/classify_joint_run.rs:16-108`: the order. `st.transcript()` and `binding = tr.state()` come from the
  common entry (`classify_run.rs:942-943`); segment 0 is decoded at `position_tag(tr)` (`:35-41`); `VerifierRun::begin`
  (`:42`) runs `bind_root` (`pb/joint_boundary.rs:146-169`: TWO absorbs, `joint-boundary-statement` = blake3 of the
  configuration with the context (the binding digest) and the scale, then `joint-boundary-root` = J's root) BEFORE
  IN-C (`:43-56`); each block: the frame decoded at `position_tag(tr)` (`:66`), `pb-run-stage` (`k + 1`) and
  `pb-run-block` (`block_digests[k]`) (`:67-68`), `verify_core_joint` (`:70-78`), the trailer (`:79`);
* `pb/protocol.rs:4474-4565` (via J6's `jBlockVerify`): `absorb_source(A)`, `M`, `β`, `γ`, `α`, `absorb_source(H)`,
  the slot loop, `mask_verify_tagged`, the tower;
* `wide/row_fold/native/source.rs:250-271` (`bind_with_zero_policy` on the CLONE: the two roots, the two value lists,
  one draw per value; the anchor is a separate transcript), `wide/row_fold/native/tower.rs:879-901`
  (`verify_attached_with`: the rungs on the child; `absorb_terminal(&mut trial, &terminal)` absorbs the child's
  terminal state and draw counter; `*outer = trial`).

**The J7 kill line** (block `k`'s prover sees something the run's transcript does not fix before block `k`; an absorb
out of order) is NOT met: every step before block `k` moves the run transcript by absorbs and squeezes in the order
above (`jst_ops`), and the only data that are not read off the statement or the segments are values the transcript
itself fixes earlier (the binding digest, the claim values of the earlier blocks' slot loops, and the earlier towers'
terminal states, functions of the transcript at their bind and of the received bytes).

**What is proved.**
* `jDrawFields_ops`, `jBindBlock_ops`, `jTowerVerify_ops`: J5's block tower moves the run transcript by
  `jTowerOps`: the bind's four absorbs, one squeeze per value, and the two terminal absorbs of the child's terminal
  (`jTowerTerm`, the rungs' output).
* **`blockRun_ops`**: an accepted block stage of the instance (`BlockRun`, `jBlockSteps`, `jBlockTower`, `M` W16R2's
  `maskField`) moves the run transcript, after the `pb-run-*` absorbs, by `jBlkOps`: J's sixteen root operations,
  the slots (`fullOps`), `M`'s `2S + 69` (`mStps`), the tower.
* `blockRun_ops_length` (`jBlkLen`): with the frame decoder's shape and the slots' private-table counts, that count is
  FIXED: `16 + defOff + (2S + 69) + (#A + (#H + 1) + 6)`.
* `JRt`: J's run schedule, W16R2's `RtRun` for J: the run header's operations (`st.transcript()`), `bind_root`'s two
  absorbs on the binding digest, IN-C's operations read off its segment (with a fixed count, each within `L`), the
  `pb-run-*` absorbs, each a contract on J1's abstract component.
* **`jst_ops`** (THE RUN'S TRANSCRIPT AT BLOCK `k`): on every trace of an accepted run, the transcript entering block
  `k` is `runOps` from the fresh keyed transcript of `JRt.preOps k`: the header, `bind_root`'s two absorbs (J's root
  bound in segment 0, before IN-C), IN-C's operations, and for each earlier block its `pb-run-*` absorbs and
  `jBlkOps`; `jpre_length` gives its fixed count (`JRt.hdrLen`), `jpre_fit` its fit.
* `Replays`, **`jhdrOK_of_replays`**: a block prover whose output is the run's operations before block `k` with the
  `pb-run-*` absorbs, and the frame the run decoded, meets `HdrOK` at the fixed header length `JRt.hdrLen (jBlkLen …) k`.
* `jOpsOC`, `jOpsOC_run`, `jOpsOC_bounded`: replaying a list of operations by queries is an oracle computation of
  `|ops|` queries whose run is `runOps` under `liftH`.
* **`jrun_knowledge_rt`**: `jrun_knowledge_hdr` with `hHdr` replaced by the schedule (`JRt`), the decoder's shape,
  the private-table counts, `M`'s field, the fit, and the replay.

**What remains explicit** (each named in `jrun_knowledge_rt`):
* `hRp` (`Replays`): block `k`'s prover outputs the run's prefix. Building it as a BOUNDED oracle computation from the
  run prover means writing J's verifier up to block `k` as an oracle computation: `jOpsOC` replays the operations
  once their data are known; the data the replay must compute by queries are the binding digest (`jOpsOC` of the
  header), `bind_root`'s statement digest (`stmtD`), the block digests (`bdig`), the earlier blocks' claim values
  (their slot loops) and their towers' terminals (their child transcripts, through the first rung, D89).
* the contracts of J1's abstract run components (`JRt`: `hstart`, `hbind`, `hin`, `hstage`), the frame decoder's shape
  (`hdecS`), the private-table counts (`hdefA`, `hdefH`), `M`'s field (`hPm`), the blocks' fit (`hfitB`): facts of
  the instance, as W16R2's `RtRun` takes `hstart`, `hhdr` and the parts' contracts.
* everything `jrun_knowledge_hdr` leaves: `hcsIO` (D89), the stage terms `hIn`/`hOut`, the first rung, the later
  rungs' Fiat–Shamir lift, the 97-bit budget.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunBridge
import ZK60Formal.JBlockFS
import ZK60Formal.ProtocolClassify
import ZK60Formal.LinkW16MaskChain
import ZK60Formal.BlockInstRead
import ZK60Formal.RelW16Define

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The block tower's operations on the run transcript -/

section Tower

variable (H : HIn → Dig)

/-- **The block tower's operations on the run transcript** (`source.rs:254-259`, `tower.rs:892-901`): the bind's four
absorbs on the clone, one draw per value, then the child terminal's state and draw counter. -/
def jTowerOps (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) : List Op :=
  [.absorb (ascii "b6b-source-bat-a-root") aRoot.toList, .absorb (ascii "b6b-source-bat-h-root") hRoot.toList,
    .absorb (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes)]
  ++ List.replicate (va.length + vh.length) Op.squeeze
  ++ [.absorb (ascii "b6b-checked-tower-terminal") term.state.toList,
    .absorb (ascii "b6b-checked-tower-draws") (le64 term.counter)]

theorem jTowerOps_length (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) :
    (jTowerOps aRoot hRoot va vh term).length = va.length + vh.length + 6 := by
  simp only [jTowerOps, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- `n` draws are `n` squeezes. -/
theorem jDrawFields_ops : ∀ (n : ℕ) (t : Tr) (z : Bool) (ws : List Fp2) (t' : Tr),
    ZK60.B6b.TowerExec.drawFields H t n z = some (ws, t') → t' = runOps H t (List.replicate n Op.squeeze)
  | 0, t, z, ws, t', h => by
    simp only [ZK60.B6b.TowerExec.drawFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | n + 1, t, z, ws, t', h => by
    cases hdf : ZK60.B6b.TowerExec.drawField H t z with
    | none => simp [ZK60.B6b.TowerExec.drawFields, hdf] at h
    | some r =>
      obtain ⟨w, t1⟩ := r
      have ht1 : t1 = (t.squeeze H).2 := by
        have h2 : t.challengeFp2 H = (w, t1) := by
          simp only [ZK60.B6b.TowerExec.drawField] at hdf
          split at hdf
          · cases hdf
          · exact Option.some.inj hdf
        exact (congrArg Prod.snd h2).symm
      simp only [ZK60.B6b.TowerExec.drawFields, hdf] at h
      obtain ⟨⟨ws', t''⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      rw [List.replicate_succ, runOps, ← ht1]
      exact jDrawFields_ops n t1 z ws' t'' h1

/-- **The block bind moves the clone by its four absorbs and one squeeze per value** (`source.rs:254-259`). -/
theorem jBindBlock_ops (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) (trial : Tr)
    (parent : Dig) (ws : List Fp2)
    (h : ZK60.B6b.TowerExec.bindBlock H kOpen outer aRoot hRoot va vh z = some (trial, parent, ws)) :
    trial = runOps H outer
      ([.absorb (ascii "b6b-source-bat-a-root") aRoot.toList, .absorb (ascii "b6b-source-bat-h-root") hRoot.toList,
        .absorb (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes),
        .absorb (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes)]
      ++ List.replicate (va.length + vh.length) Op.squeeze) := by
  cases hk : outer.key with
  | none => simp [ZK60.B6b.TowerExec.bindBlock, hk] at h
  | some key =>
    cases hd : ZK60.B6b.TowerExec.drawFields H ((((outer.absorb H (ascii "b6b-source-bat-a-root") aRoot.toList).absorb
        H (ascii "b6b-source-bat-h-root") hRoot.toList).absorbFp2 H (ascii "b6b-source-bat-a-values") va).absorbFp2 H
        (ascii "b6b-source-bat-h-values") vh) (va.length + vh.length) z with
    | none => simp [ZK60.B6b.TowerExec.bindBlock, hk, hd] at h
    | some p =>
      obtain ⟨ws', t5⟩ := p
      simp only [ZK60.B6b.TowerExec.bindBlock, hk, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      rw [jDrawFields_ops H _ _ _ ws' t5 hd, runOps_append]
      rfl

/-- **The tower's terminal** (J5's `towerVerify` up to the rungs): the child transcript the parent absorbs. -/
def jTowerTerm {FP : Type} (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) : Option Tr := do
  let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower cfg.later (first.decode aRoot hRoot) bytes
  let (_, parent, ws) ← ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero
  let b2 ← first.replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws aRoot hRoot fp
  ZK60.B6b.TowerExec.laterChain H tags cfg.nttLog cfg.later (first.w2Root fp) b2 tail

/-- **J5's block tower moves the run transcript by `jTowerOps`** of its terminal (`tower.rs:886-901`). -/
theorem jTowerVerify_ops {FP : Type} (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (t' : Tr)
    (h : ZK60.B6b.TowerExec.towerVerify H tags cfg first outer aRoot hRoot va vh bytes = some t') :
    ∃ term, jTowerTerm H tags cfg first outer aRoot hRoot va vh bytes = some term
      ∧ t' = runOps H outer (jTowerOps aRoot hRoot va vh term) := by
  cases hd : ZK60.B6b.TowerExec.decodeTower cfg.later (first.decode aRoot hRoot) bytes with
  | none => simp [ZK60.B6b.TowerExec.towerVerify, hd] at h
  | some d =>
    obtain ⟨fp, tail⟩ := d
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero with
    | none => simp [ZK60.B6b.TowerExec.towerVerify, hd, hb] at h
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      cases hr : first.replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws aRoot hRoot fp with
      | none => simp [ZK60.B6b.TowerExec.towerVerify, hd, hb, hr] at h
      | some b2 =>
        cases hl : ZK60.B6b.TowerExec.laterChain H tags cfg.nttLog cfg.later (first.w2Root fp) b2 tail with
        | none => simp [ZK60.B6b.TowerExec.towerVerify, hd, hb, hr, hl] at h
        | some term =>
          simp only [ZK60.B6b.TowerExec.towerVerify, hd, hb, hr, hl, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          refine ⟨term, by simp [jTowerTerm, hd, hb, hr, hl], ?_⟩
          rw [← h, jBindBlock_ops H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero trial parent ws hb, jTowerOps]
          simp only [runOps_append]
          rfl

end Tower

/-! ## 2. One accepted block stage moves the run transcript by `jBlkOps` -/

section Blk

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **Block `k`'s operations on the run transcript** after its `pb-run-*` absorbs: J's sixteen root operations, the
slots, `M`'s steps (`S = mS k` masks), the tower (its claim values as the block's source claims carry them, its
terminal `jTowerTerm`). -/
def jBlkOps (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mS : ℕ → ℕ) {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes}
    {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') : List Op :=
  jRootOps (J k).srcA (J k).srcH Bk.fr.1 ++ fullOps (J k).P 0 Bk.fr.1.slots
    ++ Link.stpsOps (Link.mStps (mS k) Bk.fr.1.maskOpen)
    ++ jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
      ((jTowerTerm H tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD
        Bk.tM)

/-- The accepted slot loop of a block stage, as W16R2's. -/
theorem blockRun_slots (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') :
    Bk.tH = runOps H (R.absorbStage k tr) (jRootOps (J k).srcA (J k).srcH Bk.fr.1)
      ∧ ∃ rs accW, slotsLoop H (J k).P Bk.ch.1 Bk.ch.2.1 Bk.ch.2.2 [] 0 Bk.fr.1.slots {} Bk.tH = .ok (rs, accW, Bk.tS)
        ∧ Bk.acc.claims.a = accW.claims.a ∧ Bk.acc.claims.h = accW.claims.h := by
  have hA : Bk.tA = absorbSource H (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA := by
    have h1 : some (absorbSource H (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA) = some Bk.tA := Bk.hA
    exact (Option.some.inj h1).symm
  have hbga : jBga H (J k) Bk.fr.1 (R.absorbStage k tr) = (Bk.ch, Bk.tC) := by
    have hch := Bk.hch
    rw [hA] at hch
    exact congrArg Prod.swap hch
  have hH : Bk.tH = jHdr H (J k) Bk.fr.1 (R.absorbStage k tr) := by
    have h1 : some (absorbSource H Bk.tC labH Bk.fr.1.hRoot (J k).srcH) = some Bk.tH := Bk.hH
    unfold jHdr
    rw [hbga]
    exact (Option.some.inj h1).symm
  refine ⟨by rw [hH, jHdr_eq], ?_⟩
  have hsl := Bk.hslots
  simp only [jBlockSteps] at hsl
  obtain ⟨rs, hloop⟩ : ∃ rs, jSlotsLoop H (J k).P k Bk.ch.1 Bk.ch.2.1 Bk.ch.2.2 [] 0 Bk.fr.1.slots {} [] Bk.tH
      = .ok (rs, Bk.acc, Bk.recs, Bk.tS) := by
    split at hsl
    · rename_i rs acc ios t' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hsl
      obtain ⟨rfl, rfl, rfl⟩ := hsl
      exact ⟨rs, heq⟩
    · cases hsl
  obtain ⟨accW, hW, -, ha, hh⟩ := jSlotsLoop_sim H (J k).P k _ _ _ Bk.fr.1.slots [] 0 {} {} [] Bk.tH rs Bk.acc
    Bk.recs Bk.tS hloop rfl rfl rfl
  exact ⟨rs, accW, hW, ha, hh⟩

/-- `M`'s steps are `2S + 69` operations. -/
theorem jMOps_length (S : ℕ) (mo : Block.MaskOpening) : (Link.stpsOps (Link.mStps S mo)).length = 2 * S + 69 := by
  simp [Link.mStps, Link.mPre, Link.stpsOps, Link.Stp.ops]

theorem jSplitLast_append {α : Type} (l : List α) (x : α) : splitLast (l ++ [x]) = some (l, x) := by
  simp [splitLast]

/-- The source claims a block stage hands its tower: the A values, the H values and the balance's zero. -/
theorem blockRun_sc (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') :
    Bk.sc.2.1 = Bk.acc.claims.a.map Block.ZClaim.value ∧ Bk.sc.2.2 = Bk.acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] := by
  have hsc := Bk.hsc
  simp only [jBlockSteps, jSourceClaims, jSplitLast_append, Option.bind_eq_bind, Option.bind_some] at hsc
  by_cases hbal : balanceOk (J k).P.logupSumClaim = true
  · cases hev : (J k).srcEval Bk.acc.claims.a Bk.acc.claims.h (J k).P.logupSumClaim with
    | none => simp [hbal, hev] at hsc
    | some sc0 =>
      simp only [hbal, hev, guard_true, Option.bind_some, Option.pure_def, Option.some.injEq] at hsc
      rw [← hsc]
      exact ⟨rfl, rfl⟩
  · simp [hbal] at hsc

/-- **An accepted block stage moves the run transcript by `jBlkOps`** after its `pb-run-*` absorbs (`M` W16R2's
`maskField`; every slot of degree at least one). -/
theorem blockRun_ops (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c')
    (hd : ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J k).P i).2.2) :
    tr' = runOps H (R.absorbStage k tr) (jBlkOps H J tags cfg first mS Bk) := by
  obtain ⟨hH, rs, accW, hW, -, -⟩ := blockRun_slots H J tags cfg first R segs binding k tr c tr' c' Bk
  -- the slots
  have hS : Bk.tS = runOps H Bk.tH (fullOps (J k).P 0 Bk.fr.1.slots) :=
    Link.slotsLoop_tr H (J k).P _ _ _ Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS
      (fun i hi => by rw [Nat.zero_add]; exact hd i hi) hW
  -- `M`
  have hm := Bk.hmask
  simp only [jBlockSteps] at hm
  have hcnt : (Bk.acc.fs ++ Bk.acc.hostFs).length = (J k).P.nFunctionals := by
    by_contra hn
    rw [List.length_append] at hn
    simp [hn] at hm
  simp only [hcnt, ↓reduceIte] at hm
  have hmv := except_toOption_some hm
  rw [hPm k] at hmv
  obtain ⟨th, rs', idx, hmt⟩ := maskField_transcript (mtag k) (mS k) H _ _ _ _ _ hmv
  have hM : Bk.tM = runOps H Bk.tS (Link.stpsOps (Link.mStps (mS k) Bk.fr.1.maskOpen)) :=
    (Link.maskTranscript_runOps H (mS k) Bk.fr.1.maskOpen _ th rs' idx Bk.tM hmt).2.2.2.1
  -- the tower
  have htw : ZK60.B6b.TowerExec.towerVerify H tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
      Bk.sc.2.2 Bk.proof = some tr' := by
    rw [← jBlockTower_verify H tags cfg first]
    exact Bk.htower
  obtain ⟨term, hterm, hT⟩ := jTowerVerify_ops H tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
    Bk.sc.2.2 Bk.proof tr' htw
  refine hT.trans ?_
  rw [hM, hS, hH, jBlkOps, hterm, Option.getD_some]
  simp only [runOps_append]

/-- **Block `k`'s operation count**: J's sixteen root operations, `defOff` for the slots, `M`'s `2S + 69`, the tower's
`#A + (#H + 1) + 6`. -/
def jBlkLen (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  16 + defOff (J k).P 0 (J k).P.geom.slots.length + (2 * mS k + 69)
    + (sumFrom (cntA k) 0 (J k).P.geom.slots.length + (sumFrom (cntH k) 0 (J k).P.geom.slots.length + 1) + 6)

/-- **The count of a block stage's operations is fixed**: with the frame decoder's shape (the slots and their round
counts are the geometry's) and the private-table counts of every slot's definition (`cntA k s` in `A`, `cntH k s` in
`H`), `jBlkOps` has `jBlkLen k` operations. -/
theorem blockRun_ops_length (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c')
    (hsl : Bk.fr.1.slots.length = (J k).P.geom.slots.length)
    (hrd : ∀ i sp, Bk.fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1) :
    (jBlkOps H J tags cfg first mS Bk).length = jBlkLen J mS cntA cntH k := by
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slots H J tags cfg first R segs binding k tr c tr' c' Bk
  obtain ⟨hva, hvh⟩ := blockRun_sc H J tags cfg first R segs binding k tr c tr' c' Bk
  have hca := slotsLoop_claims H (J k).P _ _ _ .a (cntA k) (hdefA k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  have hch := slotsLoop_claims H (J k).P _ _ _ .h (cntH k) (hdefH k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hfo : (fullOps (J k).P 0 Bk.fr.1.slots).length = defOff (J k).P 0 Bk.fr.1.slots.length :=
    ZK60.Exec.Block.fullOps_length (J k).P 0 Bk.fr.1.slots (fun i sp hsp => by rw [Nat.zero_add]; exact hrd i sp hsp)
  have h16 : (jRootOps (J k).srcA (J k).srcH Bk.fr.1).length = 16 := rfl
  rw [jBlkOps, List.length_append, List.length_append, List.length_append, h16, hfo, jMOps_length,
    jTowerOps_length, hva, hvh, List.length_map, List.length_append, List.length_map, List.length_singleton, ha, hh,
    hca, hch, hsl, jBlkLen]
  simp

end Blk

/-! ## 3. J's run schedule, and the run's transcript at block `k` -/

section Sched

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The `pb-run-*` absorbs of block `k`** (`classify_joint_run.rs:67-68`): the stage index `k + 1`, the block's
digest. -/
def jStageOps (k : ℕ) (d : Dig) : List Op :=
  [.absorb ZK60.ProtocolClassify.labRunStage (le64 (UInt64.ofNat (k + 1))),
    .absorb ZK60.ProtocolClassify.labRunBlock d.toList]

/-- `b"joint-boundary-statement"`. -/
def labJStmt : List UInt8 :=
  [106, 111, 105, 110, 116, 45, 98, 111, 117, 110, 100, 97, 114, 121, 45, 115, 116, 97, 116, 101, 109, 101, 110, 116]

/-- `b"joint-boundary-root"`. -/
def labJRoot : List UInt8 := [106, 111, 105, 110, 116, 45, 98, 111, 117, 110, 100, 97, 114, 121, 45, 114, 111, 111, 116]

/-- **`bind_root`'s two absorbs** (`joint_boundary.rs:166-167`): the statement digest (blake3 of the configuration
with the context and the scale), then J's root. -/
def jBindOps (sd root : Dig) : List Op :=
  [.absorb labJStmt sd.toList, .absorb labJRoot root.toList]

/-- **J's run schedule** (W16R2's `RtRun` for J's run order), as contracts on J1's abstract run components at every
oracle `G`: the run header's operations `hdr` (`st.transcript()` is `runOps` of them from the fresh keyed transcript,
each within `L`); `bind_root`'s two absorbs on the binding digest (`stmtD G b`: the statement digest of context `b`);
IN-C's operations read off its decoded segment, with a fixed count `inLen`, each within `L`, whenever IN-C accepts
(IN-C's transcript contract, W16R2's form); the `pb-run-*` absorbs with the block digests `bdig G k`. -/
structure JRt (key : Option Dig) (domain : List UInt8) (L : ℕ)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) where
  hdr : List Op
  hstart : ∀ (G : QB L → Dig) (tr0 : Tr), (E G).transcript = some tr0 →
    tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr
  hhdrFit : ∀ op ∈ hdr, op.len ≤ L
  stmtD : (QB L → Dig) → Dig → Dig
  hbind : ∀ (G : QB L → Dig) (b root : Dig) (t : Tr), (R G).bindRoot b root t = runOps (liftH G) t (jBindOps (stmtD G b) root)
  inOps : InSeg → List Op
  inLen : ℕ
  hin : ∀ (G : QB L → Dig) (seg : InSeg) (t t' : Tr) (recs : List (Lane × TermClaim)) (pend : List Block.ZClaim)
    (br : Option Dig), (I G).inC seg t = some (t', recs, pend, br) →
      t' = runOps (liftH G) t (inOps seg) ∧ (inOps seg).length = inLen ∧ ∀ op ∈ inOps seg, op.len ≤ L
  bdig : (QB L → Dig) → ℕ → Dig
  hstage : ∀ (G : QB L → Dig) (k : ℕ) (t : Tr), (R G).absorbStage k t = runOps (liftH G) t (jStageOps k (bdig G k))

variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **The run's operations before block `k`**, read off a trace: the header, `bind_root`'s two absorbs (on the binding
digest `state tr0` and J's root from segment 0), IN-C's operations, then for each earlier block its `pb-run-*`
absorbs and `jBlkOps`. -/
def JRt.preOps (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) : List Op :=
  Rt.hdr ++ jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root ++ Rt.inOps T.inSeg
    ++ (List.range k).flatMap fun j =>
      if hj : j < ZK60.J.blocks then jStageOps j (Rt.bdig G j) ++ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj)
      else []

theorem JRt.preOps_succ (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    Rt.preOps mS T (k + 1)
      = Rt.preOps mS T k ++ (jStageOps k (Rt.bdig G k) ++ jBlkOps (liftH G) J tags cfg first mS (T.blk k hk)) := by
  simp only [JRt.preOps, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk, ↓reduceDIte,
    List.append_assoc]

/-- **THE RUN'S TRANSCRIPT AT BLOCK `k`** (W16R2's `RtRun.accept_part` for J's order). On every trace of an accepted
run, the transcript entering block `k` (`k ≤ 26`) is `runOps` of the run's operations before block `k` from the fresh
keyed transcript. -/
theorem jst_ops (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    ∀ k, k ≤ ZK60.J.blocks →
      (T.st k).1 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T k)
  | 0, _ => by
    obtain ⟨e1, -, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
    rw [T.hst0]
    show T.tr1 = _
    rw [e1, Rt.hbind]
    simp only [JRt.preOps, List.range_zero, List.flatMap_nil, List.append_nil, runOps_append]
    rw [← Rt.hstart G T.tr0 T.htr0]
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jst_ops Rt mtag mS hPm hgeom hdecS T k (Nat.le_of_lt hk')
    have hsl := (hdecS G k _ _ _ _ _ (T.blk k hk').hdec).1
    have hb := blockRun_ops (liftH G) J tags cfg first mtag mS hPm (R G) (segs G) _ k _ _ _ _ (T.blk k hk')
      (fun i hi => hgeom k i (by rw [← hsl]; exact hi))
    have e2 : (T.st (k + 1)).1 = runOps (liftH G) (runOps (liftH G) (T.st k).1 (jStageOps k (Rt.bdig G k)))
        (jBlkOps (liftH G) J tags cfg first mS (T.blk k hk')) := by
      exact hb.trans (by rw [Rt.hstage])
    rw [e2, Rt.preOps_succ mS T k hk', runOps_append, runOps_append, ← ih]

/-- The count of the run's operations before the `pb-run-*` absorbs of block `k`, block by block. -/
def jBlksLen (bl : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => jBlksLen bl k + (2 + bl k)

/-- **The header length of block `k`'s prover**: the run header, `bind_root`'s two, IN-C's, the earlier blocks', block
`k`'s `pb-run-*` two. -/
def JRt.hdrLen (Rt : JRt key domain L E R I) (bl : ℕ → ℕ) (k : ℕ) : ℕ :=
  Rt.hdr.length + 2 + Rt.inLen + jBlksLen bl k + 2

/-- **The run's operations before block `k` have a FIXED count** (the count does not depend on the oracle or on the
run): with the decoder's shape and the private-table counts, `jBlksLen (jBlkLen …) k` after IN-C. -/
theorem jpre_length (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    ∀ k, k ≤ ZK60.J.blocks →
      (Rt.preOps mS T k).length = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) k
  | 0, _ => by
    obtain ⟨-, hl, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
    simp [JRt.preOps, jBindOps, hl, jBlksLen]
    omega
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jpre_length Rt mS cntA cntH hdefA hdefH hdecS T k (Nat.le_of_lt hk')
    obtain ⟨hsl, hrd⟩ := hdecS G k _ _ _ _ _ (T.blk k hk').hdec
    have hb := blockRun_ops_length (liftH G) J tags cfg first mS cntA cntH hdefA hdefH (R G) (segs G) _ k _ _ _ _
      (T.blk k hk') hsl hrd
    rw [Rt.preOps_succ mS T k hk', List.length_append, ih, List.length_append, hb, jBlksLen]
    simp only [jStageOps, List.length_cons, List.length_nil]
    omega

/-- **The run's operations before block `k` fit `L`** (the header's and IN-C's by `JRt`, `bind_root`'s and the
`pb-run-*` absorbs at `L ≥ 104`, each earlier block's by `hfitB`). -/
theorem jpre_fit (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hL : 104 ≤ L)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (k : ℕ) : ∀ op ∈ Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k), op.len ≤ L := by
  obtain ⟨-, -, hinF⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hst : ∀ j d, ∀ op ∈ jStageOps j d, op.len ≤ L := by
    intro j d op hop
    simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl
    · simp only [Op.len, length_le64, ZK60.ProtocolClassify.labRunStage, List.length_cons, List.length_nil]
      omega
    · simp only [Op.len, List.Vector.toList_length, ZK60.ProtocolClassify.labRunBlock, List.length_cons,
        List.length_nil]
      omega
  intro op hop
  simp only [JRt.preOps, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with (((h1 | h2) | h3) | ⟨j, -, hj⟩) | h5
  · exact Rt.hhdrFit op h1
  · simp only [jBindOps, List.mem_cons, List.mem_nil_iff, or_false] at h2
    rcases h2 with rfl | rfl
    · simp only [Op.len, List.Vector.toList_length, labJStmt, List.length_cons, List.length_nil]
      omega
    · simp only [Op.len, List.Vector.toList_length, labJRoot, List.length_cons, List.length_nil]
      omega
  · exact hinF op h3
  · split_ifs at hj with hjb
    · rcases List.mem_append.mp hj with h | h
      · exact hst j _ op h
      · exact hfitB j hjb op h
    · simp at hj
  · exact hst k _ op h5

end Sched

/-! ## 4. `HdrOK` from the replay -/

section Replay

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **Block `k`'s prover replays the run** at `G`: its output is the run's operations before block `k` with block
`k`'s `pb-run-*` absorbs (its header), and the frame the run decoded (its core and compact bytes). -/
def Replays (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) : Prop :=
  A.run G = ((Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1)

/-- **`HdrOK` from the replay**: a block prover that replays the run meets `HdrOK` at the FIXED header length
`Rt.hdrLen (jBlkLen …) k` (`jst_ops`, `jpre_length`, `jpre_fit`). -/
theorem jhdrOK_of_replays (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hL : 104 ≤ L) (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (A : OC (QB L) Dig JOut) (k : ℕ) (hk : k < ZK60.J.blocks) (hA : Replays Rt mS A G T k hk) :
    HdrOK key domain (Rt.hdrLen (jBlkLen J mS cntA cntH) k) G (A.run G) (R G) k (T.st k).1 (T.blk k hk).fr := by
  rw [hA]
  refine ⟨rfl, rfl, ?_, jpre_fit Rt mS hL T hfitB k, ?_⟩
  · show (Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k)).length = _
    rw [List.length_append, jpre_length Rt mS cntA cntH hdefA hdefH hdecS T k (Nat.le_of_lt hk), JRt.hdrLen]
    simp [jStageOps]
  · show runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k)) = _
    rw [runOps_append, ← jst_ops Rt mtag mS hPm hgeom hdecS T k (Nat.le_of_lt hk), Rt.hstage]

end Replay

/-! ## 5. Replaying known operations by queries -/

section OpsOC

variable {L : ℕ}

/-- **Replaying operations by queries**: each absorb and squeeze asks its hash input (or answers the zero digest past
`L` bytes, as `liftH` does). -/
def jOpsOC : Tr → List Op → OC (QB L) Dig Tr
  | t, [] => .ret t
  | t, .absorb l x :: ops =>
    if h : (absorbMsg t.state l x).length ≤ L then
      .ask (t.key, ⟨absorbMsg t.state l x, h⟩) fun d => jOpsOC { t with state := d } ops
    else jOpsOC { t with state := zeroDig } ops
  | t, .squeeze :: ops =>
    if h : (squeezeMsg t.state t.counter).length ≤ L then
      .ask (t.key, ⟨squeezeMsg t.state t.counter, h⟩) fun d => jOpsOC { t with state := d, counter := t.counter + 1 } ops
    else jOpsOC { t with state := zeroDig, counter := t.counter + 1 } ops

/-- **The replay's run is `runOps` under `liftH`.** -/
theorem jOpsOC_run (G : QB L → Dig) : ∀ (t : Tr) (ops : List Op), (jOpsOC t ops).run G = runOps (liftH G) t ops
  | t, [] => rfl
  | t, .absorb l x :: ops => by
    rw [jOpsOC, runOps]
    by_cases h : (absorbMsg t.state l x).length ≤ L
    · simp only [h, ↓reduceDIte, OC.run]
      rw [jOpsOC_run G _ ops]
      congr 1
      simp only [Tr.absorb, liftH, h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      rw [jOpsOC_run G _ ops]
      congr 1
      simp only [Tr.absorb, liftH, h, ↓reduceDIte]
  | t, .squeeze :: ops => by
    rw [jOpsOC, runOps]
    by_cases h : (squeezeMsg t.state t.counter).length ≤ L
    · simp only [h, ↓reduceDIte, OC.run]
      rw [jOpsOC_run G _ ops]
      congr 1
      simp only [Tr.squeeze, liftH, h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      rw [jOpsOC_run G _ ops]
      congr 1
      simp only [Tr.squeeze, liftH, h, ↓reduceDIte]

/-- **The replay asks at most `|ops|` queries.** -/
theorem jOpsOC_bounded : ∀ (t : Tr) (ops : List Op) (n : ℕ), ops.length ≤ n → (jOpsOC (L := L) t ops).Bounded n
  | t, [], n, _ => by simp [jOpsOC, OC.Bounded]
  | t, .absorb l x :: ops, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hm : ops.length ≤ m := by simpa using hn
    rw [jOpsOC]
    split_ifs
    · exact fun d => jOpsOC_bounded _ ops m hm
    · exact jOpsOC_bounded _ ops (m + 1) (by omega)
  | t, .squeeze :: ops, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hm : ops.length ≤ m := by simpa using hn
    rw [jOpsOC]
    split_ifs
    · exact fun d => jOpsOC_bounded _ ops m hm
    · exact jOpsOC_bounded _ ops (m + 1) (by omega)

end OpsOC


/-! ## 6. Run soundness with `HdrOK` from the schedule and the replay -/

section RunRt

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`jrun_knowledge_hdr` with `HdrOK` DISCHARGED by J's run schedule** (`JRt`, `jst_ops`, `jpre_length`, `jpre_fit`)
and the replay (`hRp`): block `k`'s header length is the schedule's fixed `Rt.hdrLen (jBlkLen …) k`, given `M`'s field,
the slots' degrees, the private-table counts, the frame decoder's shape and the blocks' fit. Every other hypothesis is
`jrun_knowledge_hdr`'s.
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_rt (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    -- J's run schedule and the block shape facts
    (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hL104 : 104 ≤ L)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hfitB : ∀ G (T : JTrace E R I JT J tags cfg first l segs G) j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (hjp : ∀ k, (bi k).jp = J k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jBlkLen J mS cntA cntH) k)
    -- the replay: block `k`'s prover outputs the run's operations before block `k` and the run's frame
    (hRp : ∀ G (T : JTrace E R I JT J tags cfg first l segs G) k (hk : k < ZK60.J.blocks),
      Replays Rt mS (bi k).A G T k hk)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        segs G → ∀ k < ZK60.J.blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < ZK60.J.blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < ZK60.J.blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < ZK60.J.blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < ZK60.J.blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining (slots 21 and 22): the blocks' common reading of J's planes, the IO slots' event
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < ZK60.J.blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
          segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range ZK60.J.blocks, εio k :=
  jrun_knowledge_hdr U hU key domain hs hL E R I JT J tags cfg first hJt l segs ev X fams hF hW h24 bi hjp
    (fun G T k hk => by
      rw [hhl k]
      exact jhdrOK_of_replays Rt mtag mS cntA cntH hPm hgeom hdefA hdefH hdecS hL104 G T (hfitB G T) (bi k).A k hk
        (hRp G T k hk))
    hcsIO InSat OutSat εJ εIn εOut εfirst εlater εM εsc εrel εlk hJ hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunRt

end ZK60.J.Run
