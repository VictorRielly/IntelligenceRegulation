/-
Profile J v2 (D109), the J7 bundle at S (ruling on FINDING J7b-1, option (a)), part 3: **J's run trace layer with
the later chain and the mask field generic** (the twin of `JRunHdr`'s `HdrOK`-from-replay layer and of
`BlkRep.jcBlkOps_split` / `jc_tM`, at the block tower `SBVer.jBlockTowerG`).

* **`MaskOps J mS`**: every block's mask field accepts only by moving the transcript by `M`'s `2S + 69` steps
  (`Link.mStps (mS k)`); `maskOps_of_maskField` (v1, from `maskField_transcript`) and **`maskOps_of_maskFieldR`** (rule
  `lr`, from `RtIncLJ.maskFieldR_transcript`) produce it;
* `jBlkOpsG` (block `k`'s operations, the tower's terminal `jTowerTermG`), `blockRun_slotsG`, `blockRun_scG`,
  **`blockRun_opsG`**, **`blockRun_ops_lengthG`** (the count is v1's `jBlkLen`: the later chain only fixes the
  terminal, whose two absorbs are counted);
* `JTraceG` (a run trace at the tower `jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))`),
  `preOpsG`, `preOpsG_succ`, **`jst_opsG`**, **`jpre_lengthG`**, `jpre_fitG`, `ReplaysG`, **`jhdrOK_of_replaysG`**;
  `jcBlkOps_splitG`, `jc_tMG`;
* v1 cross-checks by `rfl`: `jBlkOps_eqG`, `jTrace_eqG`, `preOps_eqG` (at `LC := laterChain`, `fH := fun _ => first`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the schedule count `jBlksLen` that `jpre_lengthG` returns, at two blocks
of `92` operations, is `188`; failure control: it is not `187`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BlkRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open scoped ENNReal

/-! ## 1. The mask field's operations, generic -/

section Mask

variable {SrcC FP : Type}

/-- **Every block's mask field moves the transcript by `M`'s steps** whenever it accepts (the only fact of the field
the trace layer reads). -/
def MaskOps (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) : Prop :=
  ∀ k (H : HIn → Dig) (root : Dig) (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) (t t' : Tr),
    (J k).P.maskVerify H root fs mo t = .ok t' →
      t' = runOps H t (ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS k) mo))

/-- At v1's field (`maskField`). -/
theorem maskOps_of_maskField (J : ℕ → JParams SrcC FP) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k)) : MaskOps J mS := by
  intro k H root fs mo t t' h
  rw [hPm k] at h
  obtain ⟨th, rs, idx, hmt⟩ := maskField_transcript (mtag k) (mS k) H _ _ _ _ _ h
  exact (ZK60.Exec.Link.maskTranscript_runOps H (mS k) mo _ th rs idx t' hmt).2.2.2.1

/-- **At a leaf rule's field** (`maskFieldR lr`, S's at `lrV2`). -/
theorem maskOps_of_maskFieldR (lr : LeafRule) (J : ℕ → JParams SrcC FP) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskFieldR lr (mtag k) (mS k)) : MaskOps J mS := by
  intro k H root fs mo t t' h
  rw [hPm k] at h
  obtain ⟨th, rs, idx, hmt⟩ := RtIncLJ.maskFieldR_transcript lr (mtag k) (mS k) H _ _ _ _ _ h
  exact (ZK60.Exec.Link.maskTranscript_runOps H (mS k) mo _ th rs idx t' hmt).2.2.2.1

end Mask

/-! ## 2. One accepted block stage at the generic tower -/

section Blk

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **Block `k`'s operations at the tower `jBlockTowerG H lc …`** (`JRunHdr.jBlkOps` with `jTowerTermG`). -/
def jBlkOpsG (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes}
    {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c') : List Op :=
  jRootOps (J k).srcA (J k).srcH Bk.fr.1 ++ fullOps (J k).P 0 Bk.fr.1.slots
    ++ ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS k) Bk.fr.1.maskOpen)
    ++ jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
      ((jTowerTermG H lc tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD
        Bk.tM)

/-- **The v1 instance is `JRunHdr.jBlkOps`.** -/
theorem jBlkOps_eqG (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mS : ℕ → ℕ) {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes}
    {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') :
    jBlkOps H J tags cfg first mS Bk = jBlkOpsG H J (ZK60.B6b.TowerExec.laterChain H) tags cfg first mS Bk := rfl

/-- The accepted slot loop of a block stage, at ANY block tower (twin of `JRunHdr.blockRun_slots`). -/
theorem blockRun_slotsG (J : ℕ → JParams SrcC FP)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) BT segs binding k tr c tr' c') :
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

/-- The source claims a block stage hands its tower, at ANY block tower (twin of `JRunHdr.blockRun_sc`). -/
theorem blockRun_scG (J : ℕ → JParams SrcC FP)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) BT segs binding k tr c tr' c') :
    Bk.sc.2.1 = Bk.acc.claims.a.map Block.ZClaim.value
      ∧ Bk.sc.2.2 = Bk.acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] := by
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

/-- **The transcript after `M`** at the generic tower (twin of `BlkRep.jc_tM`, the mask through `MaskOps`). -/
theorem jc_tMG (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) BT segs binding k tr c tr' c')
    (hd : ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J k).P i).2.2) :
    Bk.tM = runOps H (R.absorbStage k tr) (jcPreOps J mS k Bk.fr) := by
  obtain ⟨hH, rs, accW, hW, -, -⟩ := blockRun_slotsG H J BT R segs binding k tr c tr' c' Bk
  have hS : Bk.tS = runOps H Bk.tH (fullOps (J k).P 0 Bk.fr.1.slots) :=
    ZK60.Exec.Link.slotsLoop_tr H (J k).P _ _ _ Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS
      (fun i hi => by rw [Nat.zero_add]; exact hd i hi) hW
  have hm := Bk.hmask
  simp only [jBlockSteps] at hm
  have hcnt : (Bk.acc.fs ++ Bk.acc.hostFs).length = (J k).P.nFunctionals := by
    by_contra hn
    rw [List.length_append] at hn
    simp [hn] at hm
  simp only [hcnt, ↓reduceIte] at hm
  have hM' := hM k H _ _ _ _ _ (except_toOption_some hm)
  rw [hM', hS, hH, jcPreOps]
  simp only [runOps_append]

/-- **An accepted block stage at the generic tower moves the run transcript by `jBlkOpsG`** (twin of
`JRunHdr.blockRun_ops`; `M` through `MaskOps`). -/
theorem blockRun_opsG (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c')
    (hd : ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J k).P i).2.2) :
    tr' = runOps H (R.absorbStage k tr) (jBlkOpsG H J lc tags cfg first mS Bk) := by
  have hM := jc_tMG H J mS hM _ R segs binding k tr c tr' c' Bk hd
  have htw : towerVerifyG H lc tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
      Bk.sc.2.2 Bk.proof = some tr' := by
    rw [← jBlockTowerG_verify H lc tags cfg first]
    exact Bk.htower
  obtain ⟨term, hterm, hT⟩ := jTowerVerifyG_ops H lc tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot
    Bk.sc.2.1 Bk.sc.2.2 Bk.proof tr' htw
  refine hT.trans ?_
  rw [hM, jBlkOpsG, hterm, Option.getD_some, jcPreOps]
  simp only [runOps_append, List.append_assoc]

/-- **`jBlkOpsG` is the frame's operations, then the tower's** (twin of `BlkRep.jcBlkOps_split`). -/
theorem jcBlkOps_splitG (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes} {binding : Dig}
    {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c') :
    jBlkOpsG H J lc tags cfg first mS Bk = jcPreOps J mS k Bk.fr ++ jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
      Bk.sc.2.2 ((jTowerTermG H lc tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
        Bk.proof).getD Bk.tM) := by
  rw [jBlkOpsG, jcPreOps]

/-- **Block `k`'s operation count at the generic tower is v1's `jBlkLen`** (twin of
`JRunHdr.blockRun_ops_length`). -/
theorem blockRun_ops_lengthG (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c')
    (hsl : Bk.fr.1.slots.length = (J k).P.geom.slots.length)
    (hrd : ∀ i sp, Bk.fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1) :
    (jBlkOpsG H J lc tags cfg first mS Bk).length = jBlkLen J mS cntA cntH k := by
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slotsG H J _ R segs binding k tr c tr' c' Bk
  obtain ⟨hva, hvh⟩ := blockRun_scG H J _ R segs binding k tr c tr' c' Bk
  have hca := slotsLoop_claims H (J k).P _ _ _ .a (cntA k) (hdefA k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  have hch := slotsLoop_claims H (J k).P _ _ _ .h (cntH k) (hdefH k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hfo : (fullOps (J k).P 0 Bk.fr.1.slots).length = defOff (J k).P 0 Bk.fr.1.slots.length :=
    ZK60.Exec.Block.fullOps_length (J k).P 0 Bk.fr.1.slots (fun i sp hsp => by rw [Nat.zero_add]; exact hrd i sp hsp)
  have h16 : (jRootOps (J k).srcA (J k).srcH Bk.fr.1).length = 16 := rfl
  rw [jBlkOpsG, List.length_append, List.length_append, List.length_append, h16, hfo, jMOps_length,
    jTowerOps_length, hva, hvh, List.length_map, List.length_append, List.length_map, List.length_singleton, ha, hh,
    hca, hch, hsl, jBlkLen]
  simp

end Blk

/-! ## 3. J's run schedule at the generic tower -/

section Sched

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **J's run of the instance at oracle `G` with the block tower at the later chains `LC` and the oracle-indexed first
rung `fH`** (`JRunBridge.JTrace` at `jBlockTowerG`). -/
abbrev JTraceG (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (l : ℕ) (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) :=
  ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G)
    (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) (JT G) l (segs G)

/-- **The v1 trace is `JTraceG` at `laterChain` and a constant first rung.** -/
theorem jTrace_eqG (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) :
    JTrace E R I JT J tags cfg first l segs G
      = JTraceG E R I JT J ZK60.B6b.TowerExec.laterChain tags cfg (fun _ => first) l segs G := rfl

variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **The run's operations before block `k`** at the generic tower (`JRunHdr.JRt.preOps` with `jBlkOpsG`). -/
def preOpsG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) : List Op :=
  Rt.hdr ++ jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root ++ Rt.inOps T.inSeg
    ++ (List.range k).flatMap fun j =>
      if hj : j < ZK60.J.blocks then
        jStageOps j (Rt.bdig G j) ++ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj)
      else []

/-- **The v1 instance is `JRt.preOps`.** -/
theorem preOps_eqG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (first : SrcC → FirstBlock FP) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) :
    Rt.preOps mS T k = preOpsG (LC := ZK60.B6b.TowerExec.laterChain) (fH := fun _ => first) Rt mS T k := rfl

theorem preOpsG_succ (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    preOpsG Rt mS T (k + 1)
      = preOpsG Rt mS T k
        ++ (jStageOps k (Rt.bdig G k) ++ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk k hk)) := by
  simp only [preOpsG, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk, ↓reduceDIte,
    List.append_assoc]

/-- **THE RUN'S TRANSCRIPT AT BLOCK `k`** at the generic tower (twin of `JRunHdr.jst_ops`; `M` through `MaskOps`). -/
theorem jst_opsG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) :
    ∀ k, k ≤ ZK60.J.blocks →
      (T.st k).1 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (preOpsG Rt mS T k)
  | 0, _ => by
    obtain ⟨e1, -, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
    rw [T.hst0]
    show T.tr1 = _
    rw [e1, Rt.hbind]
    simp only [preOpsG, List.range_zero, List.flatMap_nil, List.append_nil, runOps_append]
    rw [← Rt.hstart G T.tr0 T.htr0]
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jst_opsG Rt mS hM hgeom hdecS T k (Nat.le_of_lt hk')
    have hsl := (hdecS G k _ _ _ _ _ (T.blk k hk').hdec).1
    have hb := blockRun_opsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS hM (R G) (segs G) _ k _ _ _ _
      (T.blk k hk') (fun i hi => hgeom k i (by rw [← hsl]; exact hi))
    have e2 : (T.st (k + 1)).1 = runOps (liftH G) (runOps (liftH G) (T.st k).1 (jStageOps k (Rt.bdig G k)))
        (jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk k hk')) := by
      exact hb.trans (by rw [Rt.hstage])
    rw [e2, preOpsG_succ Rt mS T k hk', runOps_append, runOps_append, ← ih]

/-- **The run's operations before block `k` have a FIXED count** at the generic tower (twin of
`JRunHdr.jpre_length`; the same count). -/
theorem jpre_lengthG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) :
    ∀ k, k ≤ ZK60.J.blocks →
      (preOpsG Rt mS T k).length = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) k
  | 0, _ => by
    obtain ⟨-, hl, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
    simp [preOpsG, jBindOps, hl, jBlksLen]
    omega
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jpre_lengthG Rt mS cntA cntH hdefA hdefH hdecS T k (Nat.le_of_lt hk')
    obtain ⟨hsl, hrd⟩ := hdecS G k _ _ _ _ _ (T.blk k hk').hdec
    have hb := blockRun_ops_lengthG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS cntA cntH hdefA hdefH (R G)
      (segs G) _ k _ _ _ _ (T.blk k hk') hsl hrd
    rw [preOpsG_succ Rt mS T k hk', List.length_append, ih, List.length_append, hb, jBlksLen]
    simp only [jStageOps, List.length_cons, List.length_nil]
    omega

/-- **The run's operations before block `k` fit `L`** at the generic tower (twin of `JRunHdr.jpre_fit`). -/
theorem jpre_fitG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hL : 104 ≤ L)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (k : ℕ) : ∀ op ∈ preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k), op.len ≤ L := by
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
  simp only [preOpsG, List.mem_append, List.mem_flatMap, List.mem_range] at hop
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

/-- **Block `k`'s prover replays the run** at the generic tower (`JRunHdr.Replays` with `preOpsG`). -/
def ReplaysG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) : Prop :=
  A.run G = ((preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1)

/-- **`HdrOK` from the replay** at the generic tower (twin of `JRunHdr.jhdrOK_of_replays`): the FIXED header length
`Rt.hdrLen (jBlkLen …) k`. -/
theorem jhdrOK_of_replaysG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hL : 104 ≤ L) (G : QB L → Dig) (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (A : OC (QB L) Dig JOut) (k : ℕ) (hk : k < ZK60.J.blocks) (hA : ReplaysG Rt mS A G T k hk) :
    HdrOK key domain (Rt.hdrLen (jBlkLen J mS cntA cntH) k) G (A.run G) (R G) k (T.st k).1 (T.blk k hk).fr := by
  rw [hA]
  refine ⟨rfl, rfl, ?_, jpre_fitG Rt mS hL T hfitB k, ?_⟩
  · show (preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k)).length = _
    rw [List.length_append, jpre_lengthG Rt mS cntA cntH hdefA hdefH hdecS T k (Nat.le_of_lt hk), JRt.hdrLen]
    simp [jStageOps]
  · show runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k)) = _
    rw [runOps_append, ← jst_opsG Rt mS hM hgeom hdecS T k (Nat.le_of_lt hk), Rt.hstage]

end Sched

/-! ## 4. Non-vacuity -/

/-- The component's non-vacuity: the fixed schedule count `jBlksLen` (the count `jpre_lengthG` returns) at two blocks
of `92` operations each is `2·(2 + 92) = 188`; failure control: it is not `187`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = jBlksLen (fun _ => 92) 2
  honestAccepts n := n = 188 ∧ n ≠ 187

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(188 : ℕ), show (188 : ℕ) = jBlksLen (fun _ => 92) 2 from rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
