/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 8 (generic): **the header
identification `hsrc` / `hva` / `hvh` / `haR` / `hhR` on a trace's accepted block stage**.

`BatTwW.towHd_termSW` takes the terminal part's inputs at the trace's block run `Bk := T.blk k` (`BatPr.recT_SE2`)
and the run header `o` built from an acceptance `JAccWG` at the block's output (`RDRc.oRC`: roots of the output's core,
values of the acceptance's claims, source `sc` with `srcEval … = some sc`). This file shows both describe the same
stage:

* **`blockRun_srcG`**: the accepted stage's source claims ARE the source map's value at its accumulator's claims
  (twin of `SBTrace.blockRun_scG` that keeps the `srcEval` value);
* **`acc_traceG`**: an acceptance `JAccWG` at an output whose core is the stage's frame core and whose header operations
  replay to the stage's absorbed transcript has the stage's accumulator claims: both are the same `slotsLoop` at the
  same `jBga` / `jHdr` (`SBTrace.blockRun_slotsG`, `JBlockFS.jHdr_eq`), and `slotsLoop` is a function;
* **`hdr_traceG`**: hence `Bk.sc.1 = sc`, `Bk.sc.2.1 = acc.claims.a.map value`, `Bk.sc.2.2 = acc.claims.h.map value ++
  [0]` and the roots agree;
* **`stage_trG`** (on a trace): the header operations `preOpsG k ++ jStageOps k` replay to the stage's absorbed
  transcript (`SBTrace.jst_opsG`, `JRt.hstage`); **`hdr_passG`**: `hdr_traceG` at the output
  `((preOpsG k ++ jStageOps k, fr.2), fr.1)`, which is block `k`'s output of the recording pass (`PassRepG`'s first
  clause).

Premises: value equations of the acceptance's parameters against the trace's (`hP`, `hsA`, `hsH`, `hsE`; `rfl` at S's
instance with the first rung replaced, `RDJp`), the trace layer's `MaskOps` / `hgeom` / `hdecS` (as `jst_opsG`); none
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBTrace`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSrcT

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace

section Blk

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The accepted stage's source claims are the source map's value at its accumulator's claims** (module header). -/
theorem blockRun_srcG (H : HIn → Dig) (J : ℕ → JParams SrcC FP)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) BT segs binding k tr c tr' c') :
    (J k).srcEval Bk.acc.claims.a Bk.acc.claims.h (J k).P.logupSumClaim = some Bk.sc.1
      ∧ Bk.sc.2.1 = Bk.acc.claims.a.map Block.ZClaim.value
      ∧ Bk.sc.2.2 = Bk.acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] := by
  have hsc := Bk.hsc
  simp only [jBlockSteps, jSourceClaims, jSplitLast_append, Option.bind_eq_bind, Option.bind_some] at hsc
  by_cases hbal : balanceOk (J k).P.logupSumClaim = true
  · cases hev : (J k).srcEval Bk.acc.claims.a Bk.acc.claims.h (J k).P.logupSumClaim with
    | none => simp [hbal, hev] at hsc
    | some sc0 =>
      simp only [hbal, hev, guard_true, Option.bind_some, Option.pure_def, Option.some.injEq] at hsc
      rw [← hsc]
      exact ⟨rfl, rfl, rfl⟩
  · simp [hbal] at hsc

/-- **An acceptance at the stage's core and absorbed transcript has the stage's accumulator claims** (module
header). -/
theorem acc_traceG (G : QB L → Dig) (J : ℕ → JParams SrcC FP)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps (liftH G) J) BT segs binding k tr c tr' c')
    (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8) (J' : JParams SrcC FP) (hdrLen : ℕ)
    (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J' k hdrLen G out bga rs acc)
    (hP : J'.P = (J k).P) (hsA : J'.srcA = (J k).srcA) (hsH : J'.srcH = (J k).srcH)
    (hcore : out.2 = Bk.fr.1)
    (htr : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1 = R.absorbStage k tr) :
    acc.claims.a = Bk.acc.claims.a ∧ acc.claims.h = Bk.acc.claims.h := by
  obtain ⟨-, hbga, t4, t5, bytes, t', hW, -⟩ := hw
  have hA : Bk.tA = absorbSource (liftH G) (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA := by
    have h1 : some (absorbSource (liftH G) (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA) = some Bk.tA := Bk.hA
    exact (Option.some.inj h1).symm
  have hbg : jBga (liftH G) (J k) Bk.fr.1 (R.absorbStage k tr) = (Bk.ch, Bk.tC) := by
    have hch := Bk.hch
    rw [hA] at hch
    exact congrArg Prod.swap hch
  obtain ⟨hTH, rs', accW, hW2, ha, hh⟩ := blockRun_slotsG (liftH G) J BT R segs binding k tr c tr' c' Bk
  have hbJ : jBga (liftH G) J' out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)
      = (Bk.ch, Bk.tC) := by
    rw [hcore, htr, ← hbg]
    simp only [jBga, jPreA, hsA]
  have hhJ : jHdr (liftH G) J' out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1) = Bk.tH := by
    rw [jHdr_eq, hcore, htr, hsA, hsH, hTH]
  subst hbga
  rw [hhJ, hbJ, hcore, hP] at hW
  rw [hW] at hW2
  have he : (rs, acc, t4) = (rs', accW, Bk.tS) := Except.ok.inj hW2
  have hacc : acc = accW := (Prod.mk.inj (Prod.mk.inj he).2).1
  subst hacc
  exact ⟨ha.symm, hh.symm⟩

/-- **The stage's source claims and roots are the acceptance's** (module header). -/
theorem hdr_traceG (G : QB L → Dig) (J : ℕ → JParams SrcC FP)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps (liftH G) J) BT segs binding k tr c tr' c')
    (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8) (J' : JParams SrcC FP) (hdrLen : ℕ)
    (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J' k hdrLen G out bga rs acc)
    (hP : J'.P = (J k).P) (hsA : J'.srcA = (J k).srcA) (hsH : J'.srcH = (J k).srcH)
    (hsE : J'.srcEval = (J k).srcEval) (hcore : out.2 = Bk.fr.1)
    (htr : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1 = R.absorbStage k tr) (sc : SrcC)
    (hsc : J'.srcEval acc.claims.a acc.claims.h J'.P.logupSumClaim = some sc) :
    Bk.sc.1 = sc ∧ Bk.sc.2.1 = acc.claims.a.map Block.ZClaim.value
      ∧ Bk.sc.2.2 = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]
      ∧ Bk.fr.1.aRoot = out.2.aRoot ∧ Bk.fr.1.hRoot = out.2.hRoot := by
  obtain ⟨ha, hh⟩ := acc_traceG G J BT R segs binding k tr c tr' c' Bk LC key domain J' hdrLen out bga rs acc hw hP
    hsA hsH hcore htr
  obtain ⟨h1, h2, h3⟩ := blockRun_srcG (liftH G) J BT R segs binding k tr c tr' c' Bk
  rw [hsE, hP, ha, hh, h1] at hsc
  refine ⟨Option.some.inj hsc, ?_, ?_, ?_, ?_⟩
  · rw [h2, ha]
  · rw [h3, hh]
  · rw [hcore]
  · rw [hcore]

end Blk

section Sched

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **Block `k`'s header operations replay to the stage's absorbed transcript** (module header). -/
theorem stage_trG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k))
      = (R G).absorbStage k (T.st k).1 := by
  rw [runOps_append, ← jst_opsG Rt mS hM hgeom hdecS T k hk.le, Rt.hstage]

/-- **The header identification at block `k`'s output of the recording pass** (module header). -/
theorem hdr_passG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks)
    (LC' : (HIn → Dig) → LaterCh) (J' : JParams SrcC FP) (hdrLen : ℕ) (out : JOut) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hw : JAccWG LC' key domain J' k hdrLen G out bga rs acc)
    (hP : J'.P = (J k).P) (hsA : J'.srcA = (J k).srcA) (hsH : J'.srcH = (J k).srcH)
    (hsE : J'.srcEval = (J k).srcEval)
    (hout : out = ((preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1))
    (sc : SrcC) (hsc : J'.srcEval acc.claims.a acc.claims.h J'.P.logupSumClaim = some sc) :
    (T.blk k hk).sc.1 = sc ∧ (T.blk k hk).sc.2.1 = acc.claims.a.map Block.ZClaim.value
      ∧ (T.blk k hk).sc.2.2 = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]
      ∧ (T.blk k hk).fr.1.aRoot = out.2.aRoot ∧ (T.blk k hk).fr.1.hRoot = out.2.hRoot := by
  subst hout
  exact hdr_traceG G J _ (R G) (segs G) _ k _ _ _ _ (T.blk k hk) LC' key domain J' hdrLen _ bga rs acc hw hP hsA hsH
    hsE rfl (stage_trG Rt mS hM hgeom hdecS T k hk) sc hsc

end Sched

/-! ## Non-vacuity -/

/-- `SBTrace`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBTrace.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBTrace.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSrcT
