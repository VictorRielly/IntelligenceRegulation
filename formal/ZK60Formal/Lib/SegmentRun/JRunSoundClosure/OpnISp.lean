/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 4 (`OpnISp`): **the pointwise form of part
(B)** (`OpnIS.cbInG_open_bound`'s inclusion at one oracle), for side events whose run objects depend on the oracle (at
S the families are read at the prover's statement `sOfA … G`, so `SWInCS.XinSdS G` is `SWStg.CbInXG` at objects that
vary with `G`).

* **`cbInG_mem`**: at one oracle `G`, a member of `CbInXG` at any run objects, together with the census-to-`StgTrueAtC`
  step at that oracle, is a member of `OpnIS.jcsOpenEvInG` at the same objects;
* **`cbInG_open_boundP`**: for oracle-indexed objects, `Pr[fun G => CbInXG (obj G) … G] ≤ ε` from `Pr[fun G =>
  jcsOpenEvInG (obj G) … G] ≤ ε` and the step at every oracle.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening event is empty at a prover
with no operations (`OpnIS.jcsOpenEvInG_nil`), so a side event included in it is empty there; failure control: the
per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnIS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnISp

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG StInOpenFailG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS (jcsOpenEvInG jcsOpenEvInG_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (cb_prH_sub)
open scoped ENNReal

section Mem

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **(B) AT ONE ORACLE**: a member of IN-C's union window side event is a member of IN-C's opening event at the same
objects, given the census-to-`StgTrueAtC` step at that oracle. -/
theorem cbInG_mem (U : K) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Cl : (QB L → Dig) → Prop) (Vi : IncV) (p : RtPart) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig)
    (hT : RunAcc E R B I BT JT l segs G →
      CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs)
        G →
      JcsOpenInOkG U xE epX key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) →
      ¬ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
        (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
    (hX : CbInXG U xE epX key domain hs hL Cl Vi p n0 rA rH S xJ E R B I BT JT l segs Rt A ops G) :
    jcsOpenEvInG U xE epX key domain hs hL Cl Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
      E R B I BT JT l segs A ops G := by
  obtain ⟨hacc, hc, hcl, hfail⟩ := hX
  exact ⟨hacc, hcl, fun hok => hT hacc hc hok hfail⟩

end Mem

section Bnd

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **(B) FOR ORACLE-INDEXED OBJECTS**: if every member of the side event `X` is a member of the opening event `Y` (at
S: `cbInG_mem` at the objects read at `G`), `Pr[X] ≤ ε` whenever `Pr[Y] ≤ ε`. -/
theorem cbInG_open_boundP (X Y : (Q → D) → Prop) (ε : ℝ≥0∞) (hmem : ∀ G, X G → Y G) (hY : prH Y ≤ ε) :
    prH X ≤ ε :=
  cb_prH_sub X Y ε hmem hY

end Bnd

/-! ## Non-vacuity -/

/-- Premises: the per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`); honest: an event included in the opening
event at a prover with no operations is empty (the opening facts hold at the empty transcript). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (Sg : ZK60.J.Sig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Cl : (QB 64 → Dig) → Prop) (Vi : IncV)
    (E : (QB 64 → Dig) → Entry Sg) (R : (QB 64 → Dig) → RunSteps Sg) (B : (QB 64 → Dig) → BlockSteps Sg)
    (I : (QB 64 → Dig) → StageSteps Sg)
    (BT : (QB 64 → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB 64 → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (segs : (QB 64 → Dig) → List Sg.Bytes) (X : (QB 64 → Dig) → Prop),
    (∀ G, X G → jcsOpenEvInG (0 : GF) (cxS MTag.legacy 64 le_rfl) (fun _ _ => 0) none domain hs hL Cl Vi 0 0 0 0 0 0
      0 0 E R B I BT JT 0 segs (OC.ret () : OC (QB 64) Dig Unit) (fun _ => []) G) → ∀ G, ¬ X G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail,
    fun _ domain hs hL Cl Vi E R B I BT JT segs _ hmem G hX =>
      jcsOpenEvInG_nil (0 : GF) _ _ none domain hs hL Cl Vi 0 0 0 0 0 0 0 0 E R B I BT JT 0 segs _ G (hmem G hX)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnISp
