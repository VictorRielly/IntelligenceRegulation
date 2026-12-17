/-
Profile J v2 (D109), D105's own-query route (3), step (c), OUT-C's opening (`OpnOS`) parts (A) and (B): **OUT-C's
opening event at an extractor and a per-verdict verifier family, and the side event's inclusion in it** (the OUT-C
twins of `OpnIS.jcsOpenEvInG` / `JcsOpenBndInG` and of `OpnISp.cbInG_mem`).

At S the OUT-C verifier is `OutShS.voS cfg v` at the statement's verdict `v`, read at the prover's statement, so the
objects vary with the oracle (FINDING J7c-6). The side event is `SWOutXSF.CbOutXF` (opening failure
`SWOutFF.StOutOpenFailF` at a family `F` and the verdict `Vo` read back); the opening event drops the truth half:

* (A) **`jcsOpenEvOutG`**: the run accepts and OUT-C's opening facts `SWOutF.JcsOpenOutOkG` at `Vo` fail at the
  prover's log and transcript; **`JcsOpenBndOutG`**: `Pr[jcsOpenEvOutG] ≤ ε`;
* (B) **`OutTrueStepF`** (the census-to-`StgTrueAt` step at one oracle, the OUT-C twin of `OpnIS.InTrueStepG`),
  **`cbOutF_mem`**: at one oracle a member of `CbOutXF` is a member of `jcsOpenEvOutG` given the step there;
  **`cbOutF_open_boundP`**: for oracle-indexed objects, `Pr[side] ≤ ε` from `Pr[opening] ≤ ε` and the pointwise
  inclusion. Part (C), the opening event's bound at the window prover, is the reduction lane's next piece.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening event is empty at a prover
with no operations (**`jcsOpenEvOutG_nil`**: OUT-C's opening facts hold at the empty transcript); failure control: the
per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutXSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnISp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF (StOutOpenFailF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutXSF (CbOutXF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (cb_prH_sub)
open scoped ENNReal

/-! ## (A) OUT-C's opening event -/

section Ev

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {Sg : ZK60.J.Sig}

/-- **OUT-C's opening event at an extractor** (`Stages.OpenEv.jcsOpenEvOut` at `xE` and the verifier `Vo`): the run
accepts and OUT-C's opening facts fail at the prover's log and transcript. -/
def jcsOpenEvOutG (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) :
    Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ ¬ JcsOpenOutOkG U xE key domain hs hL Vo hdrLen lc h Q e rA rH S G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **The named bound of OUT-C's opening event**: `Pr[jcsOpenEvOutG] ≤ ε`. -/
def JcsOpenBndOutG (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (ε : ℝ≥0∞) : Prop :=
  prH (jcsOpenEvOutG U xE key domain hs hL Vo hdrLen lc h Q e rA rH S E R B I BT JT l segs A ops) ≤ ε

/-- **OUT-C's opening facts hold at the empty transcript** (no reading). -/
theorem jcsOpenOutOkG_nil (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) :
    JcsOpenOutOkG U xE key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg [] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hdr core ch rs hrd <;>
    exact absurd hrd (ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_noRd key domain _ _ _ _ G hdr core ch rs)

/-- **At a prover whose operations are empty the opening event is empty.** -/
theorem jcsOpenEvOutG_nil (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (G : QB L → Dig) :
    ¬ jcsOpenEvOutG U xE key domain hs hL Vo hdrLen lc h Q e rA rH S E R B I BT JT l segs A (fun _ => []) G :=
  fun hX => hX.2 (jcsOpenOutOkG_nil U xE key domain hs hL Vo hdrLen lc h Q e rA rH S G _)

end Ev

/-! ## (B) The side event lies in the opening event -/

section Mem

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **The census-to-`StgTrueAt` step at one oracle** (OUT-C's twin of `OpnIS.InTrueStepG`): where the run accepts,
the census holds and OUT-C's opening facts hold at `A`'s log and transcript, OUT-C's opening failure at the family
`F` does not. -/
def OutTrueStepF (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G →
    CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G →
    JcsOpenOutOkG U xE key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) →
    ¬ StOutOpenFailF U xE key domain hs hL F Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **(B) AT ONE ORACLE**: a member of OUT-C's union window side event is a member of OUT-C's opening event at the
same objects (header length `hdrO`, the stage code geometry), given the step at that oracle. -/
theorem cbOutF_mem (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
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
    (hT : OutTrueStepF U xE key domain hs hL Vi p F Vo n0 rA rH S hdrO xJ E R B I BT JT l segs Rt A ops G)
    (hX : CbOutXF U xE key domain hs hL Vi p F Vo n0 rA rH S hdrO xJ E R B I BT JT l segs Rt A ops G) :
    jcsOpenEvOutG U xE key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
      E R B I BT JT l segs A ops G := by
  obtain ⟨hacc, hc, hfail⟩ := hX
  exact ⟨hacc, fun hok => hT hacc hc hok hfail⟩

end Mem

section Bnd

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **(B) FOR ORACLE-INDEXED OBJECTS**: if every member of the side event `X` is a member of the opening event `Y` (at
S: `cbOutF_mem` at the objects read at each oracle), `Pr[X] ≤ ε` from `Pr[Y] ≤ ε`. -/
theorem cbOutF_open_boundP (X Y : (Q → D) → Prop) (ε : ℝ≥0∞) (hmem : ∀ G, X G → Y G) (hY : prH Y ≤ ε) :
    prH X ≤ ε :=
  cb_prH_sub X Y ε hmem hY

end Bnd

/-! ## Non-vacuity -/

/-- Premises: the per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`); honest: at S's salted extractor, an event
included in OUT-C's opening event at a prover with no operations is empty. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (Sg : ZK60.J.Sig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV)
    (E : (QB 64 → Dig) → Entry Sg) (R : (QB 64 → Dig) → RunSteps Sg) (B : (QB 64 → Dig) → BlockSteps Sg)
    (I : (QB 64 → Dig) → StageSteps Sg)
    (BT : (QB 64 → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB 64 → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (segs : (QB 64 → Dig) → List Sg.Bytes) (X : (QB 64 → Dig) → Prop),
    (∀ G, X G → jcsOpenEvOutG (0 : GF) (cxS MTag.legacy 64 le_rfl) none domain hs hL Vo 0 0 0 0 0 0 0 0 E R B I
      BT JT 0 segs (OC.ret () : OC (QB 64) Dig Unit) (fun _ => []) G) → ∀ G, ¬ X G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail,
    fun _ domain hs hL Vo E R B I BT JT segs _ hmem G hX =>
      jcsOpenEvOutG_nil (0 : GF) _ none domain hs hL Vo 0 0 0 0 0 0 0 0 E R B I BT JT 0 segs _ G (hmem G hX)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS
