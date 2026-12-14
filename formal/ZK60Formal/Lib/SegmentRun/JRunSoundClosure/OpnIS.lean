/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 4 (`OpnIS`), parts (A) and (B): **IN-C's
opening event at an extractor, and the transfer of its bound to the IN-C union window's side event** (the S twins of
`Stages.OpenEv.jcsOpenEvIn` / `JcsOpenBndIn` and of `CBOpen.cbIn_open_bound`).

* (A) **`jcsOpenEvInG`** (the run accepts, the closeness predicate `Cl` holds, and IN-C's opening facts
  `SWOpen.JcsOpenInOkG` at the extractor `cx` and endpoint semantics `epX` FAIL at the prover's log and transcript),
  **`JcsOpenBndInG`** (`Pr[jcsOpenEvInG] ≤ ε`);
* `InTrueStepG` (the census-to-`StgTrueAtC` step at the window prover: on an accepted run whose census is true of the
  matrix read from the prover's log, IN-C's opening facts exclude `SWOpen.StInOpenFailG`; at S this is
  `SWTru.jcspi_inc_trueAtCG` at S's stage family);
* (B) **`cbInG_open_bound`**: `Pr[SWStg.CbInXG …] ≤ ε` from `JcsOpenBndInG … ε` at the same prover and operations,
  given `InTrueStepG`. With `CbInXG` at S's objects (`SWInCS.XinSdS`) this is the IN-C side event's bound.

No premise carries a conclusion: `InTrueStepG` is the per-oracle implication `CBOpen.cbIn_trueAtC` proves at v1 (its
S instance is the twin at S's stage family), and `JcsOpenBndInG` is part (C), the probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening event is empty at a prover whose operations are empty (the
opening facts hold at the empty transcript, `SWOpen.jcsOpenInOkG_nil`), so the named bound holds with `ε = 0` there;
failure control: the per-window `A` fact the opening facts quantify is refutable (`OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnClS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOpen
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG StInOpenFailG jcsOpenInOkG_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (cb_prH_sub)
open scoped ENNReal

/-! ## (A) The opening event at an extractor -/

section Ev

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {Sg : ZK60.J.Sig}

/-- **IN-C'S OPENING EVENT AT AN EXTRACTOR** (`OpenEv.jcsOpenEvIn` at the extractor `cx`, the endpoint semantics
`epX` and the closeness predicate `Cl`): the run accepts, `Cl` holds, and IN-C's opening facts fail at the prover's log
and transcript. -/
def jcsOpenEvInG (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Cl : (QB L → Dig) → Prop) (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) :
    Prop :=
  RunAcc E R B I BT JT l segs G ∧ Cl G
    ∧ ¬ JcsOpenInOkG U cx epX key domain hs hL Vi hdrLen lc h Q e rA rH S G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **The named bound of IN-C's opening event at an extractor**: `Pr[jcsOpenEvInG] ≤ ε`. -/
def JcsOpenBndInG (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Cl : (QB L → Dig) → Prop) (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (ε : ℝ≥0∞) : Prop :=
  prH (jcsOpenEvInG U cx epX key domain hs hL Cl Vi hdrLen lc h Q e rA rH S E R B I BT JT l segs A ops) ≤ ε

end Ev

/-! ## (B) The side event's bound from the opening bound -/

section Bnd

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **The census-to-`StgTrueAtC` step at the window prover**: on every oracle where the run accepts and the census is
true of the matrix read from `A`'s log, IN-C's opening facts at `A`'s log and transcript exclude IN-C's opening
failure (`SWOpen.StInOpenFailG`). `CBOpen.cbIn_trueAtC` proves this at v1; at S it is `SWTru.jcspi_inc_trueAtCG` at
S's stage family. -/
def InTrueStepG (U : K) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) : Prop :=
  ∀ G, RunAcc E R B I BT JT l segs G →
    CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G →
    JcsOpenInOkG U xE epX key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) →
    ¬ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **(B) IN-C'S UNION WINDOW SIDE EVENT IS BOUNDED BY THE OPENING BOUND AT THE SAME PROVER** (`CBOpen.cbIn_open_bound`
at an extractor): `Pr[CbInXG] ≤ ε` from `JcsOpenBndInG … A ops ε` (header length `|hdr| + 4`, the stage code geometry)
and the census-to-`StgTrueAtC` step. -/
theorem cbInG_open_bound (U : K) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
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
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (ε : ℝ≥0∞)
    (hT : InTrueStepG U xE epX key domain hs hL Vi p n0 rA rH S xJ E R B I BT JT l segs Rt A ops)
    (hopen : JcsOpenBndInG U xE epX key domain hs hL Cl Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e rA rH S E R B I BT JT l segs A ops ε) :
    prH (CbInXG U xE epX key domain hs hL Cl Vi p n0 rA rH S xJ E R B I BT JT l segs Rt A ops) ≤ ε := by
  refine cb_prH_sub _ _ ε ?_ hopen
  intro G hX
  obtain ⟨hacc, hc, hcl, hfail⟩ := hX
  exact ⟨hacc, hcl, fun hok => hT G hacc hc hok hfail⟩

end Bnd

/-! ## Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {Sg : ZK60.J.Sig}

/-- **At a prover whose operations are empty the opening event is empty** (the opening facts hold at the empty
transcript). -/
theorem jcsOpenEvInG_nil (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Cl : (QB L → Dig) → Prop) (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (G : QB L → Dig) :
    ¬ jcsOpenEvInG U cx epX key domain hs hL Cl Vi hdrLen lc h Q e rA rH S E R B I BT JT l segs A (fun _ => []) G :=
  fun hX => hX.2.2 (jcsOpenInOkG_nil U cx epX key domain hs hL Vi hdrLen lc h Q e rA rH S G _)

/-- Premises: the per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`); honest: at S's salted extractor, the
opening event is empty at a prover with no operations, for every run objects, closeness and oracle. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (Sg : ZK60.J.Sig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Cl : (QB 64 → Dig) → Prop) (Vi : IncV)
    (E : (QB 64 → Dig) → Entry Sg) (R : (QB 64 → Dig) → RunSteps Sg) (B : (QB 64 → Dig) → BlockSteps Sg)
    (I : (QB 64 → Dig) → StageSteps Sg)
    (BT : (QB 64 → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB 64 → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (segs : (QB 64 → Dig) → List Sg.Bytes) (G : QB 64 → Dig),
    ¬ jcsOpenEvInG (0 : GF) (cxS MTag.legacy 64 le_rfl) (fun _ _ => 0) none domain hs hL Cl Vi 0 0 0 0 0 0 0 0 E R B I
      BT JT 0 segs (OC.ret () : OC (QB 64) Dig Unit) (fun _ => []) G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail,
    fun _ domain hs hL Cl Vi E R B I BT JT segs G =>
      jcsOpenEvInG_nil (0 : GF) _ _ none domain hs hL Cl Vi 0 0 0 0 0 0 0 0 E R B I BT JT 0 segs _ G⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS
