/-
Profile J v2 (D109), the reduction lane: **the query budget of the census replay's continuation `KcS.kcS`** (the input
of `CenOpAS.J7CenOpS.hPre` / `qPre` on the continuation's side).

* **`kcTailB cs`** (the root bind, IN-C, the 26 block steps' `QLVAcc.blockB`, the position tag, the OUT-C decode and
  OUT-C) and **`kcTailOC_bounded`**: under `QLVAcc.BoundedBy R B X cs`, the tail by queries from a decoded IN-C segment
  of the budget's shape (`cs.PIn d.1`) asks at most `kcTailB cs` queries, on every answer;
* **`kcS_bounded`**: the continuation at S keeps the same budget (the projection asks nothing), given the components'
  budgets at every statement and the IN-C shape on every segment (`hIn`).

No premise carries a conclusion (`hb` is the components' budget, `hIn` a shape fact). No probability bound; the
constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `kcTailB` at a concrete budget is the sum of its parts (`fxB_two`) and
the failure control: a budget with a costlier block step gives a larger total.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KcS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KcSB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b
open ZK60.B6b.TowerExec (LaterP SiteJ)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_bounded ret_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC Costs BoundedBy blockB
  oret_bounded oBindDep_bounded ofoldM_bounded_sum blockStepOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcTailOC kcProj kcS)

/-! ## 1. The tail's budget, generic -/

section Gen

variable {S : Sig} {I O : Type}

/-- **The tail's budget**: root bind, IN-C, the block steps, the position tag, the OUT-C decode, OUT-C. -/
def kcTailB (cs : Costs S) : ℕ :=
  cs.bindRoot + (cs.inC + (((List.range blocks).map (blockB cs)).sum + (cs.pos + (cs.decOut + (cs.outC + 0)))))

variable {R : PureR S} {B : PureB S} {X : StepsOC S I O} {cs : Costs S}

/-- **The tail by queries keeps the budget** from a decoded IN-C segment of the budget's shape. -/
theorem kcTailOC_bounded (hb : BoundedBy R B X cs) (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig)
    (hIn : cs.PIn d.1) : (kcTailOC R B X segs tr0 d).Bounded (kcTailB cs) := by
  unfold kcTailOC kcTailB
  refine OC.Bounded.bind (hb.bindRoot _ _ _) fun tb => ?_
  refine obind_bounded (hb.inC d.1 tb hIn) fun y => ?_
  refine oret_bounded _ _ _ fun c _ => ?_
  refine obind_bounded (ofoldM_bounded_sum _ (blockB cs) (blockStepOC_bounded hb segs (R.state tr0)) _ _)
    fun z => ?_
  refine oret_bounded _ _ _ fun rawO _ => ?_
  refine OC.Bounded.bind (hb.pos z.1) fun p => ?_
  refine oBindDep_bounded (hb.decodeOut rawO (R.state tr0) p) (hb.decodeOutP rawO (R.state tr0) p) fun w hw => ?_
  refine obind_bounded (hb.outC w.1 z.1 hw) fun u => ?_
  refine oret_bounded _ _ _ fun c' _ => oret_bounded _ _ _ fun cf _ => oret_bounded _ _ _ fun wc _ => ?_
  exact ret_bounded (I := I) (O := O) _ 0

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **The continuation at S keeps the tail's budget** (the projection asks nothing). -/
theorem kcS_bounded (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) (cs : Costs (SigJ PB (viDS cfg) (pDS cfg)))
    (hb : ∀ s, BoundedBy (Rp s) (Bp s) (Xs s) cs) (hIn : ∀ d : JInSeg (viDS cfg) (pDS cfg), cs.PIn d)
    (b : ClsStmt Hdr × JFrames) (t0 : Tr) (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig) (x : Tr × List Op) :
    (kcS Lq cfg Xs Rp Bp b t0 d x).Bounded (kcTailB cs + 0) :=
  OC.Bounded.bind (kcTailOC_bounded (hb b.1) b.2 t0 d (hIn d.1)) fun _ => ret_bounded (I := QB Lq) (O := Dig) _ 0

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- A concrete budget: every component costs `1`. -/
def fxCs (n : ℕ) : Costs ZK60.Lib.SegmentRun.JPrivacy.QLVAcc.uSig where
  pos := 1
  decIn := 1
  bindRoot := 1
  inC := 1
  frame _ := 1
  stage _ := 1
  absA _ := 1
  absM _ := 1
  chal _ := 1
  absH _ := 1
  slots _ := n
  mask _ := 1
  tower _ := 1
  decOut := 1
  outC := 1
  joint := 1
  PIn _ := True
  POut _ := True
  PF _ _ := True

/-- The budget at slot cost `2`: five stage-level queries and `26` block steps of `12`. -/
theorem fxB_two : kcTailB (fxCs 2) = 317 := by decide

/-- At slot cost `3`: `26` block steps of `13`. -/
theorem fxB_three : kcTailB (fxCs 3) = 343 := by decide

/-- The tail's budget is the sum of its parts at slot cost `2` (`317`); failure control: at slot cost `3` it is not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := kcTailB (fxCs n) = 317 ∧ kcTailB (fxCs (n + 1)) ≠ 317

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, fxB_two, by rw [fxB_three]; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.KcSB
