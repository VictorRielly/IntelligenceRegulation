/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 1: **the field `hcInSd` at `InSat := FinalSJ.InSatA`
from two per-oracle-closeness covers, and S's IN-C stage step read at the prover's statement.**

`BundleLG.J7DataTQG`'s `hcInSd` refuses the stage relation `InSat`; at S it is `FinalSJ.InSatA … = (jcsInRel … tokA …
∧ ZA …) ∨ ¬ ClA …` (the token relation and the zero condition at the prover's statement and own log, or the input
commitment far). So a refused `InSatA` carries the closeness `ClA` and refuses one of the two conjuncts.

* **`hcInSd_A`**: two covers at `ClA` (one on a refused `jcsInRel … tokA …`, one on a refused `ZA`) give the field
  `hcInSd` at `InSatA` exactly (`ZeroClJ.hcInSd_clZ` at S's three relations; the acceptance, census, LogUp guard,
  window event and side event are the field's own, left generic so the constructor's are matched by unification).
* **`sIS_inC`**: an accepted IN-C step of S's stage family read at the prover's statement (`FinASJ.aF (sIS cfg) P`) is
  an accepted `jIncVerify` at that statement's public instance (`(cfg.pubAt s).input`, `(cfg.pubAt s).tokenRoot`),
  `WireVerifyH.stagePub_inC` at the oracle. This is the S counterpart of `JRunInst.jStageStepsS_inC`, the step the v1
  IN-C covers (`WinCvStL.stInSDCover`) read the IN-C trace from; the S twins of those covers start from it.

Named premises: `hcInSd_A`'s two covers. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ZeroClJ.hcInSd_clZ`'s shape at a fixture where the stage relation fails
while the input is close (`Cl = True`, `InSat = False`, `Z = True`): the refused weakened relation holds and the cover
delivers the window event. Failure control `fx_far_not_refused`: when the input is far (`Cl = False`) the weakened
relation holds, so the field asks nothing: the closeness disjunct is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ZeroClJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWInC

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS tokA ZA ClA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sIS aF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroClJ (hcInSd_clZ)
open ZK60.Circuit (GF gP)

/-! ## 1. The field `hcInSd` at `InSatA` -/

section Field

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

/-- **THE FIELD `hcInSd` AT `InSat := InSatA`**: a cover on a refused token relation and a cover on a refused zero
condition, both at a close input (`ClA`), give the field at `InSatA` (the acceptance `Acc`, census `Cen`, LogUp guard
`Lk`, window event `Ev` and side event `Xw` are the field's own). -/
theorem hcInSd_A {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (X : (QB Lq → Dig) → ℕ → K') (Acc Cen Lk Ev Xw : (QB Lq → Dig) → Prop)
    (h : ∀ G, ClA Lq hL20 R cfg hs hL s0 A G → Acc G → Cen G →
      ¬ jcsInRel R π jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A) X G → ¬ Lk G → Ev G ∨ Xw G)
    (hz : ∀ G, ClA Lq hL20 R cfg hs hL s0 A G → Acc G → Cen G →
      ¬ ZA Lq hL20 R cfg hs hL s0 A G → ¬ Lk G → Ev G ∨ Xw G) :
    ∀ G, Acc G → Cen G → ¬ InSatA Lq hL20 R cfg hs hL π s0 A X G → ¬ Lk G → Ev G ∨ Xw G :=
  hcInSd_clZ Acc Cen (jcsInRel R π jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A) X) (ZA Lq hL20 R cfg hs hL s0 A) Lk
    (ClA Lq hL20 R cfg hs hL s0 A) Ev Xw h hz

end Field

/-! ## 2. S's IN-C stage step at the prover's statement -/

section Step

variable {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  {Vi : IncV} {prt : RtPart}

/-- **S's IN-C step read at the prover's statement is the installed `jIncVerify` there**: an accepted IN-C step of
`aF (sIS cfg) P` at the oracle `G` is an accepted `jIncVerify` at the public instance of the statement `P` outputs. -/
theorem sIS_inC (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig)
    {seg : (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.SigJ PB Vi prt).InSeg} {t t' : Tr}
    {recs : List (Lane × TermClaim)} {pend : List ZK60.Exec.Block.ZClaim} {br : Option Dig}
    (h : (aF (sIS (Vi := Vi) (prt := prt) cfg) P G).inC seg t = some (t', recs, pend, br)) :
    jIncVerify (liftH G) (cfg.pubAt (P.run G).1).input (cfg.pubAt (P.run G).1).tokenRoot seg.1 t
      = .ok ((recs, pend), t') :=
  stagePub_inC (H := liftH G) (V := cfg.pubAt (P.run G).1) h

end Step

/-! ## 3. Non-vacuity -/

section NonVac

/-- **The fixture**: the stage relation fails at a close input with the zero condition true; the cover delivers the
window event (`Ev = True`), so the field's conclusion holds at the refused weakened relation. -/
theorem fx_hcInSd :
    ∀ _ : Unit → Bool, True → True → ¬ ((False ∧ True) ∨ ¬ True) → ¬ False → True ∨ False :=
  hcInSd_clZ (fun _ : Unit → Bool => True) (fun _ => True) (fun _ => False) (fun _ => True) (fun _ => False)
    (fun _ => True) (fun _ => True) (fun _ => False) (fun _ _ _ _ _ _ => Or.inl trivial)
    (fun _ _ _ _ hz _ => absurd trivial hz)

/-- At the fixture the weakened relation is refused (close input, stage relation false). -/
theorem fx_refused : ¬ ((False ∧ True) ∨ ¬ True) := fun h => h.elim (fun h => h.1) (fun h => h trivial)

/-- **Failure control**: at a far input (`Cl = False`) the weakened relation holds whatever the stage relation, so
the field asks nothing there: the closeness disjunct is load-bearing. -/
theorem fx_far_not_refused : (False ∧ True) ∨ ¬ False := Or.inr not_false

/-- The component's non-vacuity (gate convention): at the fixture the weakened relation is refused and the field's
conclusion holds (window event); at a far input it is not refused. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit → Bool
  premises _ := ¬ ((False ∧ True) ∨ ¬ True)
  honestAccepts G := (True ∨ False) ∧ ((False ∧ True) ∨ ¬ False) ∧ (fun _ : Unit => true) = G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => true, fx_refused, ⟨fx_hcInSd (fun _ => true) trivial trivial fx_refused not_false, fx_far_not_refused,
    rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWInC
