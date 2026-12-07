/-
Profile J (`w16b6j-dev-v1`), the extraction term on the J7 lane's generic-budget chain: **the closed chain at the
zero-strengthened weakened stage relation gives J's relation, the zero condition and the closeness, at the chain's
bound plus the far case.**

The reduction lane instantiates the bundle's stage relation as `d.InSat G := (I G ∧ Z G) ∨ ¬ Cl G` (`ZeroClJ`; at J,
`I` the J7 lane's IN-C relation read from the log, `Z := ZeroInJ`, `Cl := CloseInJ`, both at the window log, which
`OwnLogJ` identifies with the adversary's own log). Then:

* **`jDeployed_closed_JTZ_le`**: `Pr[verify accepts ∧ ¬ (JRelD at I ∧ Z ∧ Cl)] ≤ εJB 3909225842 qa + b` from the bundle
  `TwinJTB.J7FixedStmtVerifyDataTB` at `d` and any bound `b` of the far case `Pr[verify accepts ∧ ¬ Cl]`
  (`TwinJTB.jDeployed_verifyH_closed_JTB_le`, `StgClJ.prH_split_cl`, `ZeroClJ.relZ_cl`). The zero event costs nothing.

Named premises: the bundle (the J7 lane's fields, as named inputs), `hd` (the instantiation of `d.InSat`, a
definition), `hb` (the far case's bound, the reduction lane's `FarBndJ` term). None carries a conclusion of this
theorem.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ZeroClJ`'s (the zero condition's word premise is satisfiable and
load-bearing; the zero conjunct's failure fixture); the split's probability fixture is `StgClJ`'s
(`StgClJ.fxSplit`: a member at `RunFS.tfH`, evaluated bound `19/64 < 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ZeroClJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SplitJTZ

open scoped ENNReal
open ZK60 ZK60.Sound ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTB (J7FixedStmtVerifyDataTB jDeployed_verifyH_closed_JTB_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (prH_split_cl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroClJ (relZ_cl)

section Bridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **THE CLOSED CHAIN AT THE ZERO-STRENGTHENED WEAKENED STAGE RELATION**: with the bundle at `d`, `d.InSat` instantiated
as `(I ∧ Z) ∨ ¬ Cl`, and the far case bounded by `b`, the probability that `jDeployedShieldProtocol` accepts `s` while
J's relation at `I`, the zero condition or the closeness fails is at most `εJB 3909225842 qa + b`. -/
theorem jDeployed_closed_JTZ_le {s : ClsStmt Hdr} (d : JDeployedStmtRelParams Lq cfg s)
    (I Z Cl : (QB Lq → Dig) → Prop) (hd : d.InSat = fun G => (I G ∧ Z G) ∨ ¬ Cl G)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) (vd : J7FixedStmtVerifyDataTB Lq cfg d Adv qa) (b : ℝ≥0∞)
    (hb : prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true ∧ ¬ Cl G) ≤ b) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ (JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
          (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
          blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) I d.OutSat d.π d.ix G
        ∧ Z G ∧ Cl G))
      ≤ εJB 3909225842 qa + b := by
  refine prH_split_cl _ _
    (fun G => JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
      blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G) Cl ?_ _ _
    (jDeployed_verifyH_closed_JTB_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB d Adv qa vd) hb
  intro G h hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h2' : (I G ∧ Z G) ∨ ¬ Cl G := by
    rw [hd] at h2
    exact h2
  obtain ⟨hi, hz⟩ := relZ_cl I Z Cl G h2' hc
  exact ⟨⟨h1, hi, h3, h4, h5⟩, hz, hc⟩

end Bridge

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZeroClJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZeroClJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SplitJTZ
