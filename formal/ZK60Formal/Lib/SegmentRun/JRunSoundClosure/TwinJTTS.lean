/-
Profile J (D108; D109), lane J7 instance: **the generic J7 bundle at J v2 (`lrV2`), the protocol with D77's input
opening `JDeployedSU.jDeployedShieldProtocolSU`.**

* **`jcIxJ`** (the native packed index of a carrier cell: 7 token bits then 12 channel bits, MSB first) and
  **`jcIxJ_hix`**: at every block's layout `AsmJ.jcLayJ k`, `jcIxJ (dPos q) = Stages.jcsPix0 q` (by `rfl`: the layout's
  `dPos` is `shieldDPos0`). This is `CloseExtJ.planesOk_of_jrelD`'s `hix` at `ix := jcIxJ`, so `ix` is PINNED;
* **`JDeployedStmtRelParamsS`**: `J7DeployedSoundness.JDeployedStmtRelParams`'s twin at a `JDeployedConfigS`, with the
  IN-C contract the leaf-generic `RtIncLJ.RtIncL lrV2` (the v1 `RtInc` is not available at S), the cell types, block
  shapes and layouts pinned to J's (`CtU1 …`, `shieldShape (jcLyJ k)`, `jcLayJ k`) and `ix := jcIxJ`;
* **`jDeployedSU_verify_runAcc`**: S's verifier accepting at `some s` is J's `RunAcc` at the rule-`lrV2` families
  (`FamLJ.verifyReceiptHR_adaptL`);
* **`jDeployedSU_verifyH_closed_TT_le`**: for any generic bundle `vd` at S's families (`TwinJTT.J7FixedStmtVerifyDataTT`
  at `iEH (entryAt …)`, `iRL lrV2 V d.Ic`, `iB V`, `iI V`, `iBTL lrV2 V`, `iJTL lrV2 V`, any pass `vOC`),
  `Pr[S verifies ∧ ¬ JRelD] ≤ qa·runQ·2^-128 + runCB 3909225842·2^-128 + Pr[RunAcc ∧ ¬ CensusOK]` (the census term at
  S explicit; its bound at a leaf rule is the reduction lane's item);
* **`jDeployedSU_verifyH_closed_TT_εJB`**: with the census term `≤ RunG.εCenJ qa`, the bound is
  `ConstJB.εJB 3909225842 qa`, TwinJTB's constant (unchanged).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the position `(0, 1)` the pinned index is `1` at every
block (`= 4096·t + i`), failure control: it is not the constant `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSU
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify (RtPart ClsStmt ClsHdrW)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (verifyReceiptHR)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL verifyReceiptHR_adaptL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsPix0 jcsPix0_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTT (J7FixedStmtVerifyDataTT jrunTT_le jrunTT_le_εJB)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
open ZK60.Circuit (GF gP)

/-! ## 1. The pinned IO index -/

/-- **The native packed index of a carrier cell**: the 7 token bits then the 12 channel bits, MSB first. -/
def jcIxJ (c : CtU1 × CwU1) : ℕ :=
  ZK60.B6b.TowerExec.rowIdx (7 + 12) (Fin.append (m := 7) (n := 12) c.1 c.2)

/-- **`hix` at every block**: the index of block `k`'s IO cell of position `q` is the native packed index of `q`
(`CloseExtJ.planesOk_of_jrelD`'s premise at `ix := jcIxJ`). -/
theorem jcIxJ_hix (k : ℕ) (q : shieldS0.Pos) : jcIxJ ((jcLayJ k).dPos q) = jcsPix0 q := rfl

/-! ## 2. The relation parameters at S -/

/-- **`JDeployedStmtRelParams` at S** (a `JDeployedConfigS`): the IN-C contract `RtIncL lrV2`; J's cell types, block
shapes and layouts; `ix := jcIxJ` (pinned, not a field). -/
structure JDeployedStmtRelParamsS {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) : Type 1 where
  Vi : IncV
  prt : RtPart
  SrcC : Type
  FP : Type
  K' : Type
  [fldK : Field K']
  [finK : Fintype K']
  [algK : Algebra GF K']
  U : K'
  hU : U ^ 2 = algebraMap GF K' 7
  hs : decodeLink (startMsg cfg.domain) = none
  hL : (startMsg cfg.domain).length ≤ Lq
  Ic : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt
  ev : (ℕ → K') → ℕ → ℕ → List K' → K'
  X : (QB Lq → Dig) → ℕ → K'
  b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k)
  InSat : (QB Lq → Dig) → Prop
  OutSat : (QB Lq → Dig) → Prop
  π : K' → GF

attribute [instance] JDeployedStmtRelParamsS.fldK JDeployedStmtRelParamsS.finK JDeployedStmtRelParamsS.algK

/-! ## 3. S's verifier and the generic chain -/

section Closed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **S's verifier accepting at `some s` is J's `RunAcc` at the rule-`lrV2` families.** -/
theorem jDeployedSU_verify_runAcc {s : ClsStmt Hdr} (d : JDeployedStmtRelParamsS Lq cfg s)
    (fs : (QB Lq → Dig) → JFrames) (G : QB Lq → Dig)
    (h : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s)
      (.ok (fs G)) = true) :
    RunAcc (iEH (Vi := d.Vi) (p := d.prt) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s))
      (iJTL lrV2 (cfg.pubAt s)) blocks fs G := by
  have hv : (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)
      (fs G)).isSome = true := h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hv
  cases u
  exact verifyReceiptHR_adaptL lrV2 (cfg.pubAt s) _ d.Ic fs G hu

open Classical in
/-- **J7'S CLOSED RUN BOUND AT S**: for any generic bundle at S's families, the probability that S's verifier accepts
the adversary's frames at `some s` while J's relation fails is at most `qa·runQ·2^-128 + runCB 3909225842·2^-128` plus
the census term (explicit). -/
theorem jDeployedSU_verifyH_closed_TT_le {s : ClsStmt Hdr} (d : JDeployedStmtRelParamsS Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) {α : Type} (vOC : List (List UInt8) → OC (QB Lq) Dig α)
    (vd : J7FixedStmtVerifyDataTT (Sg := SigJ PB d.Vi d.prt) d.U cfg.key cfg.domain d.hs d.hL
      (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
      (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π jcIxJ
      Adv qa vOC) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s))
        (iJTL lrV2 (cfg.pubAt s)) blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π jcIxJ G)
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
        + prH (fun G : QB Lq → Dig =>
          RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic)
            (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) blocks
            (fun G => Adv.run G) G
          ∧ ¬ CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic)
            (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) blocks
            (fun G => Adv.run G) d.U d.ev d.X G) := by
  have hAcc : ∀ G, (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () (some s) (.ok (Adv.run G)) = true →
      RunAcc (iEH (Vi := d.Vi) (p := d.prt) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s))
        (iJTL lrV2 (cfg.pubAt s)) blocks (fun G => Adv.run G) G :=
    fun G h => jDeployedSU_verify_runAcc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB d
      (fun G => Adv.run G) G h
  exact jrunTT_le (Sg := SigJ PB d.Vi d.prt) d.U cfg.key cfg.domain d.hs d.hL
    (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
    (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π jcIxJ
    Adv qa vOC vd _ hAcc

open Classical in
/-- **At TwinJTB's constant**: with the census term at S bounded by `RunG.εCenJ qa`, the bound is
`ConstJB.εJB 3909225842 qa`. -/
theorem jDeployedSU_verifyH_closed_TT_εJB {s : ClsStmt Hdr} (d : JDeployedStmtRelParamsS Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) {α : Type} (vOC : List (List UInt8) → OC (QB Lq) Dig α)
    (vd : J7FixedStmtVerifyDataTT (Sg := SigJ PB d.Vi d.prt) d.U cfg.key cfg.domain d.hs d.hL
      (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
      (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π jcIxJ
      Adv qa vOC)
    (hCen : prH (fun G : QB Lq → Dig =>
          RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic)
            (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) blocks
            (fun G => Adv.run G) G
          ∧ ¬ CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic)
            (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) blocks
            (fun G => Adv.run G) d.U d.ev d.X G) ≤ εCenJ qa) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s))
        (iJTL lrV2 (cfg.pubAt s)) blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π jcIxJ G)
      ≤ εJB 3909225842 qa := by
  have hAcc : ∀ G, (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () (some s) (.ok (Adv.run G)) = true →
      RunAcc (iEH (Vi := d.Vi) (p := d.prt) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s))
        (iJTL lrV2 (cfg.pubAt s)) blocks (fun G => Adv.run G) G :=
    fun G h => jDeployedSU_verify_runAcc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB d
      (fun G => Adv.run G) G h
  exact jrunTT_le_εJB (Sg := SigJ PB d.Vi d.prt) d.U cfg.key cfg.domain d.hs d.hL
    (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iRL lrV2 (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
    (iI (cfg.pubAt s)) (iBTL lrV2 (cfg.pubAt s)) (iJTL lrV2 (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π jcIxJ
    Adv qa vOC vd _ hAcc hCen

end Closed

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture position `(0, 1)`. -/
def fxPos : shieldS0.Pos := (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- The component's non-vacuity: at the fixture position the pinned index is `4096·t + i` at every block, and it is not
the constant `0` (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shieldS0.Pos
  premises q := q = fxPos
  honestAccepts q := (∀ k, jcIxJ ((jcLayJ k).dPos q) = q.1.val * 4096 + q.2.val) ∧ jcIxJ ((jcLayJ 0).dPos q) ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxPos, rfl, fun k => (jcIxJ_hix k fxPos).trans (jcsPix0_eq fxPos), ?_⟩
  rw [jcIxJ_hix, jcsPix0_eq]
  show 0 * 4096 + 1 ≠ 0
  decide

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS
