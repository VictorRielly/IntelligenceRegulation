/-
Profile J (`w16b6j-dev-v1`): **the deployed protocol with D77's input opening** (the unique-decoding radius), and
the deployed knowledge-soundness theorems restated at it.

`WireVerifyHEndpointBridge.jDeployedShieldProtocol` takes `opensIn` to be the ALL-columns opening `PlaneCommit.Opens`
of the input commitment `shdP_cin` (all `2^11 = 2,048` columns sit in the tree and carry the value's encoding). The
verifier checks `256` of them. D75 (1) / L24-1 showed that the knowledge statement is false at such an instance, and
D77 (1) ruled that the classify run's input commitment opens when all but at most `e` columns verify, `e` the
unique-decoding radius at its largest value; D77a / L48 fixed `e = 768` at this commitment (`BindingEP.ep_radiusU`,
`ep_radiusU_max`). This module is that instance at J, BESIDE the existing one:

* **`jDeployedShieldProtocolU`**: `jDeployedShieldProtocol` with ONE field changed, `opensIn` is
  `(shdP_cin …).OpensU … 768` at `some s` (and `False` at `none`, as before). `jDeployedU_verify`,
  `jDeployedU_ypub`, `jDeployedU_opensOut`: the verifier and the other parts it reads are the same terms (`rfl`);
  `jDeployedU_opensIn_some`; `jDeployedU_opensIn_of`: a full opening is an opening of the new instance
  (`opensU_of_opens`), so the honest prover's opening still is one.
* **`jDeployedU_knowledgeSound_of_runSoundX`**: `KnowledgeSound` at the new instance from `JRunSoundX` at it.
* `JAdaptDeployedDataRU`, **`jDeployed_runSoundX_ARU`**, **`jDeployed_knowledgeSound_ARU_d105`**:
  `AdaptDataJR`'s per-prover data and `FoldXJ`'s deployed theorem at the new instance (`KnowledgeSound` at exactly
  `q·2^-100 + 2^-95`); only the extraction field `hExt` reads the opening, so the proofs are `AdaptDataJR`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the radius `768` meets `2e + n + Q ≤ N` at this commitment
(`2·768 + 256 + 256 ≤ 2,048`) and `JRunSoundX` at the new instance is inhabited (at `εs = 1`); failure fixture:
the radius `769` breaks it (`ep_radiusU_max`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldXJ
import ZK60Formal.RunExtractOpenU
import ZK60Formal.BindingEP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedU

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Circuit (GF gP)
open ZK60.D76 ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX knowledgeSound_of_runSoundX jDeployed_opensOut_acc
  jRunSoundX_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj eAt aAcc_of_verify εA prH_le_oneA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJR (JAdaptRunDataR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ (εA_fold)

/-! ## 1. The instance -/

section Inst

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **J's deployed protocol with D77's input opening**: `jDeployedShieldProtocol` with `opensIn` the opening of the
input commitment `shdP_cin` at the unique-decoding radius `768` (all but at most `768` of its `2,048` columns verify).
Every other field is `jDeployedShieldProtocol`'s. -/
noncomputable def jDeployedShieldProtocolU : Protocol (QB Lq) Dig (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) :=
  { jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB with
    opensIn := fun G st x r => match st with
      | some s => (shdP_cin Hdr cfg.P₀.stageTag).OpensU Lq (by omega) (shdP_hr cfg.P₀.stageTag hL20) 768 G s x r
      | none => False }

/-- The verifier is `jDeployedShieldProtocol`'s. -/
theorem jDeployedU_verify :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      = (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify :=
  rfl

/-- The public output is `jDeployedShieldProtocol`'s. -/
theorem jDeployedU_ypub :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub
      = (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub :=
  rfl

/-- The output opening is `jDeployedShieldProtocol`'s. -/
theorem jDeployedU_opensOut :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
      = (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut :=
  rfl

/-- **The input opening at `some s` is `OpensU` at radius `768`.** -/
theorem jDeployedU_opensIn_some (G : QB Lq → Dig) (s : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s) x r
      ↔ (shdP_cin Hdr cfg.P₀.stageTag).OpensU Lq (by omega) (shdP_hr cfg.P₀.stageTag hL20) 768 G s x r :=
  Iff.rfl

/-- **A full opening is an opening of the new instance** (`opensU_of_opens`): the honest prover's still is one. -/
theorem jDeployedU_opensIn_of (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (x : shieldS0.Tok → ℕ)
    (r : EpxSalt 6)
    (h : (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r) :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r := by
  cases st with
  | none => exact h
  | some s =>
    exact PlaneCommit.opensU_of_opens (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega) (shdP_hr cfg.P₀.stageTag hL20)
      768 G s x r h

/-- **`KnowledgeSound` at the new instance from `JRunSoundX` at it** (`CircuitIff`, the output opening on accepted
transcripts and the block count as in `JExtractX.jDeployed_knowledgeSound_of_runSoundX`). -/
theorem jDeployedU_knowledgeSound_of_runSoundX
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (εs : ℕ → ℝ≥0∞)
    (h : JRunSoundX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) E Jrel εs) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      εs := by
  refine knowledgeSound_of_runSoundX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (shieldU1_circuitIff R hR hIn hOut hWeights) ?_ ?_ E Jrel εs ?_
  · intro G s pf y r hv
    rw [jDeployedU_verify] at hv
    rw [jDeployedU_opensOut]
    exact jDeployed_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s pf y r hv
  · rw [shdU1_blks_length hR]
    omega
  · exact h

end Inst

/-! ## 2. The per-prover data and the deployed theorems at the new instance -/

section DeployedU

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **The per-prover adaptive data at the new instance**: `AdaptDataJR.JAdaptDeployedDataR` with the extraction
bound `hExt` read at `jDeployedShieldProtocolU` (its `EpOkP` conjunct is the opening at radius `768`). -/
structure JAdaptDeployedDataRU
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (q : ℕ)
    (εC εX : ℝ≥0∞) : Type 1 where
  d : JAdaptRunDataR cfg.key cfg.domain cfg.pubAt (eAt cfg) (aProj s0 A) q
  hCenLe : d.εCen ≤ εC
  hJrel : ∀ G, aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G →
    JRelD d.U cfg.key cfg.domain d.hs d.hL (aE (eAt cfg) (aProj s0 A)) (aR cfg.pubAt d.Ics (aProj s0 A))
      (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A)) (aBT cfg.pubAt (aProj s0 A))
      (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G →
    Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
  hExt : prH (fun G =>
      (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
        (A.runLog G).1.1 (A.runLog G).1.2 = true
      ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
      ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
          (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
          (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
    ≤ εX

open Classical in
/-- **DEPLOYED J7 SOUNDNESS AT AN ADAPTIVELY CHOSEN STATEMENT, AT THE NEW INSTANCE** (`AdaptDataJR.jDeployed_runSoundX_AR`
with `hExt` at `jDeployedShieldProtocolU`; the verifier is the same term). -/
theorem jDeployed_runSoundX_ARU
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    JRunSoundX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) E Jrel
      (εA εC εX) := by
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · let D := hData q A hA hq
    rw [εA, if_pos hq]
    have hrun := D.d.bound
    refine le_trans (prH_mono (B := fun G =>
        (aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G
          ∧ ¬ JRelD D.d.U cfg.key cfg.domain D.d.hs D.d.hL (aE (eAt cfg) (aProj s0 A))
            (aR cfg.pubAt D.d.Ics (aProj s0 A)) (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A))
            (aBT cfg.pubAt (aProj s0 A)) (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) D.d.ev D.d.X
            (jb4Base D.d.b4) D.d.InSat D.d.OutSat D.d.π D.d.ix G)
        ∨ ((jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
              (A.runLog G).1.1 (A.runLog G).1.2 = true
            ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
            ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
                (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
                (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))) ?_)
      (le_trans (prH_orR_le _ _) (add_le_add (hrun.trans (add_le_add le_rfl D.hCenLe)) D.hExt))
    intro G hG
    obtain ⟨hver, hbad⟩ := hG
    have hacc := aAcc_of_verify Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB s0 A G hver
    by_cases hJ : JRelD D.d.U cfg.key cfg.domain D.d.hs D.d.hL (aE (eAt cfg) (aProj s0 A))
        (aR cfg.pubAt D.d.Ics (aProj s0 A)) (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A))
        (aBT cfg.pubAt (aProj s0 A)) (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) D.d.ev D.d.X
        (jb4Base D.d.b4) D.d.InSat D.d.OutSat D.d.π D.d.ix G
    · exact Or.inr ⟨hver, D.hJrel G hacc hJ, hbad⟩
    · exact Or.inl ⟨hacc, hJ⟩
  · rw [εA, if_neg hq]
    exact prH_le_oneA _

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS AT THE NEW INSTANCE, AT EXACTLY D105'S ERROR** `q·2^-100 + 2^-95`
(`FoldXJ.jDeployed_knowledgeSound_AR_d105` at `jDeployedShieldProtocolU`). -/
theorem jDeployed_knowledgeSound_ARU_d105
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (xQ xC : ℕ) (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hxQ : totQ + 4 + xQ ≤ 2 ^ 28) (hxC : totC + xC ≤ 2 ^ 33)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployedU_knowledgeSound_of_runSoundX Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel _
    (fun q A hA => (jDeployed_runSoundX_ARU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX
      hData q A hA).trans (εA_fold εC εX hC xQ xC hX hxQ hxC q))

end DeployedU

/-! ## Non-vacuity -/

/-- The radius `768` meets unique decoding at the input commitment's geometry and `JRunSoundX` is inhabited at every
protocol (so at the new instance); failure fixture: the radius `769` does not meet it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises e := e = 768 ∧ ¬ (2 * (e + 1) + (2 ^ 8 + 256) ≤ 2 ^ 11)
  honestAccepts e := 2 * e + (2 ^ 8 + 256) ≤ 2 ^ 11
    ∧ (∀ {S : ZK60.Block.BlockShape} {Lq : ℕ} {Coins : Type} (R : ClassifyRunPublicP S)
      (P : Protocol (QB Lq) Dig Coins (classifyModelP R))
      (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
      (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop),
        JRunSoundX R P E Jrel (fun _ => 1))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(768 : ℕ), ⟨rfl, by norm_num⟩, ep_radiusU, fun R P E Jrel => jRunSoundX_one R P E Jrel⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedU
