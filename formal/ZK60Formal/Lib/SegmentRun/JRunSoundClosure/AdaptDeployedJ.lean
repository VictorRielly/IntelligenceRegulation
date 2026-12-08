/-
Profile J (`w16b6j-dev-v1`) knowledge soundness for an ADAPTIVELY CHOSEN statement: **`JExtractX.JRunSoundX` at the
deployed protocol from the adaptive J7 run bound**.

`JExtractX.JRunSoundX` asks, for every `q`-query prover `A` returning a statement and a receipt, that
`Pr[verify accepts ∧ ¬ JRelX]` be at most `εs q`, `JRelX` read at the prover's own statement and log. Here:

* `stmtFrames s0`, `aProj s0 A`: the prover's statement (`s0` for `none`) and frames (`[]` for an error receipt);
  `aAcc_of_verify`: on an accepting transcript, the deployed receipt verifier accepts the frames at the prover's
  statement (`J7DeployedSoundness.jDeployed_verify_iff`), i.e. `AdaptRelJ.aAcc` at `aProj s0 A`;
* `JAdaptDeployedData`: per prover, the adaptive run data `d : AdaptDataJ.JAdaptRunData` at `aProj s0 A`, the census
  term's cap `hCenLe`, the bridge `hJrel` (J's relation at the adaptive families gives the obligation's `Jrel` at the
  prover's log) and the extraction bound `hExt` (`Pr[verify ∧ Jrel ∧ ¬ JRelX] ≤ εX`, the log-reading extraction:
  the ROM log-extraction term and `EpOkP` from the opening lane);
* **`jDeployed_runSoundX_A`**: `JRunSoundX` at `εA εC εX q = q·runQ·u + runC·u + 3q·u + εC q + εX q` for `q < 2^100`
  (and `1` above);
* `εA_le`: with the census at its evaluated parts (`QUnitsJ`), `εA q ≤ q·2^-100 + 2^-95 + εX q` for every `q`;
* **`jDeployed_knowledgeSound_A`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …)` at
  `q·2^-100 + 2^-95 + εX q`, through `JExtractX.jDeployed_knowledgeSound_of_runSoundX`.

The statement is adaptive throughout: the prover's statement `(A.run G).1` selects the public instance, the entry and
the incidence data at each oracle.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 2^70` the D105 bound with `εX = 0` is strictly below `1`;
failure fixture `εA_q100`: at `q = 2^100` the run bound is `1` (the range split is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDataJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JExtractX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC capLJ bLJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (εJTq totJTq_le εJTq_le_d105)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJ (JAdaptRunData)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX jDeployed_knowledgeSound_of_runSoundX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness (jDeployed_verify_iff)

/-! ## 1. The prover's statement and frames -/

section Proj

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} {Lq : ℕ}

/-- **The prover's statement and frames**: the statement (`s0` for `none`) and the frames (`[]` for an error
receipt). -/
def stmtFrames (s0 : ClsStmt Hdr) (o : Option (ClsStmt Hdr) × Except Unit JFrames) : ClsStmt Hdr × JFrames :=
  (o.1.getD s0, match o.2 with | .ok fs => fs | .error _ => [])

/-- **The prover read through `stmtFrames`.** -/
def aProj (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) :
    OC (QB Lq) Dig (ClsStmt Hdr × JFrames) :=
  A.bind fun o => OC.ret (stmtFrames s0 o)

/-- The deployed entry at a statement. -/
def eAt (cfg : JDeployedConfig Hdr PB Θ R) : ClsStmt Hdr → (HIn → Dig) → Entry (Layout PB) :=
  fun s => entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s

theorem aProj_run (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB Lq → Dig) : (aProj s0 A).run G = stmtFrames s0 (A.run G) := by
  unfold aProj
  rw [OC.run_bind]
  rfl

/-- **The projection adds no query.** -/
theorem aProj_bounded (s0 : ClsStmt Hdr) {A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)} {q : ℕ}
    (hA : A.Bounded q) : (aProj s0 A).Bounded q := by
  unfold aProj
  exact (hA.bind (k := fun o => OC.ret (stmtFrames s0 o)) (q := 0) (fun _ => trivial)).mono (Nat.add_zero q).le

end Proj

/-! ## 2. At the deployed protocol -/

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **An accepting transcript is an accepted run at the prover's own statement.** -/
theorem aAcc_of_verify (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB Lq → Dig)
    (h : (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
      (A.runLog G).1.1 (A.runLog G).1.2 = true) :
    aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G := by
  rw [OC.runLog_fst] at h
  obtain ⟨s, fs, hs, hfs, hv⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G () _ _).mp h
  have hp : stmtFrames s0 (A.run G) = (s, fs) := by
    unfold stmtFrames
    rw [hs, hfs]
    rfl
  unfold aAcc
  rw [aProj_run, hp]
  exact hv

open Classical in
/-- **The per-prover adaptive data**: the adaptive run data at `aProj s0 A`, the census term's cap, the bridge from
J's relation at the adaptive families to the obligation's `Jrel` at the prover's log, and the extraction bound. -/
structure JAdaptDeployedData
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (q : ℕ)
    (εC εX : ℝ≥0∞) : Type 1 where
  d : JAdaptRunData cfg.key cfg.domain cfg.pubAt (eAt cfg) (aProj s0 A) q
  hCenLe : d.εCen ≤ εC
  hJrel : ∀ G, aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G →
    JRelD d.U cfg.key cfg.domain d.hs d.hL (aE (eAt cfg) (aProj s0 A)) (aR cfg.pubAt d.Ics (aProj s0 A))
      (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A)) (aBT cfg.pubAt (aProj s0 A))
      (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G →
    Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
  hExt : prH (fun G =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
        (A.runLog G).1.1 (A.runLog G).1.2 = true
      ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
      ∧ ¬ JRelX R (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
          (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
          (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
    ≤ εX

/-- **The adaptive error**: the run part, the census and the extraction for `q < 2^100`, `1` above. -/
noncomputable def εA (εC εX : ℕ → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  if q < 2 ^ 100 then
    (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ + εC q + εX q
  else 1

/-- Any event has probability at most `1`. -/
theorem prH_le_oneA {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (B : (Q → D) → Prop) : prH B ≤ 1 := by
  have hm : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | B H} ≤
      (PMF.uniformOfFintype (Q → D)).toOuterMeasure Set.univ :=
    (PMF.uniformOfFintype (Q → D)).toOuterMeasure.mono (Set.subset_univ _)
  exact hm.trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))

open Classical in
/-- **DEPLOYED J7 SOUNDNESS AT AN ADAPTIVELY CHOSEN STATEMENT**: from the per-prover data, `JRunSoundX` at the deployed
protocol with error `εA εC εX`. -/
theorem jDeployed_runSoundX_A
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    JRunSoundX R (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) E Jrel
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
        ∨ ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
              (A.runLog G).1.1 (A.runLog G).1.2 = true
            ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
            ∧ ¬ JRelX R (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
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

/-- **`εA` in D105's form**: with the census at its evaluated parts (`QUnitsJ`: joint first rung and later rungs),
`εA q ≤ q·2^-100 + 2^-95 + εX q` for every `q`. -/
theorem εA_le (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (q : ℕ) : εA εC εX q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εX q := by
  by_cases hq : q < 2 ^ 100
  · rw [εA, if_pos hq]
    refine add_le_add ?_ le_rfl
    calc (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ + εC q
        ≤ ((q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ)
          + (((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
            + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ + 0)) := by
          rw [add_zero]
          exact add_le_add le_rfl (hC q)
      _ ≤ εJTq q + 0 := totJTq_le q q le_rfl 0
      _ = εJTq q := add_zero _
      _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := εJTq_le_d105 q
  · rw [εA, if_neg hq]
    have hq' : 2 ^ 100 ≤ q := Nat.le_of_not_lt hq
    have h1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
      calc (1 : ℝ≥0∞) = ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_pow]
        _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := mul_le_mul_left (Nat.cast_le.mpr hq') _
    exact h1.trans (le_self_add.trans le_self_add)

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS AT AN ADAPTIVELY CHOSEN STATEMENT**: `KnowledgeSound` at
`q·2^-100 + 2^-95 + εX q`, from the per-prover data and the census at its evaluated parts. -/
theorem jDeployed_knowledgeSound_A
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εX q) :=
  jDeployed_knowledgeSound_of_runSoundX Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel _
    (fun q A hA => (jDeployed_runSoundX_A Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX
      hData q A hA).trans (εA_le εC εX hC q))

/-- **Failure fixture**: at `q = 2^100` the run bound is `1`, so the range split is load-bearing. -/
theorem εA_q100 (εC εX : ℕ → ℝ≥0∞) : εA εC εX (2 ^ 100) = 1 := by
  rw [εA, if_neg (lt_irrefl _)]

end Deployed

/-! ## Non-vacuity -/

/-- The component's non-vacuity: beyond the old `2^64` limit, at `q = 2^70`, the D105 bound with no extraction error
is strictly below `1`; at `2^100` the run bound is `1` (`εA_q100`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := 2 ^ 64 < q ∧ q < 2 ^ 100
  honestAccepts q := (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + 0 < 1
    ∧ εA (fun _ => 0) (fun _ => 0) (2 ^ 100) = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨QRangeJ.fxQa, ⟨by norm_num [QRangeJ.fxQa], by norm_num [QRangeJ.fxQa]⟩, ?_, εA_q100 _ _⟩
  rw [add_zero]
  exact QRangeJ.fx_bound_lt_one

end ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ
