/-
Route (b1), D110, piece [D], `D2`, item `T` / `hterm` (first lemma, OUT-C): J's OUT-C claim reader at an ACCEPTED
run's sample is the input half's reader `outcCsL R (outWit ..) (outRndL1 ..)` at the Level-1 coins the run carries.

The run's sample (`dSampleStatic .. x cs`) builds OUT-C's tables from the OUT-C witness at the instance's statement and
the OUT-C randomness of the v2 draws `jInstallFullSaltedDrawsS dBase cs`. Those draws differ from the input half's
`drL1 dBase l2₀ ω₁` only in fields OUT-C's reader does not read:
* the Level-2 `M` coins (`mA`, `mBRe`, `mBIm`, `mURe`, `mUIm`, `mSalts`: the reader reads only the `A` / `H` tables,
  `outcCsL_l2`);
* the tower salts and the source pads (they are joint / compact block fields, not OUT-C fields: `.output` of the run's
  draws is `jOutcCoinsToRand` of the endpoint coins and the segment-`27` Level-2 coins, by `rfl`).
The witness at the instance's statement and the witness at `R` give the same reader (`outcCsL_stmt`, by `subst` on a
generic equation; no concrete statement is unfolded).

* `outcCsL_l2`, `outcCsL_stmt` (generic);
* `incCsL_l2`; **`jInAssign_run`**: the same for IN-C's reader (commitments other than `.out`; the selected lane's
  `.out` word is the plane terminal), with the token coins and IN-C `A` / `H` coins of `ω₁`;
* **`jOutAssign_run`**: J's OUT-C reader at the run's sample equals `outcCsL R (outWit ..) (outRndL1 dBase l2₀ ω₁)`
  at every history, commitment and claim, for every `ω₁` whose endpoint coins are the run's (`ω₁.1 = cs.1.1.1`; the
  transport `jL1CoinsEquiv` keeps them), at every `l2₀`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `OutcV.bga` reads `γ` from the first head draw; failure control
(`nonVacuity_discriminates`): `β` is not read (it is `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2OutF

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2RdO

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ (outcCsL)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jOutAssign jInAssign)
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ (incCsL)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec jOutcCoinsToRand jIncCoinsToRand
  jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic dSampleStatic JAdmInput verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (dInst_stmt incRndL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outWit outRndL1)

/-! ## 1. Generic -/

/-- **OUT-C's legacy reader does not read the `M` coins** (the segment-`27` Level-2 coins). -/
theorem outcCsL_l2 (Rp : ClassifyRunPublicP shieldS0) {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x)
    (ah : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 l2' : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (gamma alpha : Fp2) :
    outcCsL Rp w (jOutcCoinsToRand ah l2) gamma alpha = outcCsL Rp w (jOutcCoinsToRand ah l2') gamma alpha :=
  rfl

/-- The reader at the extracted witness depends on the statement only through its value. -/
theorem outcCsL_stmt (Rp₁ Rp₂ : ClassifyRunPublicP shieldS0) (h : Rp₁ = Rp₂) (hOut₁ : Rp₁.out.Valid)
    (hOut₂ : Rp₂.out.Valid) (x : shieldS0.Tok → ℕ) (hx₁ : (classifyModelP Rp₁).admissible x)
    (hx₂ : (classifyModelP Rp₂).admissible x) (rnd : OutcRand) (gamma alpha : Fp2) :
    outcCsL Rp₁ (outcWitness_of_adm Rp₁ hOut₁ x hx₁) rnd gamma alpha =
      outcCsL Rp₂ (outcWitness_of_adm Rp₂ hOut₂ x hx₂) rnd gamma alpha := by
  subst h
  rfl

/-- **IN-C's legacy reader does not read the `M` coins** (the segment-`0` Level-2 coins). -/
theorem incCsL_l2 (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (ed : Dig) (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6)
    (base : ZK60.HonestShieldU1.IncRandU1) (ah : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 l2' : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (ch : List Fp2) :
    incCsL tag Rp ed x epR (jIncCoinsToRand base ah l2).toR13 ch =
      incCsL tag Rp ed x epR (jIncCoinsToRand base ah l2').toR13 ch :=
  rfl

/-! ## 2. J's OUT-C reader at an accepted run's sample -/

section Run

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung}
  {tB' : Fin blocks → JBlkTailChain}

/-- **J's OUT-C reader at the run's sample is the input half's reader** at every `ω₁` carrying the run's endpoint
coins, at every history, commitment and claim: it reads no `M` coin, tower salt or source pad. -/
theorem jOutAssign_run (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB') (hω : ω₁.1 = cs.1.1.1) (hist : Hist) (c : Block.Cm)
    (z : Block.ZClaim) :
    jOutAssign (dInstStatic cfg (verdictOf x)) (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) hist c z =
      outcCsL R (outWit hOut (verdictOf x) ⟨x.1, hvOf x⟩) (outRndL1 dBase l2₀ ω₁) hist.gamma hist.alpha c z := by
  have hS : (dInstStatic cfg (verdictOf x)).statement = R := dInst_stmt cfg _
  have hO : (dInstStatic cfg (verdictOf x)).statement.out.Valid := by rw [hS]; exact hOut
  have hx : (classifyModelP (dInstStatic cfg (verdictOf x)).statement).admissible x.1 := by
    rw [hS]; exact ⟨_, hvOf x⟩
  rw [OutcSlotsJ.jOutAssign_agrees (dInstStatic cfg (verdictOf x)) (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs)
    (outcWitness_of_adm (dInstStatic cfg (verdictOf x)).statement hO x.1 hx) (jInstallFullSaltedDrawsS dBase cs).output
    rfl (fun _ => rfl) hist c z]
  rw [outcCsL_stmt _ R hS hO hOut x.1 hx ⟨_, hvOf x⟩]
  show outcCsL R _ (jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27, by decide⟩)) hist.gamma hist.alpha c z =
    outcCsL R _ (jOutcCoinsToRand ω₁.1.2.2 (l2₀ ⟨27, by decide⟩)) hist.gamma hist.alpha c z
  rw [hω]
  exact congrFun (congrFun (outcCsL_l2 R _ _ _ _ _ _) c) z

/-- **J's IN-C reader at the run's sample is the input half's reader** (`ZkSD2IncF.incAsgL1`'s form) at every `ω₁`
carrying the run's endpoint coins, at every head draw list, history, commitment other than `.out`, and claim: it reads
no `M` coin, tower salt or source pad. -/
theorem jInAssign_run (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB') (hω : ω₁.1 = cs.1.1.1)
    (l2i : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (ch : List Fp2) (hist : Hist) (c : Block.Cm)
    (hc : c ≠ .out) (z : Block.ZClaim) :
    jInAssign (dInstStatic cfg (verdictOf x)) (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) ch hist c z =
      incCsL (dInstStatic cfg (verdictOf x)).stageTag (dInstStatic cfg (verdictOf x)).statement
        (dInstStatic cfg (verdictOf x)).embeddingDigest x.1 (jTeCoinsToEpx ω₁.1.1) (incRndL1 dBase l2i ω₁) ch c z := by
  rw [IncSlotsJ.jInAssign_agrees (dInstStatic cfg (verdictOf x)) (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) ch
    x.1 (jInstallFullSaltedDrawsS dBase cs).token (jInstallFullSaltedDrawsS dBase cs).input.toR13 rfl rfl rfl hist c hc z]
  show incCsL _ _ _ x.1 (jTeCoinsToEpx cs.1.1.1.1) (jIncCoinsToRand dBase.input cs.1.1.1.2.1 (cs.1.2 ⟨0, by decide⟩)).toR13
      ch c z =
    incCsL _ _ _ x.1 (jTeCoinsToEpx ω₁.1.1) (jIncCoinsToRand dBase.input ω₁.1.2.1 l2i).toR13 ch c z
  rw [hω]
  exact congrFun (congrFun (incCsL_l2 _ _ _ _ _ _ _ _ _ _) c) z

end Run

/-! ## 3. Non-vacuity -/

/-- Premise: the head draws are `[a, b]`. Honest: `OutcV.bga` reads `γ = a`, `α = b`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises ch := ch = [Fp2.one, Fp2.zero]
  honestAccepts ch := (OutcV.bga ch).2.1 = Fp2.one ∧ (OutcV.bga ch).2.2 = Fp2.zero

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Fp2.one, Fp2.zero], rfl, rfl, rfl⟩

/-- **Failure control**: `β` is not read from the head draws: it is `0` even when the first draw is `1`. -/
theorem nonVacuity_discriminates : (OutcV.bga [Fp2.one, Fp2.zero]).1 ≠ Fp2.one := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2RdO
