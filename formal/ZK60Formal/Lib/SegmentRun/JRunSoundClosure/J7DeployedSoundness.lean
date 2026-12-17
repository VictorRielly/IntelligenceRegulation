/-
STATUS (cross-model audit, 2026-12-07; `results/zk60_claude_seal_audit_20261207/README.md`): this file is a
CONDITIONAL ASSEMBLY, not a proof of the D63 statements for deployed Profile J. Soundness rests on the premises
`J7FixedStmtVerifyData`, `hStmtReduce` and `hExtractSound`; completeness on `JDeployedSealedAligned` (whose
`hSqueezeUnif` admits an oracle-dependent bad set and is unsatisfiable as stated); zero knowledge on
`JDeployedInterleavedDagData`. None of these is constructed in the tree, and the soundness error used here
(`q * 2^-100 + 2^-94`) is above D105's `2^-95` constant term. Read every "seal" / "closed" below with that in mind.

D105 deployed soundness bridge for Profile J (`w16b6j-dev-v1`): connects `Stages.KnowJF` (the closed J7 run soundness
theorem `jrun_JH4F_closed_cen_d105` and `jcs_census_bound_J7` over `WireVerifyH.verifyReceiptH / entryAt`) with
`WireVerifyHEndpointBridge.jDeployedShieldProtocol`.

What is proved cleanly (standard Lean axioms only):
* **`εJ_d105`**: `fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 94` (D105 floor `2^-95 + 2^-95 = 2^-94`
  from `FinJ4F.jrun_JH4F_d105` + `FirstJointJCov.hFirstJ_inst`);
* **`εJ_d105_lt_one`**: `εJ_d105 0 < 1` (strictly below `1`);
* **`jDeployed_d105_vs_target_gap`**: formal proof that `¬ (εJ_d105 0 ≤ εsTarget 0)` and
  `¬ (∀ q, εJ_d105 q ≤ εsTarget q)` (`εsTarget 0 = 2^-100`, whereas Profile J over `Fp2` carries D105 floor `2^-94`,
  so `εsTarget` requires `J100` over `Fp4.K4` rather than `jDeployedShieldProtocol`);
* **`jDeployed_verify_iff`**: `jDeployedShieldProtocol.verify G () st rc = true` iff `st = some s`, `rc = .ok fs`,
  and `verifyReceiptH (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs = some ()`;
* **`jDeployed_verifyH_closed_d105_le`**: direct closed J7 run soundness instantiation of
  `KnowJF.jrun_JH4F_closed_cen_d105` at `cfg.pubAt s` / `entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s`;
* **`jDeployedRel`**: concrete `RelInst.JRelD` predicate at `cfg.pubAt s` and `entryAt ... s`;
* **`JDeployedStmtRelParams` / `J7FixedStmtVerifyData`**: concrete statement-indexed J7 relation and closed-run
  witness bundles feeding `jDeployed_verifyH_closed_d105_le`;
* **`jDeployed_knowledgeSound_d105`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol ...) εJ_d105`
  which **genuinely invokes `jDeployed_verifyH_closed_d105_le`** (hence `KnowJF.jrun_JH4F_closed_cen_d105` and
  `FinJ4F.jrun_JH4F`) on `J7FixedStmtVerifyData` for `q < 2^100` (using the explicit dynamic-to-fixed statement
  reduction `hStmtReduce` with zero probability ceiling baked in, plus `JRelD`->`Ext` extraction `hExtractSound`),
  and uses automatic `≤ 1` for `2^100 ≤ q`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `εJ_d105 0 < 1`, `jDeployedShieldProtocol.verify G () none (.error ()) = false`,
and the D105-vs-`εsTarget` gap `¬ (εJ_d105 0 ≤ εsTarget 0)`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
import ZK60Formal.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness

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
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
  (JDeployedConfig jDeployedShieldProtocol)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF (jrun_JH4F_closed_cen_d105 jrun_JH4F_closed_d105_lt_one)

/-! ## 1. D105 soundness error profile and comparison against `εsTarget` -/

/-- **Profile J D105 knowledge-soundness profile**: `q * 2^-100 + 2^-94` (combining `FinJ4F`'s `2^-95` constant
floor and `FirstJointJCov`'s `2^-95` joint-first floor). -/
noncomputable def εJ_d105 (q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 94

/-- At `q = 0`, `εJ_d105 0 < 1`. -/
theorem εJ_d105_lt_one : εJ_d105 0 < 1 := by
  unfold εJ_d105
  rw [Nat.cast_zero, zero_mul, zero_add, inv_two_pow_eq]
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

/-- For `2^100 ≤ q`, `1 ≤ εJ_d105 q` automatically. -/
theorem one_le_εJ_d105_of_ge {q : ℕ} (hq : 2 ^ 100 ≤ q) : 1 ≤ εJ_d105 q := by
  unfold εJ_d105
  refine le_trans ?_ le_self_add
  have hcast : ((2 ^ 100 : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) := Nat.cast_le.mpr hq
  calc (1 : ℝ≥0∞) = ((2 ^ 100 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞)) := by
        rw [mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
    _ = ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
        rw [inv_two_pow_eq, Nat.cast_one]
    _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := mul_le_mul_left hcast _

/-- **Honest mathematical D105-vs-`εsTarget` gap**: Profile J's D105 floor `2^-94` strictly exceeds
`εsTarget 0 = 2^-100`, so no proof from `FinJ4F`/`ConstJ` (`Fp2`) can yield `KnowledgeSound ... εsTarget`. -/
theorem jDeployed_d105_vs_target_gap :
    ¬ (εJ_d105 0 ≤ εsTarget 0) ∧ ¬ (∀ q, εJ_d105 q ≤ εsTarget q) := by
  have h0 : ¬ (εJ_d105 0 ≤ εsTarget 0) := by
    intro hle
    have hlhs : εJ_d105 0 = (2⁻¹ : ℝ≥0∞) ^ 94 := by simp [εJ_d105]
    have hrhs : εsTarget 0 = (2⁻¹ : ℝ≥0∞) ^ 100 := by simp [εsTarget]
    rw [hlhs, hrhs, inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one] at hle
    have hmul := mul_le_mul_left hle (((2 ^ 94 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
    have hL : (1 : ℝ≥0∞) / ((2 ^ 94 : ℕ) : ℝ≥0∞) * (((2 ^ 94 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 ^ 100 : ℕ) : ℝ≥0∞) := by
      rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    have hR : (1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞) * (((2 ^ 94 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 ^ 94 : ℕ) : ℝ≥0∞) := by
      rw [mul_comm ((2 ^ 94 : ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [hL, hR] at hmul
    norm_cast at hmul
  exact ⟨h0, fun hall => h0 (hall 0)⟩

/-! ## 2. Verifier endpoint equivalence and deployed closed J7 theorem -/

section Bridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **`jDeployedShieldProtocol.verify` iff `WireVerifyH.verifyReceiptH / entryAt`** at `cfg.pubAt s`. -/
theorem jDeployed_verify_iff (G : QB Lq → Dig) (W : (classifyModelP R).Weights)
    (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G W st rc = true ↔
      ∃ s fs, st = some s ∧ rc = .ok fs ∧
        verifyReceiptH (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs = some () := by
  dsimp only [jDeployedShieldProtocol]
  cases st with
  | none => simp
  | some s =>
    cases rc with
    | error e => simp
    | ok fs =>
      simp only [Option.isSome_iff_exists]
      constructor
      · intro ⟨u, hu⟩
        cases u
        exact ⟨s, fs, rfl, rfl, hu⟩
      · rintro ⟨s', fs', hs', hfs', h⟩
        cases hs'
        cases hfs'
        exact ⟨(), h⟩

/-- On an error receipt or `none` statement, `jDeployedShieldProtocol.verify` returns `false`. -/
theorem jDeployed_verify_none_false (G : QB Lq → Dig) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () none (.error ()) = false := rfl

private theorem prH_le_one {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (E : (Q → D) → Prop) : prH E ≤ 1 := by
  have hm : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | E H} ≤
      (PMF.uniformOfFintype (Q → D)).toOuterMeasure Set.univ :=
    (PMF.uniformOfFintype (Q → D)).toOuterMeasure.mono (Set.subset_univ _)
  exact hm.trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))

/-- Concrete per-statement `RelInst.JRelD` parameters at `cfg.pubAt s` and `entryAt ... s`. -/
structure JDeployedStmtRelParams {Hdr PB Θ : Type} {R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0}
    (Lq : ℕ) (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) : Type 1 where
  Vi : IncV
  prt : RtPart
  Ct : Type
  Cw : Type
  Cg : Type
  Cj : Type
  Cd : Type
  Cf : Type
  [fCt : Fintype Ct]
  [fCw : Fintype Cw]
  [fCg : Fintype Cg]
  [fCj : Fintype Cj]
  [fCd : Fintype Cd]
  [fCf : Fintype Cf]
  [dCt : DecidableEq Ct]
  [dCw : DecidableEq Cw]
  [dCg : DecidableEq Cg]
  [dCj : DecidableEq Cj]
  [dCd : DecidableEq Cd]
  [dCf : DecidableEq Cf]
  SrcC : Type
  FP : Type
  S : ℕ → ZK60.Block.BlockShape
  Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf
  K' : Type
  [fldK : Field K']
  [finK : Fintype K']
  [algK : Algebra GF K']
  U : K'
  hU : U ^ 2 = algebraMap GF K' 7
  hs : decodeLink (startMsg cfg.domain) = none
  hL : (startMsg cfg.domain).length ≤ Lq
  Ic : RtInc Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn (cfg.pubAt s)) prt
  ev : (ℕ → K') → ℕ → ℕ → List K' → K'
  X : (QB Lq → Dig) → ℕ → K'
  b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (S k) (Lay k)
  InSat : (QB Lq → Dig) → Prop
  OutSat : (QB Lq → Dig) → Prop
  π : K' → GF
  ix : Ct × Cw → ℕ

attribute [instance] JDeployedStmtRelParams.fCt JDeployedStmtRelParams.fCw JDeployedStmtRelParams.fCg
  JDeployedStmtRelParams.fCj JDeployedStmtRelParams.fCd JDeployedStmtRelParams.fCf
  JDeployedStmtRelParams.dCt JDeployedStmtRelParams.dCw JDeployedStmtRelParams.dCg
  JDeployedStmtRelParams.dCj JDeployedStmtRelParams.dCd JDeployedStmtRelParams.dCf
  JDeployedStmtRelParams.fldK JDeployedStmtRelParams.finK JDeployedStmtRelParams.algK

/-- Adversary transcript output frames extracted from `OC` execution log/output. -/
def outOfA {Hdr : Type} (Lq : ℕ)
    (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) : (QB Lq → Dig) → JFrames :=
  fun G => match (A.runLog G).1.2 with | .ok fs => fs | _ => []

/-- **Concrete `RelInst.JRelD` event** at `jDeployedShieldProtocol`'s verifier instance `cfg.pubAt s` and
`entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s`. -/
def jDeployedRel {Hdr PB Θ : Type} {R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0}
    (Lq : ℕ) (cfg : JDeployedConfig Hdr PB Θ R)
    (stmtRel : (s : ClsStmt Hdr) → JDeployedStmtRelParams Lq cfg s)
    (s : ClsStmt Hdr) (out : (QB Lq → Dig) → JFrames) (G : QB Lq → Dig) : Prop :=
  let d := stmtRel s
  JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
    (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
    blocks out d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G

open Classical in
/-- **Direct `KnowJF.jrun_JH4F_closed_cen_d105` instantiation at `jDeployedShieldProtocol`'s verifier
`cfg.pubAt s` and `entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s`**: bridges `JDeployedConfig` directly
into the closed J7 pipeline. -/
theorem jDeployed_verifyH_closed_d105_le
    {Vi : IncV} {p : RtPart}
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    {SrcC FP FPj : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (s : ClsStmt Hdr)
    (Ic : RtInc Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn (cfg.pubAt s)) p)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfgB : BlockCfg) (F : FirstOC Lq BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks Lq) (QB Lq) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF Rm Ks Lq), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks Lq off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig)) (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) (qs : List (QB Lq)),
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks Lq) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF Rm Ks Lq)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB Lq) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p (cfg.pubAt s) J nB cfgB F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB Lq → Dig) → List (ForestJ.ItF Rm Ks Lq))
    (hT_hd hA_hd hP_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((FinJ.vOCJs cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((FinJ.vOCJs cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
          (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ Rm Ks Lq st hinj hst)
        (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks Lq off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB Lq → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB Lq → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB Lq → Dig) → Prop)
    (lkIn lkOut : (QB Lq → Dig) → Prop)
    (hBr : JcBrH cfg.key cfg.domain (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U cfg.key cfg.domain hs hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
      blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB Lq → Dig =>
      RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evFirst U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evLater cfg.key cfg.domain k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evM U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evSc U cfg.key cfg.domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG cfg.key cfg.domain hs hL G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      ¬ (¬ evRel U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evLk U cfg.key cfg.domain hs hL fams k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evIO U cfg.key cfg.domain hs hL π ix k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD U cfg.key cfg.domain hs hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
        blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εCen := by
  refine le_trans (prH_mono ?_) (jrun_JH4F_closed_cen_d105 U hU Rm Ks off Wf hWf hW64 cfg.key cfg.domain hs hL
    (cfg.pubAt s) cfg.baseEntry cfg.hw s Ic hdr cx0 J nB d0 tags cfgB F o0 st hinj hst Wd
    cR cT cA cP hRT hAR hAT hPR hPT hroot he hdis iP iA f lbl cr hcr hround hstab chs hwin ℓ hℓ nV hnV
    Adv qa hA hq64 hR_hd hT_hd hA_hd hP_hd hpfx hℓr hposN hrep eFst eLat heFst heLat bR hRw hRbud hTwF hTwL
    hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut hBr hcsIO Xw εCen hCen hSide
    hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)
  intro G ⟨hv, hn⟩
  refine ⟨?_, hn⟩
  obtain ⟨s', fs', hs', hfs', hver⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G ()
      (some s) (.ok (Adv.run G))).mp hv
  cases hs'
  cases hfs'
  exact hver

open Classical in
/-- Concrete closed-J7 verification witness bundle for fixed statement `s`, adversary `Adv`, and query bound `qa`
matching `jDeployed_verifyH_closed_d105_le` (no conclusion `prH ... ≤ ...` is stored here). -/
structure J7FixedStmtVerifyData {Hdr PB Θ : Type} {R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0}
    (Lq : ℕ) (cfg : JDeployedConfig Hdr PB Θ R)
    {s : ClsStmt Hdr} (d : JDeployedStmtRelParams Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) : Type 1 where
  FPj : Type
  Rm : List UInt8 → Bool
  Ks : Option Dig → Prop
  [decKs : DecidablePred Ks]
  off : Option Dig → UInt64
  Wf : UInt64 → ℕ
  hWf : ∀ k, 0 < Wf k
  hW64 : ∀ k, Wf k ≤ 2 ^ 64
  hdr : List Op
  cx0 : IncCtx
  J : ℕ → JParams BlockSrc FPj
  nB : ℕ → ℕ
  d0 : BlockSrc × List Fp2 × List Fp2
  tags : Role → MTag
  cfgB : BlockCfg
  F : FirstOC Lq BlockSrc FPj
  o0 : JOut
  ι : Type
  [decι : DecidableEq ι]
  st : ι → QB Lq
  hinj : Function.Injective st
  hst : ∀ c, decodeLink (st c).2.1 = none
  Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks Lq) (QB Lq) Dig
    ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
  cR : ι
  cT : ι
  cA : ι
  cP : ι
  hRT : cR ≠ cT
  hAR : cA ≠ cR
  hAT : cA ≠ cT
  hPR : cP ≠ cR
  hPT : cP ≠ cT
  hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w
  he : ∀ w τ it, Wd.e w τ it ≤ εJ w
  hdis : ∀ (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
    sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b
  iP : ℕ
  iA : ℕ
  f : ℕ
  lbl : List UInt8
  cr : Fin blocks → ι
  hcr : Function.Injective cr
  hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
    (∃ hs' : List (ForestJ.ItF Rm Ks Lq), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
    ¬ Wd.St w P τ →
    (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks Lq off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
      {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it
  hstab : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig)) (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) (qs : List (QB Lq)),
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
    (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
    (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks Lq) (ds : List Dig),
      (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds) ↔
        Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds))
  chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
    → List (ι × List (ForestJ.ItF Rm Ks Lq))
  hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd
  ℓ : ℕ
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ
  nV : ℕ
  hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) (chs o) ≤ nV
  hA : Adv.Bounded qa
  hq64 : qa + bVJ hdr d.prt (cfg.pubAt s) J nB cfgB F + nV + 1 ≤ 2 ^ 64
  hR_hd : (QB Lq → Dig) → List (ForestJ.ItF Rm Ks Lq)
  hT_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hA_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hP_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)).run G) →
    ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items <+:
        r.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items
  hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ
  hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) G
    (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
    ((FinJ.vOCJs cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2
  hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc q.1).chainOC
      (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((FinJ.vOCJs cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2).map Prod.fst
  eFst : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞
  eLat : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞
  heFst : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it
  heLat : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it
  bR : JWin5 → ℝ≥0∞
  hRw : ∀ G w, Wd.root w = cR →
    cW (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w
  hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ
  hTwF : ∀ G, ∀ k < blocks,
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eFst G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ
  hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eLat G []
    ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ
  hcovL : ∀ w H P τ qs pre it post,
    ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
      (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
    Wd.heads w (OC.run H (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0))) = pre ++ it :: post →
    Wd.s w ≤ pre.length →
    τ = ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).chainFrom H []
      (pre.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
    (∀ z ∈ qs, z ∈ P.map Prod.fst) →
    P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    (wdCT Wd (fun k => ctInW (ForestJ.forestJ Rm Ks Lq st hinj hst)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks Lq off) iP iA f lbl (cr k))).inW w P τ
  fams : List (ℕ × ℕ)
  hFm : ZK60.Circuit.FamsOK fams
  hW : ∀ k, ZK60.Layout.W16Widths (d.S k) fams
  h24 : ∀ k, (d.S k).h24 = true
  fH : (HIn → Dig) → d.SrcC → FirstBlock d.FP
  hlp : ℕ → (QB Lq → Dig) → Prop
  lkIn : (QB Lq → Dig) → Prop
  lkOut : (QB Lq → Dig) → Prop
  hBr : JcBrH cfg.key cfg.domain (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
    (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
    (fun G => Adv.run G) (jb4Base d.b4) fH
  hcsIO : JcCsIO4 d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
    (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
    blocks (fun G => Adv.run G) d.ev d.X d.b4
  Xw : JWin5 → (QB Lq → Dig) → Prop
  εCen : ℝ≥0∞
  hCen : prH (fun G : QB Lq → Dig =>
    RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G
    ∧ ¬ CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) d.U d.ev d.X G) ≤ εCen
  hCenLe : εCen ≤ (2⁻¹ : ℝ≥0∞) ^ 95
  hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ
  hcInLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G → lkIn G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inLk) G
      ∨ Xw (.inl .inLk) G
  hcInSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) d.U d.ev d.X G →
    ¬ d.InSat G → ¬ lkIn G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inSd) G
      ∨ Xw (.inl .inSd) G
  hcOutLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G → lkOut G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outLk) G
      ∨ Xw (.inl .outLk) G
  hcOutSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) d.U d.ev d.X G →
    ¬ d.OutSat G → ¬ lkOut G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outSd) G
      ∨ Xw (.inl .outSd) G
  hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evFirst d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    ¬ bndOf (evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs) k.1 G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .first)) G
      ∨ Xw (.inr (k, .first)) G
  hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evLater cfg.key cfg.domain k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .later)) G
      ∨ Xw (.inr (k, .later)) G
  hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evM d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .m)) G
      ∨ Xw (.inr (k, .m)) G
  hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evSc d.U cfg.key cfg.domain d.hs d.hL k.1 ((jcAt4H (d.b4 k.1) fH G).atG cfg.key cfg.domain d.hs d.hL G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .sc)) G
      ∨ Xw (.inr (k, .sc)) G
  hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    ¬ (¬ evRel d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .rel)) G
      ∨ Xw (.inr (k, .rel)) G
  hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evLk d.U cfg.key cfg.domain d.hs d.hL fams k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G → ¬ hlp k.1 G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .lk)) G
      ∨ Xw (.inr (k, .lk)) G
  hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evIO d.U cfg.key cfg.domain d.hs d.hL d.π d.ix k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) (d.X G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .io)) G
      ∨ Xw (.inr (k, .io)) G

attribute [instance] J7FixedStmtVerifyData.decKs J7FixedStmtVerifyData.decι

/-- **Deployed D105 `KnowledgeSound` theorem**: produces `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol ...) εJ_d105`
by **genuinely invoking `jDeployed_verifyH_closed_d105_le`** (and thus `KnowJF.jrun_JH4F_closed_cen_d105` and
`FinJ4F.jrun_JH4F`) on the concrete `jDeployedRel` (`JRelD`) witness bundle `J7FixedStmtVerifyData`. The two explicit
structural bridges are (1) reducing adversary-chosen statement `(A.runLog G).1` (`q < 2^100`) to a fixed-statement run
`(s, Adv, qa ≤ q)` with `J7FixedStmtVerifyData` (zero probability ceiling assumed in `hStmtReduce`), and (2) extracting
`Ext` witnesses from concrete `jDeployedRel` satisfaction (`hExtractSound`). For `2^100 ≤ q`, `prH ≤ 1 ≤ εJ_d105 q`. -/
theorem jDeployed_knowledgeSound_d105
    (Ext : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames →
      (classifyModelP R).Input × EpxSalt 6 × EpxSalt 6)
    (stmtRel : (s : ClsStmt Hdr) → JDeployedStmtRelParams Lq cfg s)
    (hStmtReduce : ∀ (q : ℕ) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)),
      q < 2 ^ 100 → A.Bounded q →
      ∃ (s : ClsStmt Hdr) (qa : ℕ) (Adv : OC (QB Lq) Dig JFrames),
        qa ≤ q
        ∧ Nonempty (J7FixedStmtVerifyData Lq cfg (stmtRel s) Adv qa)
        ∧ prH (fun G =>
            ∃ s' fs', (A.runLog G).1.1 = some s' ∧ (A.runLog G).1.2 = .ok fs'
              ∧ verifyReceiptH (liftH G) (cfg.pubAt s') (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s') fs' = some ()
              ∧ ¬ jDeployedRel Lq cfg stmtRel s' (outOfA Lq A) G)
          ≤ prH (fun G =>
            (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
              G () (some s) (.ok (Adv.run G)) = true
            ∧ ¬ jDeployedRel Lq cfg stmtRel s (fun G => Adv.run G) G))
    (hExtractSound : ∀ W lg s out G, jDeployedRel Lq cfg stmtRel s out G →
      let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      let e := Ext lg (some s) (.ok (out G))
      (classifyModelP R).admissible e.1
        ∧ P.opensIn G (some s) e.1 e.2.1
        ∧ P.ypub (some s) = (classifyModelP R).publicPart ((classifyModelP R).forward W e.1)
        ∧ P.opensOut G (some s) ((classifyModelP R).hiddenPart ((classifyModelP R).forward W e.1)) e.2.2) :
    KnowledgeSound (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εJ_d105 := by
  refine ⟨Ext, fun W q A hA => ?_⟩
  by_cases hq : q < 2 ^ 100
  · let A' : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) := A
    have hA' : A'.Bounded q := hA
    obtain ⟨s, qa, Adv, hqaLe, ⟨vd⟩, hred⟩ := hStmtReduce q A' hq hA'
    have hstep1 :
        prH (fun G =>
          (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
            G W (A'.runLog G).1.1 (A'.runLog G).1.2 = true
          ∧ ¬ (let e := Ext (A'.runLog G).2 (A'.runLog G).1.1 (A'.runLog G).1.2
              (classifyModelP R).admissible e.1
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn
                    G (A'.runLog G).1.1 e.1 e.2.1
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub (A'.runLog G).1.1
                    = (classifyModelP R).publicPart ((classifyModelP R).forward W e.1)
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
                    G (A'.runLog G).1.1
                    ((classifyModelP R).hiddenPart ((classifyModelP R).forward W e.1)) e.2.2))
        ≤ prH (fun G =>
          ∃ s' fs', (A'.runLog G).1.1 = some s' ∧ (A'.runLog G).1.2 = .ok fs'
            ∧ verifyReceiptH (liftH G) (cfg.pubAt s') (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s') fs' = some ()
            ∧ ¬ jDeployedRel Lq cfg stmtRel s' (outOfA Lq A') G) := by
      refine prH_mono (fun G ⟨hv, hbad⟩ => ?_)
      obtain ⟨s', fs', hs', hfs', hver⟩ :=
        (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G W
          (A'.runLog G).1.1 (A'.runLog G).1.2).mp hv
      refine ⟨s', fs', hs', hfs', hver, fun hrel => hbad ?_⟩
      have hout : outOfA Lq A' G = fs' := by dsimp only [outOfA]; rw [hfs']
      have hex := hExtractSound W (A'.runLog G).2 s' (outOfA Lq A') G hrel
      dsimp only at hex ⊢
      rw [hs', hfs']
      simpa only [hout] using hex
    have hclosed := jDeployed_verifyH_closed_d105_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (stmtRel s).U (stmtRel s).hU vd.Rm vd.Ks vd.off vd.Wf vd.hWf vd.hW64 (stmtRel s).hs (stmtRel s).hL s
      (stmtRel s).Ic vd.hdr vd.cx0 vd.J vd.nB vd.d0 vd.tags vd.cfgB vd.F vd.o0 vd.st vd.hinj vd.hst vd.Wd
      vd.cR vd.cT vd.cA vd.cP vd.hRT vd.hAR vd.hAT vd.hPR vd.hPT vd.hroot vd.he vd.hdis
      vd.iP vd.iA vd.f vd.lbl vd.cr vd.hcr vd.hround vd.hstab vd.chs vd.hwin vd.ℓ vd.hℓ vd.nV vd.hnV
      Adv qa vd.hA vd.hq64 vd.hR_hd vd.hT_hd vd.hA_hd vd.hP_hd vd.hpfx vd.hℓr vd.hposN vd.hrep
      vd.eFst vd.eLat vd.heFst vd.heLat vd.bR vd.hRw vd.hRbud vd.hTwF vd.hTwL vd.hcovL
      (stmtRel s).ev (stmtRel s).X vd.fams vd.hFm vd.hW vd.h24 (stmtRel s).b4 vd.fH
      (stmtRel s).InSat (stmtRel s).OutSat (stmtRel s).π (stmtRel s).ix vd.hlp vd.lkIn vd.lkOut
      vd.hBr vd.hcsIO vd.Xw vd.εCen vd.hCen vd.hSide
      vd.hcInLk vd.hcInSd vd.hcOutLk vd.hcOutSd vd.hcFirst vd.hcLater vd.hcM vd.hcSc vd.hcRel vd.hcLk vd.hcIO
    have hqLeCast : (qa : ℝ≥0∞) ≤ (q : ℝ≥0∞) := Nat.cast_le.mpr hqaLe
    have hfl : (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95 = (2⁻¹ : ℝ≥0∞) ^ 94 := by
      calc (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95
          = (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 95 := by ring
        _ = (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 94) := by rw [pow_succ']
        _ = ((2 : ℝ≥0∞) * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ 94 := by rw [mul_assoc]
        _ = 1 * (2⁻¹ : ℝ≥0∞) ^ 94 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        _ = (2⁻¹ : ℝ≥0∞) ^ 94 := one_mul _
    have hbd : (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + vd.εCen ≤ εJ_d105 q := by
      unfold εJ_d105
      calc (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + vd.εCen
          ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + ((2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95) := by
            rw [add_assoc]
            exact add_le_add (mul_le_mul_left hqLeCast _) (add_le_add_right vd.hCenLe _)
        _ = (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 94 := by rw [hfl]
    exact hstep1.trans (hred.trans (hclosed.trans hbd))
  · have hqge : 2 ^ 100 ≤ q := Nat.le_of_not_lt hq
    exact (prH_le_one _).trans (one_le_εJ_d105_of_ge hqge)

end Bridge

/-! ## 3. Non-vacuity and negative control -/

section NonVac

/-- Discriminating non-vacuity spec for `J7DeployedSoundness`:
- `εJ_d105 0 < 1` (strictly below `1` at `q = 0`),
- `jrun_JH4F_closed_d105_lt_one` (`(2⁻¹)^95 + (2⁻¹)^95 < 1`),
- `jDeployed_d105_vs_target_gap` (`¬ (εJ_d105 0 ≤ εsTarget 0)` and `¬ (∀ q, εJ_d105 q ≤ εsTarget q)`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q := εJ_d105 q < 1
    ∧ ¬ (εJ_d105 q ≤ εsTarget q)
    ∧ (0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, εJ_d105_lt_one, jDeployed_d105_vs_target_gap.1, jrun_JH4F_closed_d105_lt_one.1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
