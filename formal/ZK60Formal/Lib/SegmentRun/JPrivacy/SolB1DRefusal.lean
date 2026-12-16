/-
Fixed-answer refusal outputs and total endpoint data on the refused branch.
The rejected branch publishes its header, answer-derived root and verdict;
its receipt contains no private input or prover coins.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1FSModel
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstParams

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DRefusal

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ClsStmt abLabShape shdP_K)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg
  (JAdmInput verdictOf hvOf jRunFixedProg jRunSliceSpecJ jTeRootIdx)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jAccepts_iff)
open ZK60.Lib.SegmentRun.JPrivacy.B1FSModel (jB1FM)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)

/-- Refusal preserves the public statement and discards the receipt. -/
def refusedOutput {Hdr : Type} (hdr : Hdr) (root : Dig) (verdict : ℕ) :
    Option (ClsStmt Hdr) × Except Unit JFrames :=
  (some ⟨hdr, root, verdict⟩, .error ())

section Model

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
  (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)

/-- Only the record projection is reduced, keeping the whole program opaque. -/
theorem model_out (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : Fin Schedule.jZKShape.pts → Dig) :
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v =
      PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v := by
  dsimp only [jB1FM, B1FSModel.modelD_of_slice, B1SliceCore.modelD]

attribute [local irreducible] jRunFixedProg

/-- The statement is fixed even on challenge-refused vectors. -/
theorem model_statement (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : Fin Schedule.jZKShape.pts → Dig) :
    ((jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v).1 =
      some ⟨cfg.hdr, extend v jTeRootIdx, verdictOf x⟩ := by
  rw [model_out Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x cs v]
  exact (jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).hpost
    (fun _ => default) (extend v) trivial

/-- The existing pure acceptance predicate applies to the actual model output. -/
theorem model_accepts_iff (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : Fin Schedule.jZKShape.pts → Dig) :
    jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ↔
      ((jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v).2.isOk = true := by
  rw [model_out Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x cs v]
  exact jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs (fun _ => default) v

/-- Every refused vector has the same output for all coins, at its published verdict. -/
theorem model_refused (v : Fin Schedule.jZKShape.pts → Dig)
    (href : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v =
      refusedOutput cfg.hdr (extend v jTeRootIdx) (verdictOf x) := by
  have hs := model_statement Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x cs v
  have hn := (model_accepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x cs v).not.mp href
  generalize hout : (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v = out at hs hn ⊢
  apply Prod.ext hs
  cases he : out.2 with
  | error e => cases e; rfl
  | ok fs => exact False.elim (hn (by rw [he]; rfl))

/-- A uniform split for every answer vector; no universal acceptance premise. -/
theorem model_split (v : Fin Schedule.jZKShape.pts → Dig) :
    (jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ∧
      ∀ (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB),
        ((jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v).2.isOk = true) ∨
    (¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ∧
      ∀ (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB),
        (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v =
          refusedOutput cfg.hdr (extend v jTeRootIdx) (verdictOf x)) := by
  classical
  by_cases ha : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v
  · exact Or.inl ⟨ha, fun x cs =>
      (model_accepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x cs v).mp ha⟩
  · exact Or.inr ⟨ha, fun x cs =>
      model_refused Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha x cs⟩

/-- Refused outputs agree across private inputs with the same public verdict. -/
theorem model_refused_eq (v : Fin Schedule.jZKShape.pts → Dig)
    (href : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x x' : JAdmInput R) (hver : verdictOf x = verdictOf x')
    (cs cs' : JFullSaltedCoins rJ tJ rB tB) :
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v =
      (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x' cs' v := by
  rw [model_refused Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v href x cs,
    model_refused Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v href x' cs', hver]

/-- Verdict-indexed form used by the unchanged decomposition field. -/
theorem model_refused_at (v : Fin Schedule.jZKShape.pts → Dig)
    (href : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (verdict : ℕ) (x : JAdmInput R) (hx : classifySpecP R x.1 = some verdict)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).out x cs v =
      refusedOutput cfg.hdr (extend v jTeRootIdx) verdict := by
  have hv : verdictOf x = verdict := Option.some.inj ((hvOf x).symm.trans hx)
  rw [model_refused Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v href x cs, hv]

end Model

/-- Reindex valid native standard data; its audit facts do not change. -/
noncomputable def stdReindex {F K X Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {T : PcsTableSpec} {k : ℕ} (D : PcsStdData F K X T k) (f : Y → X) : PcsStdData F K Y T k :=
  ⟨D.E, D.ω, (fun y => D.d (f y)), D.hab, D.hp, D.hE⟩

/-- Reindex both native tables and their H zero-sum proof. -/
noncomputable def ahReindex {F K X Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {S : PcsAHSpec} {ka kh : ℕ} (D : PcsAHData F K X S ka kh) (f : Y → X) : PcsAHData F K Y S ka kh :=
  ⟨D.EA, D.ωA, D.habA, D.hpA, D.hEA, D.EH, D.Z, D.hZadd, D.hZ, D.ωH,
    D.hsH, D.habH, D.hpH, D.hEH, (fun y => D.dA (f y)), (fun y => D.dH (f y)), (fun y => D.hdH (f y))⟩

theorem stdReindex_view {F K X Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {T : PcsTableSpec} {k : ℕ} (D : PcsStdData F K X T k) (f : Y → X) (y : Y) (c : PcsStdCoins F T) :
    (stdReindex D f).view y c = D.view (f y) c := rfl

theorem ahReindex_view {F K X Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {S : PcsAHSpec} {ka kh : ℕ} (D : PcsAHData F K X S ka kh) (f : Y → X) (y : Y) (c : PcsAHCoins F S) :
    (ahReindex D f).view y c = D.view (f y) c := rfl

/-- Valid data for every input type, including an empty verdict fibre.
These data are used only where the output builder discards all views. -/
noncomputable def refusedEndpoints (Dt : Type) : JEndpointPcsData Dt jInstalledEpSpec AstParams.astKs := by
  let base := SolB1DCheckDraws.fixture_native_data
  let y : AdmissibleFor AdmTokSJ.admRunS 0 := ⟨AdmTokSJ.admTokS, AdmTokSJ.admTokS_admissible⟩
  exact ⟨stdReindex (Classical.choice base.1) (fun _ => ()),
    ahReindex (Classical.choice base.2.1) (fun _ => y),
    ahReindex (Classical.choice base.2.2) (fun _ => y)⟩

/-- Totalize accepted endpoint data without assuming every vector accepts. -/
noncomputable def totalEndpoints {V Dt : Type} (accepts : V → Prop)
    (good : ∀ v, accepts v → JEndpointPcsData Dt jInstalledEpSpec AstParams.astKs)
    (v : V) : JEndpointPcsData Dt jInstalledEpSpec AstParams.astKs := by
  classical
  exact if h : accepts v then good v h else refusedEndpoints Dt

theorem totalEndpoints_refused {V Dt : Type} (accepts : V → Prop)
    (good : ∀ v, accepts v → JEndpointPcsData Dt jInstalledEpSpec AstParams.astKs)
    (v : V) (h : ¬ accepts v) : totalEndpoints accepts good v = refusedEndpoints Dt := by
  classical
  simp only [totalEndpoints, dite_eq_right h]

theorem totalEndpoints_accepted {V Dt : Type} (accepts : V → Prop)
    (good : ∀ v, accepts v → JEndpointPcsData Dt jInstalledEpSpec AstParams.astKs)
    (v : V) (h : accepts v) : totalEndpoints accepts good v = good v h := by
  classical
  simp only [totalEndpoints, dite_eq_left h]

/-- Refused outputs are independent of every view supplied to reconstruction. -/
def branchBuild {View Out : Type} (accepts : Prop) [Decidable accepts]
    (good : View → Out) (bad : Out) : View → Out :=
  if accepts then good else fun _ => bad

theorem branchBuild_refused {View Out : Type} {accepts : Prop} [Decidable accepts]
    (good : View → Out) (bad : Out) (h : ¬ accepts) (a b : View) :
    branchBuild accepts good bad a = bad ∧ branchBuild accepts good bad a = branchBuild accepts good bad b := by
  simp [branchBuild, h]

/-- Reconstruction only needs its genuine equality on accepting vectors. -/
theorem branchBuild_decomp {X C View Out : Type} {accepts : Prop} [Decidable accepts]
    (out : X → C → Out) (view : X → C → View) (good : View → Out) (bad : Out)
    (ha : accepts → ∀ x c, out x c = good (view x c))
    (hr : ¬ accepts → ∀ x c, out x c = bad) :
    ∀ x c, out x c = branchBuild accepts good bad (view x c) := by
  intro x c
  by_cases h : accepts
  · simpa only [branchBuild, ite_eq_left h] using ha h x c
  · simpa only [branchBuild, ite_eq_right h] using hr h x c

/-- Two distinct accepted views, used to check that only the refused branch
may discard its argument. -/
def fixtureGood (b : Bool) : Option (ClsStmt Unit) × Except Unit JFrames :=
  refusedOutput () zeroDig (if b then 2 else 0)

theorem fixture_refusal :
    branchBuild False fixtureGood (refusedOutput () zeroDig 1) false = refusedOutput () zeroDig 1 ∧
    branchBuild False fixtureGood (refusedOutput () zeroDig 1) true = refusedOutput () zeroDig 1 := by
  constructor <;> rfl

theorem fixture_accept_discriminates :
    branchBuild True fixtureGood (refusedOutput () zeroDig 1) false ≠
      branchBuild True fixtureGood (refusedOutput () zeroDig 1) true := by
  intro h
  have hn := congrArg (fun z => z.1.map ClsStmt.verdict) h
  change (some 0 : Option ℕ) = some 2 at hn
  cases hn

/-- Refused outputs cannot be equated across distinct published verdicts. -/
theorem fixture_verdict_discriminates :
    refusedOutput () zeroDig 0 ≠ refusedOutput () zeroDig 1 := by
  intro h
  have hn := congrArg (fun z => z.1.map ClsStmt.verdict) h
  change (some 0 : Option ℕ) = some 1 at hn
  cases hn

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b :=
    Nonempty (JEndpointPcsData Unit jInstalledEpSpec AstParams.astKs) ∧
    Nonempty (JEndpointPcsData Empty jInstalledEpSpec AstParams.astKs) ∧
    branchBuild False fixtureGood (refusedOutput () zeroDig 1) b = refusedOutput () zeroDig 1 ∧
    branchBuild False fixtureGood (refusedOutput () zeroDig 1) (!b) = refusedOutput () zeroDig 1 ∧
    branchBuild True fixtureGood (refusedOutput () zeroDig 1) false ≠
      branchBuild True fixtureGood (refusedOutput () zeroDig 1) true ∧
    refusedOutput () zeroDig 0 ≠ refusedOutput () zeroDig 1 ∧
    (B1Tagged.TOC.mrun (fun _ => zeroDig)
      (B1Tagged.TOC.ofOC (QLEpV.checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
        (SolB1DAHData.fixtureClaims 33 3) SolB1DFixedDraws.fixtureTr)) 0 []).1 ≠ .ok ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨false, rfl, ⟨refusedEndpoints Unit⟩, ⟨refusedEndpoints Empty⟩,
    fixture_refusal.1, fixture_refusal.2, fixture_accept_discriminates, fixture_verdict_discriminates,
    SolB1DCheckDraws.fixture_zero_lambda.2⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DRefusal
