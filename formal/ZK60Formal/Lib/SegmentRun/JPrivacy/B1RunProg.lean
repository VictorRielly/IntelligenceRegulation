/-
Whole-run fixed-schedule Profile J v2 prover program (`jRunFixedProg`) for the B1 Fiat-Shamir model.

Composes all six phases of the honest v2 prover into a single static-schedule `PProg`:
1. Token input plane commit (`commitTableFixedProg` at `.inl .te`, depth 11, points `[0 .. 4094]`, root at `4094`);
2. Run statement header (`jHdrFixedProg`, 2 `.dep`s in `jDepFinset` + 7 `.pt`s `[4095 .. 4101]`, tip at `4101`);
3. Joint source plane commit (`commitTowerTreeFixedProg` at `.inr .jointSrc`, depth 20, `[4102 .. 2101252]`, root at `2101252`);
4. Stage `IN-C` (`jIncFixedProg`, `[2101253 .. jBlkBase - 1]`);
5. 26-block chain (`jBlkChainFixedProg 0 26`, `[jBlkBase .. jOutBase - 1]`);
6. Stage `OUT-C` (`jOutcFixedProg`, `[jOutBase .. jRunPts - 1]`).

Establishes:
* `jRunPts_bounds`: exact 194-tree leaf/node counts (`121,702,400` / `121,702,206`) and `jRunPts ≤ jZKShape.pts`;
* `jRunFixedProg_resIndepH`: `PProg.res` is independent of the background oracle `H` (required by `B1DTOC.stripDep`);
* `jRunSliceSpecJ`: whole-run `SliceSpecJ` over static schedule `jRunSchedJ` with all 194 trees pairwise disjoint and
  postcondition `out.1 = some ⟨cfg.hdr, v jTeRootIdx, verdictOf x⟩`;
* `jRunFixedProg_run`: exact unconditional `.run` equality against `DeployedV2.jDeployedShieldProtocolS.prove` for every
  oracle `G`, admissible input `x : JAdmInput R`, and coin tuple `cs : JFullSaltedCoins rJ tJ rB tB`, using only public
  pins (`JConfigPinsS`, `hdom`, `hfit`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageRun
import ZK60Formal.Lib.SegmentRun.JHonest.HAccSJ
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimsRJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1RunProg

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (StgSame ClsStmt ClsHdrW clsStart shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (startOfRC TraceReachableRC)
open ZK60.Lib.SegmentRun.JHonest.StepReadyRJ (shieldPlanRC_step_preserves startOfRC_stateReady)
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (honestInDataR_S)
open ZK60.Lib.SegmentRun.JHonest.OutAttachRJ (outc_source_of_reachableR)
open ZK60.Lib.SegmentRun.JHonest.CensusReadyRJ (commitJointSourceR_totalJ)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (jointSourceRowsOk)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jZKShape_counts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins JTreeId jTreeDepth jLeafSalt jTowerTreeDepth jEndpointMTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2TowerTags jV2StageTranscript jJointOpeningTranscript)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR commitRowsWithR commitJointSourceR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (LocalReadyR partR driveR planStepR algorithmsR shieldConfigR
  shieldPublicR verifyReceiptR verifiedPublicViewR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad shieldPlanRC shieldTraceRC shieldReceiptRC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRun hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hhf_of_pinS hL_of_domS)
open private publish from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. Admissible Input & Static (Oracle-Independent) Instance/Sample -/

section AdmissibleRun

/-- Admissible classifier input (`classifySpecP R tok` returns `some v`). -/
abbrev JAdmInput (R : ClassifyRunPublicP shieldS0) : Type :=
  { tok : shieldS0.Tok → ℕ // (classifySpecP R tok).isSome = true }

/-- The unique verdict of an admissible input. -/
noncomputable def verdictOf {R : ClassifyRunPublicP shieldS0} (x : JAdmInput R) : ℕ :=
  (classifySpecP R x.1).get x.2

theorem hvOf {R : ClassifyRunPublicP shieldS0} (x : JAdmInput R) :
    classifySpecP R x.1 = some (verdictOf x) :=
  (Option.some_get x.2).symm

/-- Static `ShieldInstance` carrying dummy oracle `H` and dummy `tokenRoot` (never read by `fromAdmissible`
or by the fixed-schedule stage `PProg`s). -/
def dInstStatic {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (v : ℕ) : ShieldInstance :=
  { cfg.P₀ with H := fun _ => zeroDig, verdict := v, tokenRoot := zeroDig }

/-- Static oracle-independent `NativeSample`, definitionally equal to `dSampleS` at every oracle `G`. -/
noncomputable def dSampleStatic {Hdr PB Θ : Type}
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) : NativeSample :=
  let P := dInstStatic cfg (verdictOf x)
  let hStmt : P.statement = R := cfg.hStmt₀
  ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
    (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) x.1 (hStmt.symm ▸ hvOf x) (jInstallFullSaltedDrawsS dBase cs)

private theorem fromAdmissible_congr (P₁ P₂ : ShieldInstance)
    (hS : P₁.statement = P₂.statement) (hV : P₁.verdict = P₂.verdict)
    (hE : P₁.embeddingDigest = P₂.embeddingDigest) (hT : P₁.stageTag = P₂.stageTag)
    (hR : ShieldU1Run P₁.statement) (hW : ∀ b ∈ P₁.statement.blks, b.pub.Valid)
    (hIn : P₁.statement.inp.Valid) (hOut : P₁.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P₁.statement tok = some P₁.verdict)
    (d : ShieldSample.Draws) :
    ShieldSample.fromAdmissible P₁ hR hW hIn hOut tok hv d =
      ShieldSample.fromAdmissible P₂ (hS ▸ hR) (hS ▸ hW) (hS ▸ hIn) (hS ▸ hOut) tok (hS ▸ hV ▸ hv) d := by
  cases P₁; cases P₂; dsimp only at hS hV hE hT; subst hS hV hE hT; rfl

theorem dSampleStatic_eq_dSampleS {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    dSampleStatic R hR hWeights hIn hOut cfg dBase x cs =
      dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G cs :=
  fromAdmissible_congr (dInstStatic cfg (verdictOf x)) (dInstS Lq hL20 R cfg x.1 (verdictOf x) G cs)
    rfl rfl rfl rfl (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x.1 (cfg.hStmt₀.symm ▸ hvOf x)
    (jInstallFullSaltedDrawsS dBase cs)

private theorem shieldBad_congr (P₁ P₂ : ShieldInstance) (hS : P₁.statement = P₂.statement) :
    shieldBad P₁ = shieldBad P₂ := by
  unfold shieldBad; rw [hS]

theorem shieldBad_static_eq {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    shieldBad (dInstStatic cfg (verdictOf x)) =
      shieldBad (dInstS Lq hL20 R cfg x.1 (verdictOf x) G cs) :=
  shieldBad_congr _ _ rfl

private theorem shieldConfigR_fields_eq (P₁ P₂ : ShieldInstance)
    (hStmt : P₁.statement = P₂.statement) (hEmb : P₁.embeddingDigest = P₂.embeddingDigest)
    (hEmbF : P₁.embeddingFold = P₂.embeddingFold) (hW : P₁.weightsDigest = P₂.weightsDigest)
    (hV : P₁.verdict = P₂.verdict) (hTag : P₁.stageTag = P₂.stageTag)
    (hInR : P₁.inRow = P₂.inRow) (hIoI : P₁.ioIn = P₂.ioIn)
    (hIoO : P₁.ioOut = P₂.ioOut) (hOutR : P₁.outRow = P₂.outRow)
    (hSD : P₁.statementDigest = P₂.statementDigest) (hBD : P₁.blockDigest = P₂.blockDigest)
    (hChk : P₁.checkOpening = P₂.checkOpening) :
    (shieldConfigR lrV2 P₁).input = (shieldConfigR lrV2 P₂).input ∧
    (shieldConfigR lrV2 P₁).middle = (shieldConfigR lrV2 P₂).middle ∧
    (shieldConfigR lrV2 P₁).output = (shieldConfigR lrV2 P₂).output ∧
    (shieldConfigR lrV2 P₁).statementDigest = (shieldConfigR lrV2 P₂).statementDigest ∧
    (shieldConfigR lrV2 P₁).blockDigest = (shieldConfigR lrV2 P₂).blockDigest := by
  cases P₁; cases P₂; dsimp only at *
  subst hStmt hEmb hEmbF hW hV hTag hInR hIoI hIoO hOutR hSD hBD hChk
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem andThen_congr {Q D α β : Type} {p₁ p₂ : PProg Q D α} {k₁ k₂ : α → PProg Q D β}
    (hp : p₁ = p₂) (hk : ∀ a, k₁ a = k₂ a) : p₁.andThen k₁ = p₂.andThen k₂ := by
  subst hp; exact congrArg (PProg.andThen p₁) (funext hk)

private theorem jIncFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hSD : C₁.statementDigest = C₂.statementDigest) (hIn : C₁.input = C₂.input)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed) :
    jIncFixedProg Lq hL20 cs C₁ s treeTok active before =
      jIncFixedProg Lq hL20 cs C₂ s treeTok active before := by
  rcases C₁ with ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  rcases C₂ with ⟨inp₂, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  dsimp only at hSD hIn; subst hSD hIn
  let C₁ : NativeConfig := ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  let C₂ : NativeConfig := ⟨inp₁, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₁, bd₂⟩
  have hBind : jIncBindProg Lq hL20 C₁ before = jIncBindProg Lq hL20 C₂ before := by
    unfold jIncBindProg; dsimp only [C₁, C₂]
  have hAM : ∀ t, jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C₁ s t =
      jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C₂ s t := fun _ => by
    unfold jIncAMHeadProg; dsimp only [C₁, C₂]
  have hSlotFn : (algorithmsR lrV2 C₁ shdP_U shdP_hbij).inSlot s =
      (algorithmsR lrV2 C₂ shdP_U shdP_hbij).inSlot s := rfl
  have hSlots : ∀ act rA rM ch tCh,
      jIncSlotsProg Lq hL20 cs (.inl .inH) C₁ s before act rA rM ch tCh =
      jIncSlotsProg Lq hL20 cs (.inl .inH) C₂ s before act rA rM ch tCh := fun _ _ _ _ _ => by
    unfold jIncSlotsProg; dsimp only [C₁, C₂]; rw [hSlotFn]
  have hAss : ∀ tB ws et hd rSl rM rT trE,
      jIncAssemble C₁ before tB ws et hd rSl rM rT trE =
      jIncAssemble C₂ before tB ws et hd rSl rM rT trE := fun _ _ _ _ _ _ _ _ => by
    unfold jIncAssemble; dsimp only [C₁, C₂]
  have hEnd : ∀ tA tH tM ws tB ch hd rSl trSl,
      jIncOpenEndProg Lq hL20 C₁ s before treeTok tA tH tM ws tB ch hd rSl trSl =
      jIncOpenEndProg Lq hL20 C₂ s before treeTok tA tH tM ws tB ch hd rSl trSl := fun _ _ _ _ _ _ _ _ _ => by
    unfold jIncOpenEndProg
    refine andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr rfl fun _ => congrArg PProg.ret (hAss _ _ _ _ _ _ _ _)
  show jIncFixedProg Lq hL20 cs C₁ s treeTok active before =
    jIncFixedProg Lq hL20 cs C₂ s treeTok active before
  unfold jIncFixedProg jIncFixedProgGen
  exact andThen_congr hBind fun _ =>
    andThen_congr (hAM _) fun _ =>
    andThen_congr (hSlots _ _ _ _ _) fun _ => hEnd _ _ _ _ _ _ _ _ _

private theorem algorithmsR_blockSlot_nf (C : NativeConfig) (s : NativeSample) (k : Fin blocks) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k =
      fun _ => ConcreteSlots.slotData shdP_U shdP_hbij (atLog (C.middle k) (C.middle k).endpointLogN)
        (readBlock shdP_U (s.middle k)) (ZK60.J.Blk.selected k.val)
        (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask := rfl

private theorem jBlkFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hBD : C₁.blockDigest = C₂.blockDigest) (hMid : C₁.middle = C₂.middle)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    jBlkFixedProg Lq hL20 cs C₁ bad s k active before wireStart =
      jBlkFixedProg Lq hL20 cs C₂ bad s k active before wireStart := by
  rcases C₁ with ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  rcases C₂ with ⟨inp₂, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  dsimp only at hBD hMid; subst hBD hMid
  let C₁ : NativeConfig := ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  let C₂ : NativeConfig := ⟨inp₂, out₂, mid₁, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₁⟩
  have hAM : jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C₁ s k before =
      jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C₂ s k before := by
    unfold jBlkCommitAMProg; dsimp only [C₁, C₂]
  have hBody : ∀ act bga tM tr0,
      jBlkBodyProg Lq hL20 C₁ s k before act bga tM tr0 =
      jBlkBodyProg Lq hL20 C₂ s k before act bga tM tr0 := fun _ _ _ _ => by
    unfold jBlkBodyProg
    rw [algorithmsR_blockSlot_nf C₁, algorithmsR_blockSlot_nf C₂]
  have hAss : ∀ blkAct et aR hR mR rSl mO tow trE,
      jBlkAssemble C₁ k blkAct before wireStart et aR hR mR rSl mO tow trE =
      jBlkAssemble C₂ k blkAct before wireStart et aR hR mR rSl mO tow trE := fun _ _ _ _ _ _ _ _ _ => by
    unfold jBlkAssemble; dsimp only [C₁, C₂]
  have hEnd : ∀ act ca ch mR rSl mO trM,
      jBlkEndProg Lq hL20 cs C₁ s k act before wireStart ca ch mR rSl mO trM =
      jBlkEndProg Lq hL20 cs C₂ s k act before wireStart ca ch mR rSl mO trM := fun _ _ _ _ _ _ _ => by
    unfold jBlkEndProg
    refine andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr rfl fun _ => congrArg PProg.ret (hAss _ _ _ _ _ _ _ _ _)
  show jBlkFixedProg Lq hL20 cs C₁ bad s k active before wireStart =
    jBlkFixedProg Lq hL20 cs C₂ bad s k active before wireStart
  unfold jBlkFixedProg jBlkFixedProgGen
  exact andThen_congr hAM fun _ =>
    andThen_congr rfl fun _ =>
    andThen_congr (hBody _ _ _ _) fun _ => hEnd _ _ _ _ _ _ _

private theorem jOutcFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hOut : C₁.output = C₂.output)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    jOutcFixedProg Lq hL20 cs C₁ s active before wireStart =
      jOutcFixedProg Lq hL20 cs C₂ s active before wireStart := by
  rcases C₁ with ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  rcases C₂ with ⟨inp₂, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  dsimp only at hOut; subst hOut
  let C₁ : NativeConfig := ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  let C₂ : NativeConfig := ⟨inp₂, out₁, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  have hHead : jOutcHeadProg Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C₁ s before =
      jOutcHeadProg Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C₂ s before := by
    unfold jOutcHeadProg; dsimp only [C₁, C₂]
  have hSlotFn : (algorithmsR lrV2 C₁ shdP_U shdP_hbij).outSlot s =
      (algorithmsR lrV2 C₂ shdP_U shdP_hbij).outSlot s := rfl
  have hSlots : ∀ act rA rM ch tCh,
      jOutcSlotsProg Lq hL20 cs (.inl .outH) C₁ s before act rA rM ch tCh =
      jOutcSlotsProg Lq hL20 cs (.inl .outH) C₂ s before act rA rM ch tCh := fun _ _ _ _ _ => by
    unfold jOutcSlotsProg; dsimp only [C₁, C₂]; rw [hSlotFn]
  have hAss : ∀ et hd rSl rM tow trE,
      jOutcAssemble C₁ before wireStart et hd rSl rM tow trE =
      jOutcAssemble C₂ before wireStart et hd rSl rM tow trE := fun _ _ _ _ _ _ => by
    unfold jOutcAssemble; dsimp only [C₁, C₂]
  have hEnd : ∀ tA tH tM ch hd rSl trSl,
      jOutcOpenEndProg Lq hL20 cs C₁ s before tA tH tM wireStart ch hd rSl trSl =
      jOutcOpenEndProg Lq hL20 cs C₂ s before tA tH tM wireStart ch hd rSl trSl := fun _ _ _ _ _ _ _ => by
    unfold jOutcOpenEndProg
    refine andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr rfl fun _ =>
      andThen_congr rfl fun _ => congrArg PProg.ret (hAss _ _ _ _ _ _)
  show jOutcFixedProg Lq hL20 cs C₁ s active before wireStart =
    jOutcFixedProg Lq hL20 cs C₂ s active before wireStart
  unfold jOutcFixedProg jOutcFixedProgGen
  exact andThen_congr hHead fun _ =>
    andThen_congr (hSlots _ _ _ _ _) fun _ => hEnd _ _ _ _ _ _ _

theorem jIncFixedProg_cfg_static {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed) :
    jIncFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v)) s treeTok active before =
      jIncFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstS Lq hL20 R cfg tok v G cs)) s treeTok active before := by
  have hf := shieldConfigR_fields_eq (dInstStatic cfg v) (dInstS Lq hL20 R cfg tok v G cs)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact jIncFixedProg_congr hL20 cs _ _ hf.2.2.2.1 hf.1 s treeTok active before

theorem jBlkChainFixedProg_cfg_static {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (start count : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
    (before : WireRun.RunState Committed) (prevTag : Dig) :
    jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v)) bad s start count hbound active before prevTag =
      jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstS Lq hL20 R cfg tok v G cs)) bad s start count hbound active before prevTag := by
  have hf := shieldConfigR_fields_eq (dInstStatic cfg v) (dInstS Lq hL20 R cfg tok v G cs)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  induction count generalizing start active before prevTag with
  | zero => rfl
  | succ m ih =>
    unfold jBlkChainFixedProg
    refine andThen_congr (jBlkFixedProg_congr hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v))
      (shieldConfigR lrV2 (dInstS Lq hL20 R cfg tok v G cs)) hf.2.2.2.2 hf.2.1 bad s ⟨start, by omega⟩ active before prevTag) fun r => ?_
    cases r.1 with
    | none => exact andThen_congr (ih (start + 1) (by omega) false { before with transcript := r.2 } prevTag) fun _ => rfl
    | some p => exact andThen_congr (ih (start + 1) (by omega) true p.1 p.2.2) fun _ => rfl

theorem jOutcFixedProg_cfg_static {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    jOutcFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v)) s active before wireStart =
      jOutcFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstS Lq hL20 R cfg tok v G cs)) s active before wireStart := by
  have hf := shieldConfigR_fields_eq (dInstStatic cfg v) (dInstS Lq hL20 R cfg tok v G cs)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact jOutcFixedProg_congr hL20 cs _ _ hf.2.2.1 s active before wireStart

end AdmissibleRun

/-! ## 2. Static Whole-Run Layout, Counts, Schedule, and `jRunFixedProg` -/

section RunProgDef

/-- Start of the TE input plane Merkle tree (`[0 .. 4094]`). -/
def jTeBase : ℕ := 0

/-- Length of the TE input plane Merkle tree (`4095`). -/
def jTeLen : ℕ := treePtLen (.inl .te)

/-- Root index of the TE input plane (`4094`). -/
def jTeRootIdx : ℕ := 4094

/-- Start of the 7-point run header (`[4095 .. 4101]`). -/
def jHdrBase : ℕ := jTeBase + jTeLen

/-- Length of the run header (`7`). -/
def jHdrLen : ℕ := 7

/-- Final transcript state index of the run header (`4101`). -/
def jHdrTipIdx : ℕ := jHdrBase + 6

/-- Start of the joint source Merkle tree (`[4102 .. 2101252]`). -/
def jSrcBase : ℕ := jHdrBase + jHdrLen

/-- Length of the joint source Merkle tree (`2^20 + (2^20 - 1) = 2097151`). -/
def jSrcLen : ℕ := treePtLen (.inr .jointSrc)

/-- Root index of the joint source Merkle tree (`2101252`). -/
def jSrcRootIdx : ℕ := jSrcBase + jSrcLen - 1

/-- Start of stage `IN-C` (`2101253`). -/
def jInBase : ℕ := jSrcBase + jSrcLen

/-- Start of the 26-block chain. -/
def jBlkBase : ℕ := jInBase + jIncLen

/-- Start of stage `OUT-C`. -/
def jOutBase : ℕ := jBlkBase + jBlkLen * blocks

/-- Total static `.pt` length of the whole Profile J v2 run. -/
def jRunPts : ℕ := jOutBase + jOutcLen

/-- Total transcript `.pt` count of the whole Profile J v2 run. -/
def jRunTrLen : ℕ := 7 + jIncTrLen + jBlkTrLen * blocks + jOutcTrLen

/-- Total leaf `.pt` count of the whole Profile J v2 run (`121,702,400`). -/
def jRunLeafLen : ℕ :=
  2 ^ 11 + 2 ^ 20 + (2 ^ 14 + 2 ^ 12 + 2 ^ 14) + jBlkLeafLen * blocks + jOutcLeafLen

/-- Total Merkle node `.pt` count of the whole Profile J v2 run (`121,702,206`). -/
def jRunNodeLen : ℕ :=
  (2 ^ 11 - 1) + (2 ^ 20 - 1) + ((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) +
    jBlkNodeLen * blocks + jOutcNodeLen

theorem jRunLeafLen_eq : jRunLeafLen = 121702400 := by
  unfold jRunLeafLen jBlkLeafLen blkTowerLeafLen jOutcLeafLen jointTowerLeafLen suffixLeafLen
  norm_num [blocks, jTreeDepth, jTowerTreeDepth, jEndpointMTreeDepth]

theorem jRunNodeLen_eq : jRunNodeLen = 121702206 := by
  unfold jRunNodeLen jBlkNodeLen blkTowerNodeLen jOutcNodeLen jointTowerNodeLen suffixNodeLen
  norm_num [blocks, jTreeDepth, jTowerTreeDepth, jEndpointMTreeDepth]

theorem blkTowerTrLen_val : blkTowerTrLen = 2544 := by
  unfold blkTowerTrLen blkTowerFirstTrLen blkTowerClaims suffixTrLen laterRungTrLen baseLineTrLen
  decide

theorem jointTowerTrLen_val : jointTowerTrLen = 3484 := by
  unfold jointTowerTrLen jointTowerFirstTrLen jointOuterAbsLen jointTowerIdxDrawLen suffixTrLen
    laterRungTrLen baseLineTrLen
  decide

theorem jBlkTrLen_val : jBlkTrLen = 3937 := by
  unfold jBlkTrLen; rw [blkTowerTrLen_val]

theorem jOutcTrLen_val : jOutcTrLen = 4176 := by
  unfold jOutcTrLen; rw [jointTowerTrLen_val]

theorem jRunTrLen_eq : jRunTrLen = 107153 := by
  unfold jRunTrLen jIncTrLen
  rw [jBlkTrLen_val, jOutcTrLen_val]
  norm_num [blocks]

theorem jIncLen_eq_sum :
    jIncLen = jIncTrLen + (2 ^ 14 + 2 ^ 12 + 2 ^ 14) + ((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) := by
  unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen jIncTrLen treePtLen
  norm_num [jTreeDepth, jEndpointMTreeDepth]

theorem jBlkLen_eq_sum : jBlkLen = jBlkTrLen + jBlkLeafLen + jBlkNodeLen := by
  unfold jBlkLen jBlkLenGen jBlkCommitAMLen jBlkDrawHLen jBlkTrLen jBlkLeafLen jBlkNodeLen
    blkTowerLen blkTowerTrLen blkTowerLeafLen blkTowerNodeLen blkTowerSuffixOff suffixLen suffixTrLen
    suffixLeafLen suffixNodeLen laterRungLen baseLineLen treePtLen
  simp only [jTreeDepth, jTowerTreeDepth, jEndpointMTreeDepth]
  ring

theorem jOutcLen_eq_sum : jOutcLen = jOutcTrLen + jOutcLeafLen + jOutcNodeLen := by
  unfold jOutcLen jOutcLenGen jOutcHeadLen jOutcSlotsLen jOutcOpenEndLen jOutcTrLen jOutcLeafLen jOutcNodeLen
    jointTowerLen jointTowerTrLen jointTowerLeafLen jointTowerNodeLen jointTowerSuffixOff suffixLen suffixTrLen
    suffixLeafLen suffixNodeLen laterRungLen baseLineLen treePtLen
  simp only [jTreeDepth, jTowerTreeDepth, jEndpointMTreeDepth]
  ring

theorem jRunPts_eq_sum : jRunPts = jRunTrLen + jRunLeafLen + jRunNodeLen := by
  unfold jRunPts jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase jTeLen jHdrLen jSrcLen
    jRunTrLen jRunLeafLen jRunNodeLen treePtLen
  rw [jIncLen_eq_sum, jBlkLen_eq_sum, jOutcLen_eq_sum]
  have h1 : jTreeDepth (.inl .te) = 11 := rfl
  have h2 : jTreeDepth (.inr .jointSrc) = 20 := rfl
  rw [h1, h2]
  ring

theorem jRunPts_bounds :
    1 ≤ jRunPts ∧ jRunPts ≤ jZKShape.pts ∧
      jRunTrLen + jRunLeafLen + (jZKShape.pts - jRunPts) ≤ jZKShape.chain + jZKShape.leaves ∧
      jRunNodeLen ≤ jZKShape.nodes ∧ jRunLeafLen ≤ jZKShape.leaves := by
  obtain ⟨hL, hN, hC, hP, _⟩ := jZKShape_counts
  have hsum := jRunPts_eq_sum
  have htr := jRunTrLen_eq
  have hlf := jRunLeafLen_eq
  have hnd := jRunNodeLen_eq
  omega

/-- Concrete 7-point header schedule on `[jHdrBase .. jHdrBase + 6]`. -/
def jHdrSchedJ (j : ℕ) : RawPtSpecJ :=
  if j = jHdrBase then .absorbLast .stage jTeRootIdx else .absorb .stage (j - 1)

/-- Concrete static whole-run schedule on `[0 .. jRunPts - 1]`. -/
def jRunSchedJ : ℕ → RawPtSpecJ :=
  spliceSchedJ jHdrBase (jMerkleSched (.inl .te) jV2StageTag.node jTeBase) <|
  spliceSchedJ jSrcBase jHdrSchedJ <|
  spliceSchedJ jInBase (jMerkleSched (.inr .jointSrc) (jV2TowerTags OutWire.shield3bOutJointGeo.src.role).node jSrcBase) <|
  spliceSchedJ jBlkBase (jIncSchedJ jInBase jHdrTipIdx jSrcRootIdx) <|
  spliceSchedJ jOutBase (jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3)) <|
  jOutcSchedJ jOutBase (jOutBase - 3)

/-- Empty initial transcript chain state at base `0`. -/
def jRunSt0 : JTrTag → TrChainState 0 :=
  fun _ => ⟨false, 0, (fun h => by cases h), false, (fun h => by cases h)⟩

/-- Assemble the fresh run state from start transcript `t0` and committed joint source `odSrc`. -/
def mkStartState (s : NativeSample) (t0 : Tr) (odSrc : OracleData) : WireRun.RunState Committed :=
  let srcCom : Committed :=
    ⟨⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩, odSrc⟩
  Bookends.freshJState t0.state t0 ⟨srcCom, odSrc.root, s.prepared, s.unusedJoint⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem blocks26_le : 0 + blocks ≤ blocks := by decide

/-- Generic 3-stage tail combinator parameterized by opaque stage programs `pIn`, `pBlk`, `pOut`. -/
def jRunTailProgOf {Hdr : Type} (Lq : ℕ)
    (pIn : PProg (QB Lq) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (v : ℕ) (st0 : WireRun.RunState Committed) :
    PProg (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  pIn.andThen fun rIn =>
  (match rIn.1 with
   | some (st1, _, tag1) => pBlk true st1 tag1
   | none => pBlk false { st0 with transcript := rIn.2 } zeroDig).andThen fun rBlks =>
  (match rIn.1, rBlks.1 with
   | some _, some (st26, _, tag26) => pOut true st26 tag26
   | _, _ => pOut false { st0 with transcript := rBlks.2 } zeroDig).andThen fun rOut =>
    .ret (some ⟨hdr, root, v⟩,
      match rIn.1, rBlks.1, rOut.1 with
      | some (_, fIn, _), some (_, fsBlk, _), some (_, fOut, _) => .ok (fIn :: (fsBlk ++ [fOut]))
      | _, _, _ => .error ())

/-- Tail of the whole-run prover: IN-C → 26 blocks → OUT-C → `(some stmt, receipt)`. -/
noncomputable def jRunTailProg {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (hdr : Hdr) (v : ℕ) (treeTok : MerkleLevels 11) (st0 : WireRun.RunState Committed) :
    PProg (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  jRunTailProgOf Lq
    (jIncFixedProg Lq hL20 cs C s treeTok true st0)
    (jBlkChainFixedProg Lq hL20 cs C bad s 0 blocks blocks26_le)
    (jOutcFixedProg Lq hL20 cs C s)
    hdr treeTok.getRoot v st0

/-- **Whole-run fixed-schedule Profile J v2 prover `PProg`** for admissible inputs `x : JAdmInput R`. -/
noncomputable def jRunFixedProg {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    PProg (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  let v := verdictOf x
  let P0 := dInstStatic cfg v
  let C := shieldConfigR lrV2 P0
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  (commitTableFixedProg Lq hL20 cs (.inl .te) s.token).andThen fun treeTok =>
  (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh treeTok.getRoot v).andThen fun t0 =>
  (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt).andThen fun odSrc =>
    jRunTailProg Lq hL20 cs C (shieldBad P0) s cfg.hdr v treeTok (mkStartState s t0 odSrc)

end RunProgDef

/-! ## 3. Oracle Independence (`ResIndepH`) and Whole-Run `SliceSpecJ` -/

section RunSpec

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private def dummySt0 : JTrTag → TrChainState 0 := jRunSt0

private theorem keepFact {α : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (P : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched
      (fun H v => P H v ∧ pre H v) (fun H v a => P H v ∧ post H v a) :=
  h.congr rfl le_rfl le_rfl le_rfl rfl (fun _ ht => ht) (fun _ _ hp => hp.2) (fun _ _ _ hp hr => ⟨hp.1, hr⟩)

theorem jRunTailProg_resIndepH {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (hOutStg : StgSame C.output.bp cCfg.output.bp)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (hdr : Hdr) (v : ℕ) (treeTok : MerkleLevels 11) (st0 : WireRun.RunState Committed) :
    ResIndepH (jRunTailProg Lq hL20 cs C bad s hdr v treeTok st0) := by
  unfold jRunTailProg jRunTailProgOf
  have hInPt : (jIncFixedProg Lq hL20 cs C s treeTok true st0).PtLen jIncLen :=
    ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs C hInStg s treeTok true st0
      1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
  refine resIndepH_andThen hInPt (jIncFixedProg_resIndepH hL20 cs C hInStg s treeTok true st0) fun rIn => ?_
  cases hrIn : rIn.1 with
  | none =>
    have hb := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hBlkStg bad s 0 blocks (by decide) false
      { st0 with transcript := rIn.2 } zeroDig
    refine resIndepH_andThen hb.1 hb.2 fun rBlks => ?_
    have ho := jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s false { st0 with transcript := rBlks.2 } zeroDig
    exact resIndepH_andThen ho.1 ho.2 (fun _ => resIndepH_ret _)
  | some p =>
    have hb := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hBlkStg bad s 0 blocks (by decide) true p.1 p.2.2
    refine resIndepH_andThen hb.1 hb.2 fun rBlks => ?_
    cases rBlks.1 with
    | none =>
      have ho := jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s false { st0 with transcript := rBlks.2 } zeroDig
      exact resIndepH_andThen ho.1 ho.2 (fun _ => resIndepH_ret _)
    | some p2 =>
      have ho := jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s true p2.1 p2.2.2
      exact resIndepH_andThen ho.1 ho.2 (fun _ => resIndepH_ret _)

/-- **`PProg.res` of `jRunFixedProg` is independent of the background oracle `H`.** -/
theorem jRunFixedProg_resIndepH {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ResIndepH (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) := by
  unfold jRunFixedProg
  dsimp only
  let v := verdictOf x
  let P0 := dInstStatic cfg v
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  have h1 := commitTableSliceSpecJ hL20 (fun _ => ∅) cs (.inl .te) s.token 0 dummySt0 (fun _ _ => True)
  refine resIndepH_andThen_of_sliceSpecJ_empty h1 fun treeTok => ?_
  refine resIndepH_andThen (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh treeTok.getRoot v)
    (jHdrFixedProg_resIndepH hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh treeTok.getRoot v) fun t0 => ?_
  have h3 := commitTowerTreeSliceSpecJ hL20 (fun _ => ∅) cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
    OutWire.shield3bOutJointGeo.src.maskWords
    ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
    s.joint.sourceSalt 0 dummySt0 (fun _ _ => True)
  refine resIndepH_andThen_of_sliceSpecJ_empty h3 fun odSrc => ?_
  exact jRunTailProg_resIndepH hL20 cs (shieldConfigR lrV2 P0)
    (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0) (shieldConfigR_outc_stgSame P0)
    (shieldBad P0) s cfg.hdr v treeTok (mkStartState s t0 odSrc)

/-- Final transcript chain state at `jRunPts`. -/
def jRunStEnd : JTrTag → TrChainState jRunPts :=
  let st1 : JTrTag → TrChainState jHdrBase := trStateKeep jTeLen jRunSt0
  let st2 : JTrTag → TrChainState jSrcBase := trStateUpd st1 .stage (trChainTip jHdrBase 7 (by decide))
  let st3 : JTrTag → TrChainState jInBase := trStateKeep jSrcLen st2
  let st4 : JTrTag → TrChainState jBlkBase :=
    trStateUpd st3 .stage ((trChainAfterPos (jInBase + (jIncLen - 2)) (trChainTip jInBase (jIncLen - 2)
      (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega)) rfl).cast
      (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega))
  let st5 : JTrTag → TrChainState jOutBase := jBlkChainStOut jBlkBase blocks st4
  jOutcStEnd jOutBase st5

private theorem jRunTrees_disj_te_src :
    ∀ t : JTreeId, t = .inl .te → t = .inr .jointSrc → False := by
  intro t h1 h2; rw [h1] at h2; cases h2

private theorem jRunTrees_disj_teSrc_in :
    ∀ t : JTreeId, (t = .inl .te ∨ t = .inr .jointSrc) → jIncTrees t → False := by
  intro t h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> cases h

private theorem jRunTrees_disj_in_blk :
    ∀ t : JTreeId, jIncTrees t → jBlkChainTrees 0 blocks t → False := by
  intro t h1 h2
  obtain ⟨k, _, _, hb⟩ := h2
  rcases h1 with rfl | rfl | rfl <;>
    rcases hb with h | h | h | h | h | h | h <;> cases h

private theorem jRunTrees_disj_inBlk_out :
    ∀ t : JTreeId, (jIncTrees t ∨ jBlkChainTrees 0 blocks t) → jOutcTrees t → False := by
  intro t h1 h2
  rcases h1 with hIn | ⟨k, _, _, hb⟩
  · rcases hIn with rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h | h <;> cases h
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h | h | h | h | h | h
    all_goals first
      | cases h
      | (have hk := k.isLt; change k.val < 26 at hk
         injection h with h1; injection h1 with h2; have := congrArg Fin.val h2; dsimp only at this; omega)

private theorem jRunTrees_disj_teSrc_tail :
    ∀ t : JTreeId, (t = .inl .te ∨ t = .inr .jointSrc) →
      (jIncTrees t ∨ jBlkChainTrees 0 blocks t ∨ jOutcTrees t) → False := by
  intro t h1 h2
  rcases h2 with hIn | hBlk | hOut
  · exact jRunTrees_disj_teSrc_in t h1 hIn
  · obtain ⟨k, _, _, hb⟩ := hBlk
    rcases h1 with rfl | rfl <;> rcases hb with h | h | h | h | h | h | h <;> cases h
  · rcases h1 with rfl | rfl <;> rcases hOut with h | h | h | h | h | h | h <;> cases h

/-- `SliceSpecJ` for `jRunTailProg` (`IN-C` + 26 blocks + `OUT-C`), preserving `treeTok.getRoot = v jTeRootIdx`. -/
theorem jRunTailSliceSpecJ {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (hOutStg : StgSame C.output.bp cCfg.output.bp)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (hdr : Hdr) (v : ℕ) (treeTok : MerkleLevels 11) (st0 : WireRun.RunState Committed)
    (st3 : JTrTag → TrChainState jInBase)
    (htip : (st3 .stage).hasTip = true) (hnoPos : (st3 .stage).afterPosTag = false)
    (htipVal : (st3 .stage).trTip = jHdrTipIdx) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let st4 : JTrTag → TrChainState jBlkBase :=
      trStateUpd st3 .stage ((trChainAfterPos (jInBase + (jIncLen - 2)) (trChainTip jInBase (jIncLen - 2)
        (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega)) rfl).cast
        (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega))
    let st5 : JTrTag → TrChainState jOutBase := jBlkChainStOut jBlkBase blocks st4
    let schedTail : ℕ → RawPtSpecJ :=
      spliceSchedJ jBlkBase (jIncSchedJ jInBase jHdrTipIdx jSrcRootIdx) <|
      spliceSchedJ jOutBase (jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3)) <|
      jOutcSchedJ jOutBase (jOutBase - 3)
    SliceSpecJ Lq depS cs (jRunTailProg Lq hL20 cs C bad s hdr v treeTok st0)
      jInBase (jIncLen + jBlkLen * blocks + jOutcLen)
      (jIncTrLen + jBlkTrLen * blocks + jOutcTrLen)
      ((2 ^ 14 + 2 ^ 12 + 2 ^ 14) + jBlkLeafLen * blocks + jOutcLeafLen)
      (((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) + jBlkNodeLen * blocks + jOutcNodeLen)
      st3 (trStateCast (by unfold jOutBase jBlkBase; omega) (jOutcStEnd jOutBase st5))
      (fun t => jIncTrees t ∨ jBlkChainTrees 0 blocks t ∨ jOutcTrees t)
      schedTail
      (fun _ val => treeTok.getRoot = val jTeRootIdx ∧
        st0.transcript.state = val jHdrTipIdx ∧ st0.owner.sourceSeal.root = val jSrcRootIdx)
      (fun _ val out => out.1 = some ⟨hdr, val jTeRootIdx, v⟩) := by
  intro depS st4 st5 schedTail
  have hrootLt : jSrcRootIdx < jInBase := by
    unfold jSrcRootIdx jInBase jSrcBase jSrcLen treePtLen; decide
  have hge : (st3 .stage).trTip ≤ jSrcRootIdx := by
    rw [htipVal]; unfold jHdrTipIdx jSrcRootIdx jSrcBase jHdrBase jTeBase jTeLen jHdrLen jSrcLen treePtLen; decide
  unfold jRunTailProg jRunTailProgOf
  have hIn0 := jIncSliceSpecJ hL20 depS cs C hInStg s treeTok true st0 jInBase jSrcRootIdx hrootLt st3 htip hnoPos hge
  rw [htipVal] at hIn0
  have hIn1 := keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) hIn0
  refine sliceSpecJ_seqCast (len₂ := jBlkLen * blocks + jOutcLen)
    (nT₂ := jBlkTrLen * blocks + jOutcTrLen)
    (nL₂ := jBlkLeafLen * blocks + jOutcLeafLen)
    (nN₂ := jBlkNodeLen * blocks + jOutcNodeLen)
    (trees₂ := fun t => jBlkChainTrees 0 blocks t ∨ jOutcTrees t)
    (by omega) hIn1 (fun rIn => ?_)
    (fun t h1 h2 => by
      rcases h2 with hB | hO
      · exact jRunTrees_disj_in_blk t h1 hB
      · exact jRunTrees_disj_inBlk_out t (Or.inl h1) hO)
    (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with h | (h | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
    (fun _ _ hp => ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ _ _ hr => hr)
  have htip4 : (st4 .stage).hasTip = true := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have htip4Val : (st4 .stage).trTip = jBlkBase - 3 := by
    dsimp only [st4]; rw [trStateUpd_self]
    dsimp only [TrChainState.cast, trChainAfterPos, trChainTip, jBlkBase]
    unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega
  have hBlkSpec : SliceSpecJ Lq depS cs
      (match rIn.1 with
       | some (st1, _, tag1) => jBlkChainFixedProg Lq hL20 cs C bad s 0 blocks blocks26_le true st1 tag1
       | none => jBlkChainFixedProg Lq hL20 cs C bad s 0 blocks blocks26_le false { st0 with transcript := rIn.2 } zeroDig)
      jBlkBase (jBlkLen * blocks) (jBlkTrLen * blocks) (jBlkLeafLen * blocks) (jBlkNodeLen * blocks)
      st4 st5 (jBlkChainTrees 0 blocks) (jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3))
      (fun _ val => treeTok.getRoot = val jTeRootIdx ∧
        rIn.2.state = val (jInBase + jIncLen - 3) ∧
        ∀ st' f e, rIn.1 = some (st', f, e) → st'.transcript = rIn.2 ∧ e = posTagOfVJ val (jInBase + jIncLen - 2))
      (fun _ val rBlks => treeTok.getRoot = val jTeRootIdx ∧
        rBlks.2.state = val (jOutBase - 3) ∧
        ∀ st' fs e, rBlks.1 = some (st', fs, e) → st'.transcript = rBlks.2) := by
    have htip5Val : (st5 .stage).trTip = jOutBase - 3 := by
      have h := jBlkChainStOut_tip jBlkBase 25 st4
      exact h
    cases hrIn : rIn.1 with
    | none =>
      have hb0 := jBlkChainSliceSpecJ hL20 domain shape hdom hsh cs C hBlkStg bad s blocks 0 (by decide) false
        { st0 with transcript := rIn.2 } zeroDig jBlkBase st4 htip4
      rw [htip4Val] at hb0
      exact (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) hb0).congr rfl le_rfl le_rfl le_rfl rfl
        (fun _ h => h) (fun _ _ hp => ⟨hp.1, hp.2.1⟩)
        (fun _ val rBlks _ hr => ⟨hr.1, by rw [← htip5Val]; exact hr.2.1, fun st' fs e h => (hr.2.2 st' fs e h).1⟩)
    | some p =>
      obtain ⟨st1, f1, tag1⟩ := p
      have hb0 := jBlkChainSliceSpecJ hL20 domain shape hdom hsh cs C hBlkStg bad s blocks 0 (by decide) true
        st1 tag1 jBlkBase st4 htip4
      rw [htip4Val] at hb0
      exact (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) hb0).congr rfl le_rfl le_rfl le_rfl rfl
        (fun _ h => h)
        (fun _ _ hp => ⟨hp.1, by rw [(hp.2.2 st1 f1 tag1 rfl).1]; exact hp.2.1⟩)
        (fun _ val rBlks _ hr => ⟨hr.1, by rw [← htip5Val]; exact hr.2.1, fun st' fs e h => (hr.2.2 st' fs e h).1⟩)
  refine sliceSpecJ_seqCast (len₂ := jOutcLen) (nT₂ := jOutcTrLen) (nL₂ := jOutcLeafLen) (nN₂ := jOutcNodeLen)
    (trees₂ := jOutcTrees) rfl hBlkSpec (fun rBlks => ?_)
    (fun t h1 h2 => jRunTrees_disj_inBlk_out t (Or.inr h1) h2)
    le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip5 : (st5 .stage).hasTip = true := by
    dsimp only [st5, jBlkChainStOut, jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast, TrChainState.cast,
      trChainAfterPos, trChainTip]
    rfl
  have htip5Val : (st5 .stage).trTip = jOutBase - 3 := jBlkChainStOut_tip jBlkBase 25 st4
  have hOutSpec : SliceSpecJ Lq depS cs
      (match rIn.1, rBlks.1 with
       | some _, some (st26, _, tag26) => jOutcFixedProg Lq hL20 cs C s true st26 tag26
       | _, _ => jOutcFixedProg Lq hL20 cs C s false { st0 with transcript := rBlks.2 } zeroDig)
      jOutBase jOutcLen jOutcTrLen jOutcLeafLen jOutcNodeLen
      st5 (jOutcStEnd jOutBase st5) jOutcTrees (jOutcSchedJ jOutBase (jOutBase - 3))
      (fun _ val => treeTok.getRoot = val jTeRootIdx ∧ rBlks.2.state = val (jOutBase - 3) ∧
        ∀ st' fs e, rBlks.1 = some (st', fs, e) → st'.transcript = rBlks.2)
      (fun _ val _ => treeTok.getRoot = val jTeRootIdx) := by
    cases hrIn : rIn.1 with
    | none =>
      have ho0 := jOutcSliceSpecJ hL20 domain shape hdom hsh cs C hOutStg s false
        { st0 with transcript := rBlks.2 } zeroDig jOutBase st5 htip5
      rw [htip5Val] at ho0
      exact (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) ho0).congr rfl le_rfl le_rfl le_rfl rfl
        (fun _ h => h) (fun _ _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ _ hr => hr.1)
    | some p1 =>
      cases hrBlks : rBlks.1 with
      | none =>
        have ho0 := jOutcSliceSpecJ hL20 domain shape hdom hsh cs C hOutStg s false
          { st0 with transcript := rBlks.2 } zeroDig jOutBase st5 htip5
        rw [htip5Val] at ho0
        exact (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) ho0).congr rfl le_rfl le_rfl le_rfl rfl
          (fun _ h => h) (fun _ _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ _ hr => hr.1)
      | some p2 =>
        obtain ⟨st26, fs26, tag26⟩ := p2
        have ho0 := jOutcSliceSpecJ hL20 domain shape hdom hsh cs C hOutStg s true
          st26 tag26 jOutBase st5 htip5
        rw [htip5Val] at ho0
        exact (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) ho0).congr rfl le_rfl le_rfl le_rfl rfl
          (fun _ h => h)
          (fun _ _ hp => ⟨hp.1, by rw [hp.2.2 st26 fs26 tag26 rfl]; exact hp.2.1⟩)
          (fun _ _ _ _ hr => hr.1)
  have hRet := sliceSpecJ_congrSched
    (hOutSpec.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rOut =>
      retSliceSpecJ
        ((some (⟨hdr, treeTok.getRoot, v⟩ : ClsStmt Hdr),
          match rIn.1, rBlks.1, rOut.1 with
          | some (_, fIn, _), some (_, fsBlk, _), some (_, fOut, _) => Except.ok (fIn :: (fsBlk ++ [fOut]))
          | _, _, _ => Except.error ()) : Option (ClsStmt Hdr) × Except Unit JFrames)
        (jOutBase + jOutcLen) (jOutcStEnd jOutBase st5)
        (fun _ val => treeTok.getRoot = val jTeRootIdx)
        (fun _ val (out : Option (ClsStmt Hdr) × Except Unit JFrames) => out.1 = some (⟨hdr, val jTeRootIdx, v⟩ : ClsStmt Hdr))
        (fun _ _ htr => by dsimp only; rw [htr])
        (fun _ => .absorb .stage 0))
      (fun _ _ hf => False.elim hf) rfl le_rfl le_rfl le_rfl
      (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  exact hRet.congr rfl le_rfl le_rfl le_rfl
    (funext fun _ => TrChainState.ext rfl rfl rfl)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- **Whole-run `SliceSpecJ` for `jRunFixedProg`** over static schedule `jRunSchedJ` (`jRunPts` points,
`121,702,400` leaves, `121,702,206` nodes, `107,153` transcript points, all 194 trees pairwise disjoint). -/
theorem jRunSliceSpecJ {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let depS : (QB Lq → Dig) → Set (QB Lq) :=
      fun H => (jDepFinset hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs)
      0 jRunPts jRunTrLen jRunLeafLen jRunNodeLen
      jRunSt0 (trStateCast (by omega) jRunStEnd)
      (fun _ => True) jRunSchedJ
      (fun _ _ => True)
      (fun _ val out => out.1 = some ⟨cfg.hdr, val jTeRootIdx, verdictOf x⟩) := by
  intro depS
  let v := verdictOf x
  let P0 := dInstStatic cfg v
  let C := shieldConfigR lrV2 P0
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  let st1 : JTrTag → TrChainState jHdrBase := trStateKeep jTeLen jRunSt0
  let st2 : JTrTag → TrChainState jSrcBase := trStateUpd st1 .stage (trChainTip jHdrBase 7 (by decide))
  let st3 : JTrTag → TrChainState jInBase := trStateKeep jSrcLen st2
  unfold jRunFixedProg jRunSchedJ
  dsimp only
  -- Step 1: TE commit `[0 .. 4094]`
  have h10 := commitTableSliceSpecJ hL20 depS cs (.inl .te) s.token 0 jRunSt0 (fun _ _ => True)
  refine sliceSpecJ_seqCast (len₂ := jHdrLen + jSrcLen + (jIncLen + jBlkLen * blocks + jOutcLen))
    (nT₂ := 7 + (jIncTrLen + jBlkTrLen * blocks + jOutcTrLen))
    (nL₂ := 2 ^ 20 + ((2 ^ 14 + 2 ^ 12 + 2 ^ 14) + jBlkLeafLen * blocks + jOutcLeafLen))
    (nN₂ := (2 ^ 20 - 1) + (((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) + jBlkNodeLen * blocks + jOutcNodeLen))
    (trees₂ := fun t => t = .inr .jointSrc ∨ jIncTrees t ∨ jBlkChainTrees 0 blocks t ∨ jOutcTrees t)
    (by unfold jRunPts jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase jTeLen jHdrLen jSrcLen; omega)
    h10 (fun treeTok => ?_)
    (fun t h1 h2 => by
      rcases h2 with hS | hTail
      · exact jRunTrees_disj_te_src t h1 hS
      · exact jRunTrees_disj_teSrc_tail t (Or.inl h1) hTail)
    (by unfold jRunTrLen; omega)
    (by unfold jRunLeafLen; have : jTreeDepth (.inl .te) = 11 := rfl; rw [this]; omega)
    (by unfold jRunNodeLen; have : jTreeDepth (.inl .te) = 11 := rfl; rw [this]; omega)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ hr => hr)
  -- Step 2: Header `[4095 .. 4101]`
  obtain ⟨schedH, hschedH, h20⟩ := jHdrFixedSliceSpecJ hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh cs
    treeTok.getRoot v jHdrBase jTeRootIdx (by unfold jHdrBase jTeBase jTeLen jTeRootIdx treePtLen; decide)
    st1 rfl
  have h21 := sliceSpecJ_congrSched (keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx) h20)
    (fun j hlo hhi => hschedH j hlo hhi)
  refine sliceSpecJ_seqCast (len₂ := jSrcLen + (jIncLen + jBlkLen * blocks + jOutcLen))
    (nT₂ := jIncTrLen + jBlkTrLen * blocks + jOutcTrLen)
    (nL₂ := 2 ^ 20 + ((2 ^ 14 + 2 ^ 12 + 2 ^ 14) + jBlkLeafLen * blocks + jOutcLeafLen))
    (nN₂ := (2 ^ 20 - 1) + (((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) + jBlkNodeLen * blocks + jOutcNodeLen))
    (trees₂ := fun t => t = .inr .jointSrc ∨ jIncTrees t ∨ jBlkChainTrees 0 blocks t ∨ jOutcTrees t)
    (by unfold jHdrLen; omega) h21 (fun t0 => ?_)
    (fun _ hf => False.elim hf) (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => ⟨hp.2, hp.2⟩) (fun _ _ _ _ hr => hr)
  -- Step 3: Joint source commit `[4102 .. 2101252]`
  have h30 := sliceSpecJ_congrSched
    (commitTowerTreeSliceSpecJ hL20 depS cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt jSrcBase st2 (fun _ val => treeTok.getRoot = val jTeRootIdx ∧ t0.state = val jHdrTipIdx))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  have h31 := keepFact (fun _ val => treeTok.getRoot = val jTeRootIdx ∧ t0.state = val jHdrTipIdx) h30
  refine sliceSpecJ_seqCast (len₂ := jIncLen + jBlkLen * blocks + jOutcLen)
    (nT₂ := jIncTrLen + jBlkTrLen * blocks + jOutcTrLen)
    (nL₂ := (2 ^ 14 + 2 ^ 12 + 2 ^ 14) + jBlkLeafLen * blocks + jOutcLeafLen)
    (nN₂ := ((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1)) + jBlkNodeLen * blocks + jOutcNodeLen)
    (trees₂ := fun t => jIncTrees t ∨ jBlkChainTrees 0 blocks t ∨ jOutcTrees t)
    (by unfold jSrcLen treePtLen; omega) h31 (fun odSrc => ?_)
    (fun t h1 h2 => jRunTrees_disj_teSrc_tail t (Or.inr h1) h2)
    (by omega)
    (by have : jTreeDepth (.inr .jointSrc) = 20 := rfl; rw [this])
    (by have : jTreeDepth (.inr .jointSrc) = 20 := rfl; rw [this])
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => ⟨⟨hp.1, hp.2.2.1⟩, ⟨hp.1, hp.2.2.1⟩⟩) (fun _ _ _ _ hr => hr)
  -- Step 4-6: Tail (`IN-C` + 26 blocks + `OUT-C`)
  have htip3 : (st3 .stage).hasTip = true := rfl
  have hnoPos3 : (st3 .stage).afterPosTag = false := rfl
  have htip3Val : (st3 .stage).trTip = jHdrTipIdx := rfl
  have hTail := jRunTailSliceSpecJ hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh cs C
    (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0) (shieldConfigR_outc_stgSame P0)
    (shieldBad P0) s cfg.hdr v treeTok (mkStartState s t0 odSrc) st3 htip3 hnoPos3 htip3Val
  exact hTail.congr rfl le_rfl le_rfl le_rfl
    (funext fun _ => TrChainState.ext rfl rfl rfl)
    (fun _ h => h)
    (fun _ _ hp => ⟨hp.1.1, hp.1.2, hp.2.1⟩)
    (fun _ _ _ _ hr => hr)

end RunSpec

/-! ## 4. Exact Whole-Run `.run` Agreement Against `jDeployedShieldProtocolS.prove` -/

section RunExact

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private def blkCursors : (start count : ℕ) → start + count ≤ blocks → List Cursor
  | _, 0, _ => []
  | start, m + 1, h => .block ⟨start, by omega⟩ :: blkCursors (start + 1) m (by omega)

private theorem orderedCursors_eq_blkCursors :
    JRunInterface.orderedCursors = .inC :: (blkCursors 0 blocks (by decide) ++ [.outC]) := by
  decide

private theorem publicView_next {St Fr : Type} (s : St) (f : Fr) (rest : Trace St Fr) :
    (Trace.next s f rest).publicView = rest.publicView.map (f :: ·) := by
  unfold Trace.publicView
  rw [Trace.outcome_eq, Trace.outcome_eq]
  cases h : rest.finished with
  | false => simp [Trace.finished, h, Except.map]
  | true => simp [Trace.finished, h, Trace.frames, Except.map]

private theorem state_with_cursor_eq {Owner : Type} (st : JRunInterface.State Owner) (c : Cursor)
    (hc : st.cursor = c) : { st with cursor := c } = st := by
  cases st; dsimp only at hc; rw [hc]

private theorem runTrace_cons_step {Θ : Type} (P : ShieldInstance) (s : NativeSample)
    (L : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c)
    (c : Cursor) (cs : List Cursor) (st : WireRun.RunState Committed) (hc : st.cursor = c) :
    (runTrace s ((c :: cs).map (fun c' => ScheduledTrace.scheduledPart c' (partR lrV2 (shieldPlanRC lrV2 P) c' (L c')))) st).publicView =
      match planStepR lrV2 (shieldPlanRC lrV2 P) c s st with
      | .error () => .error ()
      | .ok (st1, f1) =>
        (runTrace s (cs.map (fun c' => ScheduledTrace.scheduledPart c' (partR lrV2 (shieldPlanRC lrV2 P) c' (L c'))))
          { st1 with cursor := c.next }).publicView.map (f1 :: ·) := by
  rw [List.map_cons]
  dsimp only [runTrace]
  have hstep : (ScheduledTrace.scheduledPart c (partR lrV2 (shieldPlanRC lrV2 P) c (L c))).step s st =
      (planStepR lrV2 (shieldPlanRC lrV2 P) c s st).map (fun p => ({ p.1 with cursor := c.next }, p.2)) := by
    dsimp only [ScheduledTrace.scheduledPart, partR]; rw [ite_eq_left hc]
  rw [hstep]
  cases planStepR lrV2 (shieldPlanRC lrV2 P) c s st with
  | error e => cases e; rfl
  | ok p => dsimp only [Except.map]; rw [publicView_next]; rfl

private theorem runTrace_blks_publicView {Θ : Type} (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (L : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (st : WireRun.RunState Committed),
      StateReady s.prepared s.unusedJoint t0 (if h : start < blocks then .block ⟨start, h⟩ else .outC) st →
      TraceReachableRC lrV2 P s t0 (if h : start < blocks then .block ⟨start, h⟩ else .outC) st →
      let parts := (blkCursors start count hbound ++ [Cursor.outC]).map
        (fun c => ScheduledTrace.scheduledPart c (partR lrV2 (shieldPlanRC lrV2 P) c (L c)))
      match runBlkSteps P s start count hbound st with
      | .error () => (runTrace s parts st).publicView = .error ()
      | .ok (stEnd, fs) =>
        (if h : start + count < blocks then .block ⟨start + count, h⟩ else .outC) = stEnd.cursor ∧
        StateReady s.prepared s.unusedJoint t0
          (if h : start + count < blocks then .block ⟨start + count, h⟩ else .outC) stEnd ∧
        TraceReachableRC lrV2 P s t0
          (if h : start + count < blocks then .block ⟨start + count, h⟩ else .outC) stEnd ∧
        (start + count = blocks →
          ∀ rOut, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s stEnd = rOut →
            match rOut with
            | .error () => (runTrace s parts st).publicView = .error ()
            | .ok (_, fOut) => (runTrace s parts st).publicView = .ok (fs ++ [fOut]))
  | 0, start, hbound, st, hr, htr => by
    dsimp only [runBlkSteps, Nat.add_zero]
    refine ⟨hr.cursor.symm, hr, htr, fun hEq rOut hrOut => ?_⟩
    have hnot : ¬ start < blocks := by omega
    rw [dite_eq_right hnot] at hr
    have hst : (runTrace s ((blkCursors start 0 hbound ++ [Cursor.outC]).map
        (fun c => ScheduledTrace.scheduledPart c (partR lrV2 (shieldPlanRC lrV2 P) c (L c)))) st).publicView =
        match planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st with
        | .error () => .error ()
        | .ok (_, fOut) => .ok [fOut] := by
      rw [blkCursors, List.nil_append, runTrace_cons_step P s L .outC [] st hr.cursor]
      cases planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st with
      | error e => cases e; rfl
      | ok p => rfl
    rw [hrOut] at hst
    cases rOut with
    | error e => cases e; exact hst
    | ok p => exact hst
  | m + 1, start, hbound, st, hr, htr => by
    have hlt : start < blocks := by omega
    rw [dite_eq_left hlt] at hr htr
    unfold runBlkSteps
    have hst := runTrace_cons_step P s L (.block ⟨start, hlt⟩)
      (blkCursors (start + 1) m (by omega) ++ [Cursor.outC]) st hr.cursor
    rcases mkOpaque (planStepR lrV2 (shieldPlanRC lrV2 P) (.block ⟨start, hlt⟩) s st) with ⟨r1, hr1⟩
    rw [← hr1] at hst ⊢
    cases r1 with
    | error e =>
      cases e
      dsimp only [Bind.bind, Except.bind]
      rw [blkCursors, List.cons_append]; exact hst
    | ok p1 =>
      obtain ⟨st1, f1⟩ := p1
      have hpres := shieldPlanRC_step_preserves lrV2 P s t0 (.block ⟨start, hlt⟩) st st1 f1 hr hr1.symm
      have hnextEq : (Cursor.block ⟨start, hlt⟩).next =
          (if h : start + 1 < blocks then .block ⟨start + 1, h⟩ else .outC) := rfl
      have htr1 : TraceReachableRC lrV2 P s t0
          (if h : start + 1 < blocks then .block ⟨start + 1, h⟩ else .outC) st1 :=
        TraceReachableRC.step (by intro h; cases h) hnextEq.symm htr hr1.symm
      have hr1' : StateReady s.prepared s.unusedJoint t0
          (if h : start + 1 < blocks then .block ⟨start + 1, h⟩ else .outC) st1 := by
        rw [← hnextEq]; exact hpres.2
      have hst1Eq : { st1 with cursor := (Cursor.block ⟨start, hlt⟩).next } = st1 :=
        state_with_cursor_eq st1 _ hpres.1
      dsimp only at hst; rw [hst1Eq] at hst
      have ih := runTrace_blks_publicView P s t0 L m (start + 1) (by omega) st1 hr1' htr1
      have hadd : start + 1 + m = start + (m + 1) := by omega
      dsimp only [Bind.bind, Except.bind]
      rcases mkOpaque (runBlkSteps P s (start + 1) m (by omega) st1) with ⟨rRest, hrRest⟩
      rw [← hrRest] at ih ⊢
      cases rRest with
      | error e =>
        cases e
        dsimp only at ih ⊢
        rw [blkCursors, List.cons_append, hst, ih]; rfl
      | ok pRest =>
        obtain ⟨stEnd, fsRest⟩ := pRest
        dsimp only
        refine ⟨by simpa only [hadd] using ih.1, by simpa only [hadd] using ih.2.1,
          by simpa only [hadd] using ih.2.2.1, fun hEq rOut hrOut => ?_⟩
        have hOut := ih.2.2.2 (by omega) rOut hrOut
        cases rOut with
        | error e =>
          cases e
          dsimp only at hOut ⊢
          rw [blkCursors, List.cons_append, hst, hOut]; rfl
        | ok pOut =>
          dsimp only at hOut ⊢
          rw [blkCursors, List.cons_append, hst, hOut]; rfl

private theorem driveR_publicView_eq_steps {Θ : Type} (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (L : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c)
    (st0 : WireRun.RunState Committed) (hst0 : startOfRC lrV2 P s t0 = some st0)
    (hr0 : StateReady s.prepared s.unusedJoint t0 .inC st0) :
    match planStepR lrV2 (shieldPlanRC lrV2 P) .inC s st0 with
    | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
    | .ok (st1, fIn) =>
      StateReady s.prepared s.unusedJoint t0 (.block ⟨0, by decide⟩) st1 ∧
      match runBlkSteps P s 0 blocks blocks26_le st1 with
      | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
      | .ok (st26, fsBlk) =>
        StateReady s.prepared s.unusedJoint t0 .outC st26 ∧
        TraceReachableRC lrV2 P s t0 .outC st26 ∧
        ∀ rOut, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st26 = rOut →
          match rOut with
          | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
          | .ok (_, fOut) => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .ok (fIn :: (fsBlk ++ [fOut])) := by
  have hdrv : (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView =
      (runTrace s ((.inC :: (blkCursors 0 blocks (by decide) ++ [Cursor.outC])).map
        (fun c => ScheduledTrace.scheduledPart c (partR lrV2 (shieldPlanRC lrV2 P) c (L c)))) st0).publicView := by
    unfold driveR ScheduledTrace.scheduledParts
    rw [orderedCursors_eq_blkCursors]
  have hst := runTrace_cons_step P s L .inC (blkCursors 0 blocks (by decide) ++ [Cursor.outC]) st0 hr0.cursor
  rcases mkOpaque (planStepR lrV2 (shieldPlanRC lrV2 P) .inC s st0) with ⟨rIn, hrIn⟩
  rw [← hrIn] at hst ⊢
  cases rIn with
  | error e =>
    cases e; rw [hdrv]; exact hst
  | ok pIn =>
    obtain ⟨st1, fIn⟩ := pIn
    have hpres1 := shieldPlanRC_step_preserves lrV2 P s t0 .inC st0 st1 fIn hr0 hrIn.symm
    have htr1 : TraceReachableRC lrV2 P s t0 (.block ⟨0, by decide⟩) st1 :=
      TraceReachableRC.step (by intro h; cases h) rfl (TraceReachableRC.start hst0) hrIn.symm
    have hst1Eq : { st1 with cursor := Cursor.inC.next } = st1 := state_with_cursor_eq st1 _ hpres1.1
    dsimp only at hst; rw [hst1Eq] at hst
    refine ⟨hpres1.2, ?_⟩
    have hBlks := runTrace_blks_publicView P s t0 L blocks 0 blocks26_le st1 hpres1.2 htr1
    rcases mkOpaque (runBlkSteps P s 0 blocks blocks26_le st1) with ⟨rBlk, hrBlk⟩
    rw [← hrBlk] at hBlks ⊢
    cases rBlk with
    | error e =>
      cases e; dsimp only at hBlks ⊢; rw [hdrv, hst, hBlks]; rfl
    | ok pBlk =>
      obtain ⟨st26, fsBlk⟩ := pBlk
      have hnot : ¬ (0 + blocks < blocks) := by decide
      rw [dite_eq_right hnot] at hBlks
      refine ⟨hBlks.2.1, hBlks.2.2.1, fun rOut hrOut => ?_⟩
      have hOut := hBlks.2.2.2 rfl rOut hrOut
      cases rOut with
      | error e => cases e; dsimp only at hOut ⊢; rw [hdrv, hst, hOut]; rfl
      | ok pOut => dsimp only at hOut ⊢; rw [hdrv, hst, hOut]; rfl

private theorem verifiedPublicViewR_error {PB Owner : Type} (H : HIn → Dig) (V : WireVerify.PublicInstance PB)
    (tr : Trace Owner Frame) (h : tr.publicView = .error ()) :
    verifiedPublicViewR lrV2 H V tr = .error () := by
  unfold verifiedPublicViewR publish
  rw [h]; rfl

private theorem verifiedPublicViewR_ok {PB Owner : Type} (H : HIn → Dig) (V : WireVerify.PublicInstance PB)
    (tr : Trace Owner Frame) (fs : List Frame) (h : tr.publicView = .ok fs)
    (hacc : verifyReceiptR lrV2 H V fs = some ()) :
    verifiedPublicViewR lrV2 H V tr = .ok fs := by
  unfold verifiedPublicViewR publish
  rw [h]; dsimp only [Bind.bind, Except.bind]; rw [hacc]

/-- Pure 3-stage `.run` reduction over opaque stage programs `pIn`, `pBlk`, `pOut`. -/
private theorem run_three_stage {Hdr : Type} {Lq : ℕ}
    (pIn : PProg (QB Lq) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (st0 : WireRun.RunState Committed) (hdr : Hdr) (root : Dig) (v : ℕ) (G : QB Lq → Dig) :
    (jRunTailProgOf Lq pIn pBlk pOut hdr root v st0).run G =
      ((match (pIn.run G).1 with
      | none => (some (⟨hdr, root, v⟩ : ClsStmt Hdr), Except.error ())
      | some (st1, fIn, tag1) =>
        match ((pBlk true st1 tag1).run G).1 with
        | none => (some (⟨hdr, root, v⟩ : ClsStmt Hdr), Except.error ())
        | some (st26, fsBlk, tag26) =>
          match ((pOut true st26 tag26).run G).1 with
          | none => (some (⟨hdr, root, v⟩ : ClsStmt Hdr), Except.error ())
          | some (_, fOut, _) => (some (⟨hdr, root, v⟩ : ClsStmt Hdr), Except.ok (fIn :: (fsBlk ++ [fOut])))) :
        Option (ClsStmt Hdr) × Except Unit JFrames) := by
  unfold jRunTailProgOf
  rw [PProg.run_andThen]
  generalize pIn.run G = rIn
  cases h1 : rIn.1 with
  | none =>
    dsimp only; rw [PProg.run_andThen]
    generalize (pBlk false { st0 with transcript := rIn.2 } zeroDig).run G = rB
    rw [PProg.run_andThen]; rfl
  | some p1 =>
    rcases p1 with ⟨st1, fIn, tag1⟩
    dsimp only; rw [PProg.run_andThen]
    generalize (pBlk true st1 tag1).run G = rB
    cases h2 : rB.1 with
    | none => dsimp only; rw [PProg.run_andThen]; rfl
    | some p2 =>
      rcases p2 with ⟨st26, fsBlk, tag26⟩
      dsimp only; rw [PProg.run_andThen]
      generalize (pOut true st26 tag26).run G = rO
      cases rO.1 <;> rfl

/-- Opaque helper: `jRunTailProgOf` matches `verifiedPublicViewR` of `driveR` on every oracle `G`,
taking `pIn`, `pBlk`, `pOut`, and `blkSteps` as abstract parameters. -/
private theorem jRunTailProg_run_core {Hdr PB Θ : Type} (Lq : ℕ)
    (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (G : QB Lq → Dig)
    (hdr : Hdr) (v : ℕ) (stmt : ClsStmt Hdr) (root : Dig)
    (st0 : WireRun.RunState Committed)
    (V : WireVerify.PublicInstance PB) (L : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c)
    (pIn : PProg (QB Lq) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (blkSteps : WireRun.RunState Committed → Except Unit (WireRun.RunState Committed × List Frame))
    (hStmtEq : (⟨hdr, root, v⟩ : ClsStmt Hdr) = stmt)
    (hDrv : match planStepR lrV2 (shieldPlanRC lrV2 P) .inC s st0 with
      | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
      | .ok (st1, fIn) =>
        StateReady s.prepared s.unusedJoint t0 (.block ⟨0, by decide⟩) st1 ∧
        match blkSteps st1 with
        | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
        | .ok (st26, fsBlk) =>
          StateReady s.prepared s.unusedJoint t0 .outC st26 ∧
          TraceReachableRC lrV2 P s t0 .outC st26 ∧
          ∀ rOut, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st26 = rOut →
            match rOut with
            | .error () => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .error ()
            | .ok (_, fOut) => (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .ok (fIn :: (fsBlk ++ [fOut])))
    (hAcc : ∀ frames, (driveR lrV2 (shieldPlanRC lrV2 P) L s st0).publicView = .ok frames →
      verifyReceiptR lrV2 P.H V frames = some ())
    (hInRun : match planStepR lrV2 (shieldPlanRC lrV2 P) .inC s st0 with
      | .ok (after, frame) => (pIn.run G).1 = some (after, frame, posTag (liftH G) after.transcript)
      | .error () => (pIn.run G).1 = none)
    (hBlkRun : ∀ st1, StateReady s.prepared s.unusedJoint t0 (.block ⟨0, by decide⟩) st1 →
      match blkSteps st1 with
      | .ok (after, frames) => ((pBlk true st1 (posTag (liftH G) st1.transcript)).run G).1 =
          some (after, frames, posTag (liftH G) after.transcript)
      | .error () => ((pBlk true st1 (posTag (liftH G) st1.transcript)).run G).1 = none)
    (hOutRun : ∀ st26, StateReady s.prepared s.unusedJoint t0 .outC st26 →
      TraceReachableRC lrV2 P s t0 .outC st26 →
      ∀ rOut, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st26 = rOut →
        match rOut with
        | .ok (after, frame) => ((pOut true st26 (posTag (liftH G) st26.transcript)).run G).1 =
            some (after, frame, posTag (liftH G) after.transcript)
        | .error () => ((pOut true st26 (posTag (liftH G) st26.transcript)).run G).1 = none) :
    (jRunTailProgOf Lq pIn pBlk pOut hdr root v st0).run G =
      (some stmt, verifiedPublicViewR lrV2 P.H V (driveR lrV2 (shieldPlanRC lrV2 P) L s st0)) := by
  rw [run_three_stage]
  rcases mkOpaque (planStepR lrV2 (shieldPlanRC lrV2 P) .inC s st0) with ⟨rInStep, hrInStep⟩
  rw [← hrInStep] at hDrv hInRun
  cases rInStep with
  | error e =>
    cases e; dsimp only at hInRun hDrv
    rw [hInRun, hStmtEq, verifiedPublicViewR_error _ _ _ hDrv]
  | ok pIn' =>
    obtain ⟨st1, fIn⟩ := pIn'
    dsimp only at hInRun hDrv
    obtain ⟨hr1, hDrv1⟩ := hDrv
    rw [hInRun]; dsimp only
    have hBlkR := hBlkRun st1 hr1
    rcases mkOpaque (blkSteps st1) with ⟨rBlkStep, hrBlkStep⟩
    rw [← hrBlkStep] at hDrv1 hBlkR
    cases rBlkStep with
    | error e =>
      cases e; dsimp only at hBlkR hDrv1
      rw [hBlkR, hStmtEq, verifiedPublicViewR_error _ _ _ hDrv1]
    | ok pBlk' =>
      obtain ⟨st26, fsBlk⟩ := pBlk'
      dsimp only at hBlkR hDrv1
      obtain ⟨hr26, htr26, hDrvOut⟩ := hDrv1
      rw [hBlkR]; dsimp only
      have hOutR := hOutRun st26 hr26 htr26
      rcases mkOpaque (planStepR lrV2 (shieldPlanRC lrV2 P) .outC s st26) with ⟨rOutStep, hrOutStep⟩
      have hOutRun' := hOutR rOutStep hrOutStep.symm
      have hDrvOut' := hDrvOut rOutStep hrOutStep.symm
      cases rOutStep with
      | error e =>
        cases e; dsimp only at hOutRun' hDrvOut'
        rw [hOutRun', hStmtEq, verifiedPublicViewR_error _ _ _ hDrvOut']
      | ok pOut' =>
        obtain ⟨st27, fOut⟩ := pOut'
        dsimp only at hOutRun' hDrvOut'
        rw [hOutRun', hStmtEq, verifiedPublicViewR_ok _ _ _ _ hDrvOut' (hAcc _ hDrvOut')]

private theorem startOfRC_of_commit (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (cSrc : Committed)
    (hcSrc : LeafRuleProver.jointCommitR lrV2 P.H P.towerTags P.jointKey 21 s.joint
      (s.prepared.filled s.unusedJoint) = some cSrc)
    (hcSrcEq : cSrc = ⟨⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase,
      s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩, cSrc.oracle⟩) :
    startOfRC lrV2 P s t0 = some (mkStartState s t0 cSrc.oracle) := by
  unfold startOfRC InstalledProducer.start InstalledProducer.startWithCommit Bookends.sealJSource mkStartState
  have hcomm : (algorithmsR lrV2 (shieldConfigR lrV2 P) shdP_U shdP_hbij).commit s
      (s.prepared.filled s.unusedJoint) = some cSrc := hcSrc
  simp only [hcomm, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rw [← hcSrcEq]; rfl

private theorem shieldReceiptRC_of_start {PB Θ : Type} (P : ShieldInstance)
    (Rdata : WireVerify.PublicRunData PB)
    (L : ∀ c, LocalReadyR lrV2 Θ (shieldPlanRC lrV2 P) c)
    (s : NativeSample) (t0 : Tr) (st0 : WireRun.RunState Committed)
    (ht : Rdata.entry.transcript = some t0) (hst0 : startOfRC lrV2 P s t0 = some st0) :
    shieldReceiptRC lrV2 P Rdata L s =
      verifiedPublicViewR lrV2 P.H (shieldPublicR lrV2 P Rdata) (driveR lrV2 (shieldPlanRC lrV2 P) L s st0) := by
  unfold shieldReceiptRC
  rw [ht]
  dsimp only
  rw [RefusalFrameRJ.shieldTraceRC_eq lrV2 P L s t0, hst0]
  rfl

/-- **Exact whole-run `.run` agreement**: `jRunFixedProg` equals `jDeployedShieldProtocolS.prove`
for every oracle `G`, admissible input `x : JAdmInput R`, and full salted coins `cs`. -/
theorem jRunFixedProg_run {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hPins : JConfigPinsS R cfg)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length + (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig) :
    (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom
        (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase x cs).run G =
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () x.1 cs := by
  let v := verdictOf x
  let stmt := dStmtS Lq hL20 R cfg x.1 v G cs
  let P := dInstS Lq hL20 R cfg x.1 v G cs
  let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  have hSalts := dSampleS_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  have hDataIn := honestInDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  have hEpRows : (TraceStateRJ.inInstanceVR lrV2 P).geo.epRows = 6 := (incLay_dims P).2.2.2.2
  -- Step 1: TE commit matches `dStmtS.inRoot` and `s.token` paths
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl .te) s.token).run G) with ⟨treeTok, htreeTokDef⟩
  have hTreeTok := commitTable_run_depth Lq hL20 cs (.inl .te) 11 rfl s.token
    (tableOk_col_fit hL20 11 s.token hDataIn.hTok (by rw [hDataIn.hTokRows, hEpRows]; omega))
    hSalts.1 G treeTok htreeTokDef
  have hTokRoot : treeTok.getRoot = stmt.inRoot := by
    have htr := SampleSJ.tokenRoot_S Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
    change stmt.inRoot = rootOfR lrV2 (liftH G) cfg.P₀.stageTag 11 s.token at htr
    rw [cfg.hkeys.stageTag] at htr
    exact hTreeTok.1.trans htr.symm
  -- Step 2: Header matches `dT0R`
  have hHdrRun : (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom
      (by have : abLabShape.length ≤ 100 := (by decide); omega) treeTok.getRoot v).run G =
      dT0R Lq R cfg G stmt := by
    rw [jHdrFixedProg_run Lq hL20 cfg.domain cfg.hw cfg.hdr hdom hfit treeTok.getRoot v G]
    dsimp only [dT0R]
    rw [cfg.hkeys.key, hTokRoot]; rfl
  -- Step 3: Joint source commit matches `startOfRC`
  have hJCoins := dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  obtain ⟨cSrc, hcSrc, _, _⟩ := commitJointSourceR_totalJ lrV2 P.H P.towerTags P.jointKey 21
    s.joint.sourcePads s.joint.sourceU s.joint.sourceSalt (s.prepared.filled s.unusedJoint)
    (jointSourceRowsOk s hJCoins)
  have hcRows : commitRowsWithR lrV2 (liftH G) jV2TowerTags OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt = some cSrc.oracle := by
    unfold commitJointSourceR LeafRuleProver.commitSourceR LeafRuleProver.commitRowsR at hcSrc
    rw [show (InstalledProducer.attachmentCfg P.jointKey 21).geo.src = OutWire.shield3bOutJointGeo.src from rfl] at hcSrc
    cases hr : commitRowsWithR lrV2 P.H P.towerTags OutWire.shield3bOutJointGeo.src
        OutWire.shield3bOutJointGeo.src.maskWords
        ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
        s.joint.sourceSalt with
    | none => rw [hr] at hcSrc; cases hcSrc
    | some o =>
      rw [hr] at hcSrc; simp only [Option.map_some, Option.some.injEq] at hcSrc
      rw [← hcSrc]; change commitRowsWithR lrV2 P.H jV2TowerTags _ _ _ _ = some o
      rw [← cfg.hkeys.towerTags]; exact hr
  have hSrcRun : (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt).run G = cSrc.oracle :=
    commitTowerTreeFixedProg_run Lq hL20 cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      (by decide) (by have : OutWire.shield3bOutJointGeo.src.lanes ≤ 1000 := (by decide); omega)
      _ _ _ hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 G cSrc.oracle hcRows
  have hcSrcEq : cSrc =
      ⟨⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩,
        cSrc.oracle⟩ := by
    unfold commitJointSourceR LeafRuleProver.commitSourceR LeafRuleProver.commitRowsR at hcSrc
    cases hr : commitRowsWithR lrV2 P.H P.towerTags _ _ _ _ with
    | none => rw [hr] at hcSrc; cases hcSrc
    | some o => rw [hr] at hcSrc; simp only [Option.map_some, Option.some.injEq] at hcSrc; rw [← hcSrc]
  have hst0 : startOfRC lrV2 P s (dT0R Lq R cfg G stmt) =
      some (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle) :=
    startOfRC_of_commit P s (dT0R Lq R cfg G stmt) cSrc hcSrc hcSrcEq
  -- Combine Steps 1–3 with `jRunTailProg_run_core`
  have hTailEq : jRunTailProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v))
      (shieldBad (dInstStatic cfg v)) s cfg.hdr v treeTok
      (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle) =
      jRunTailProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s cfg.hdr v treeTok
        (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle) := by
    unfold jRunTailProg
    have h1 := jIncFixedProg_cfg_static Lq hL20 R cfg x.1 v G cs s treeTok true
      (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle)
    have h2 : jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v))
        (shieldBad (dInstStatic cfg v)) s 0 blocks blocks26_le =
        jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s 0 blocks blocks26_le := by
      rw [shieldBad_static_eq Lq hL20 R cfg x G cs]
      funext a st tg
      exact jBlkChainFixedProg_cfg_static Lq hL20 R cfg x.1 v G cs (shieldBad P) s 0 blocks blocks26_le a st tg
    have h3 : jOutcFixedProg Lq hL20 cs (shieldConfigR lrV2 (dInstStatic cfg v)) s =
        jOutcFixedProg Lq hL20 cs (shieldConfigR lrV2 P) s := by
      funext a st tg
      exact jOutcFixedProg_cfg_static Lq hL20 R cfg x.1 v G cs s a st tg
    rw [h1, h2, h3]
  have hT0Key : (dT0R Lq R cfg G stmt).key.isSome = true := by
    rw [dT0R_key, cfg.hkeys.key]; rfl
  have hr0 : StateReady s.prepared s.unusedJoint (dT0R Lq R cfg G stmt) .inC
      (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle) :=
    startOfRC_stateReady lrV2 P s (dT0R Lq R cfg G stmt) _ hT0Key hst0
  have hTailRun : (jRunTailProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s cfg.hdr v treeTok
      (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle)).run G =
      (some stmt,
        verifiedPublicViewR lrV2 P.H (shieldPublicR lrV2 P (cfg.runDataAt (liftH G) stmt))
          (driveR lrV2 (shieldPlanRC lrV2 P) (cfg.localReadyAt (liftH G) stmt) s
            (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle))) :=
    jRunTailProg_run_core Lq P s (dT0R Lq R cfg G stmt) G cfg.hdr v stmt treeTok.getRoot
      (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle)
      (shieldPublicR lrV2 P (cfg.runDataAt (liftH G) stmt)) (cfg.localReadyAt (liftH G) stmt)
      (jIncFixedProg Lq hL20 cs (shieldConfigR lrV2 P) s treeTok true (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle))
      (jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s 0 blocks blocks26_le)
      (jOutcFixedProg Lq hL20 cs (shieldConfigR lrV2 P) s)
      (runBlkSteps P s 0 blocks blocks26_le)
      (by rw [hTokRoot]; rfl)
      (driveR_publicView_eq_steps P s (dT0R Lq R cfg G stmt) (cfg.localReadyAt (liftH G) stmt) _ hst0 hr0)
      (HAccSJ.hAcc_S Lq hL20 R hR hWeights hIn hOut cfg dBase hPins x.1 v (hvOf x) G cs
        (cfg.localReadyAt (liftH G) stmt) _ hst0)
      (jIncFixedProg_run Lq hL20 R hR hWeights hIn hOut cfg hPins dBase x.1 v (hvOf x) G cs
        treeTok _ hr0 hTreeTok.2)
      (fun st1 hr1 => jBlkChainFixedProg_run Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
        blocks 0 blocks26_le st1 (posTag (liftH G) st1.transcript) (fun _ => hr1) rfl)
      (fun st26 hr26 htr26 => jOutcFixedProg_run Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
        st26 (posTag (liftH G) st26.transcript) hr26 rfl
        (ClaimsRJ.censusTrue_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase hPins x.1 v (hvOf x) G cs .outC st26 htr26)
        (outc_source_of_reachableR lrV2 P s (dT0R Lq R cfg G stmt) htr26))
  have hLHS : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom
      (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase x cs).run G =
      (some stmt,
        verifiedPublicViewR lrV2 P.H (shieldPublicR lrV2 P (cfg.runDataAt (liftH G) stmt))
          (driveR lrV2 (shieldPlanRC lrV2 P) (cfg.localReadyAt (liftH G) stmt) s
            (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle))) := by
    unfold jRunFixedProg
    dsimp only
    rw [dSampleStatic_eq_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x G cs]
    rw [PProg.run_andThen, ← htreeTokDef, PProg.run_andThen, hHdrRun, PProg.run_andThen, hSrcRun, hTailEq]
    exact hTailRun
  have hRHS1 := SampleSJ.proveS_fst Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  have hRHS2 := SampleSJ.proveS_snd Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 v (hvOf x) G cs
  have hReceipt := shieldReceiptRC_of_start P (cfg.runDataAt (liftH G) stmt) (cfg.localReadyAt (liftH G) stmt)
    s (dT0R Lq R cfg G stmt) (mkStartState s (dT0R Lq R cfg G stmt) cSrc.oracle)
    (SampleSJ.runDataAtS_transcript Lq R cfg G stmt) hst0
  exact hLHS.trans (Prod.ext hRHS1.symm (hReceipt.symm.trans hRHS2.symm))

end RunExact

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

theorem b1RunProg_fixture :
    jRunLeafLen = 121702400 ∧ jRunNodeLen = 121702206 ∧ jRunTrLen = 107153 ∧
      jRunPts ≤ jZKShape.pts ∧
      jRunSchedJ jHdrBase = .absorbLast .stage jTeRootIdx ∧
      jRunSchedJ (jHdrBase + 1) = .absorb .stage jHdrBase ∧
      jRunSchedJ jHdrBase ≠ .absorb .stage jTeRootIdx := by
  have h1 : jRunSchedJ jHdrBase = .absorbLast .stage jTeRootIdx := by
    unfold jRunSchedJ spliceSchedJ
    rw [ite_eq_right (Nat.lt_irrefl jHdrBase),
      ite_eq_left (by unfold jSrcBase jHdrLen; omega : jHdrBase < jSrcBase)]
    unfold jHdrSchedJ
    rw [ite_eq_left rfl]
  have h2 : jRunSchedJ (jHdrBase + 1) = .absorb .stage jHdrBase := by
    unfold jRunSchedJ spliceSchedJ
    rw [ite_eq_right (by omega : ¬ jHdrBase + 1 < jHdrBase),
      ite_eq_left (by unfold jSrcBase jHdrLen; omega : jHdrBase + 1 < jSrcBase)]
    unfold jHdrSchedJ
    rw [ite_eq_right (by omega : jHdrBase + 1 ≠ jHdrBase), Nat.add_sub_cancel]
  exact ⟨jRunLeafLen_eq, jRunNodeLen_eq, jRunTrLen_eq, jRunPts_bounds.2.1, h1, h2, by rw [h1]; intro h; cases h⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = jRunPts
  honestAccepts n :=
    n = jRunTrLen + jRunLeafLen + jRunNodeLen ∧
    n ≤ jZKShape.pts ∧
    jRunLeafLen = 121702400 ∧
    jRunNodeLen = 121702206 ∧
    jRunSchedJ jHdrBase = .absorbLast .stage jTeRootIdx ∧
    n ≠ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨jRunPts, rfl, jRunPts_eq_sum, jRunPts_bounds.2.1, jRunLeafLen_eq, jRunNodeLen_eq,
    b1RunProg_fixture.2.2.2.2.1, by have := jRunPts_bounds.1; omega⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (0 : ℕ) :=
  fun h => h.2.2.2.2.2 rfl

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1RunProg
