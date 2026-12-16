/-
Total native token data from a public reference execution, with exact
fixed-answer opening values at every admissible input and native coin.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenClaim
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstParams

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV
open ZK60.HonestShield ZK60.HonestOpen ZK60.ZKHonest ZK60.ZKW16 ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.J
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance NativeSample)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jAccepts jAccepts_iff)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf incEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenClaim (Generated ends_generated)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights (tokenClaim auditedTokenData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen
  (openToken tokenIndices programmeData programmeData_normal programme_guards programme_opening sampled_token_table)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Value-free generated token metadata. -/
structure TokenForm where
  cd : Fp2
  cm : Fp2
  point : List Fp2

def TokenForm.tokenZClaim (f : TokenForm) : Block.ZClaim := tokenClaim f.cd f.cm f.point Fp2.zero

noncomputable def formOfGenerated (cl : List Block.ZClaim) (hg : Generated cl) : TokenForm :=
  ⟨Classical.choose hg, Classical.choose (Classical.choose_spec hg),
    Classical.choose (Classical.choose_spec (Classical.choose_spec hg))⟩

theorem formOfGenerated_parts (cl : List Block.ZClaim) (hg : Generated cl) :
    claimParts cl = claimParts [(formOfGenerated cl hg).tokenZClaim] :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hg))

/-- Original token-program inputs, with no success or shape field. -/
structure TokenCut where
  table : Table
  tree : MerkleLevels 11
  active : Bool
  claims : List Block.ZClaim
  transcript : Tr

def TokenCut.programme {L : ℕ} (hL : 2 ^ 20 ≤ L) (c : TokenCut) :=
  openingAuditFixedProg L hL JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom c.table c.tree c.active
    (tokenEpHdrOk c.claims 1 256) c.claims c.transcript

/-- Native token data and its public claim metadata. -/
structure NativeToken (Dt : Type) where
  form : TokenForm
  data : PcsStdData GF shdP_K Dt shdP_teSpec 256

noncomputable def tokenOfCut {Dt : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tokOf : Dt → (shieldS0.Tok → ℕ)) (cut : TokenCut) (hg : Generated cut.claims)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((cut.programme hL).res H v base).1 = some o) : NativeToken Dt :=
  let f := formOfGenerated cut.claims hg
  ⟨f, programmeData hL JTrTag.stage.key tokOf cut.table cut.tree cut.active cut.claims f.cd f.cm f.point
    (formOfGenerated_parts cut.claims hg) cut.transcript H v base o hok⟩

theorem tokenOfCut_form {Dt : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tokOf : Dt → (shieldS0.Tok → ℕ)) (cut : TokenCut) (hg : Generated cut.claims)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((cut.programme hL).res H v base).1 = some o) :
    (tokenOfCut hL tokOf cut hg H v base o hok).form = formOfGenerated cut.claims hg := by
  dsimp only [tokenOfCut]

/-- One-sided native normal form; table and transcript affect only the proof
of the already drawn public guards. -/
theorem tokenOfCut_normal {Dt : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tokOf : Dt → (shieldS0.Tok → ℕ)) (cut : TokenCut) (hg : Generated cut.claims)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((cut.programme hL).res H v base).1 = some o)
    (hh : tokenEpHdrOk [(formOfGenerated cut.claims hg).tokenZClaim] 1 256 = true)
    (ha : openingAuditOk (fpVec v base 1) (fpVec v (base + 1) 6) 6 3 = true) :
    (tokenOfCut hL tokOf cut hg H v base o hok).data =
      auditedTokenData tokOf (tokenIndices v (base + 9)) (formOfGenerated cut.claims hg).cd
        (formOfGenerated cut.claims hg).cm (formOfGenerated cut.claims hg).point
        (fpVec v base 1) (fpVec v (base + 1) 6) hh ha := by
  dsimp only [tokenOfCut]
  exact programmeData_normal hL JTrTag.stage.key tokOf cut.table cut.tree cut.active cut.claims
    _ _ _ (formOfGenerated_parts cut.claims hg) cut.transcript H v base o hok hh ha

/-- Complete original opening recovery using reference claim metadata. The
native view is evaluated at the actual input and its actual native coins. -/
theorem reference_cut_opening {Dt Hdr : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tag : MTag) (tokOf : Dt → (shieldS0.Tok → ℕ))
    (cut ref : TokenCut) (hparts : claimParts cut.claims = claimParts ref.claims)
    (hg : Generated ref.claims) (d : Dt) (c : PcsStdCoins GF shdP_teSpec)
    (htable : cut.table = shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c))
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o ro : Block.OpeningZk)
    (hok : ((cut.programme hL).res H v base).1 = some o)
    (hr : ((ref.programme hL).res H v base).1 = some ro) :
    let N := tokenOfCut hL tokOf ref hg H v base ro hr
    o = openToken (tokenIndices v (base + 9)) N.form.tokenZClaim (fpVec v base 1) cut.tree (N.data.view d c) := by
  intro N
  let f := formOfGenerated ref.claims hg
  have hp := hparts.trans (formOfGenerated_parts ref.claims hg)
  have guards := programme_guards hL JTrTag.stage.key ref.table ref.tree ref.active ref.claims
    f.cd f.cm f.point (formOfGenerated_parts ref.claims hg) ref.transcript H v base ro hr
  have hn := tokenOfCut_normal hL tokOf ref hg H v base ro hr guards.1 guards.2
  have hactual := hok
  change ((openingAuditFixedProg L hL JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom
    cut.table cut.tree cut.active (tokenEpHdrOk cut.claims 1 256) cut.claims cut.transcript).res H v base).1 = some o at hactual
  rw [htable] at hactual
  let T := shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)
  let D := programmeData hL JTrTag.stage.key tokOf T cut.tree cut.active cut.claims
    f.cd f.cm f.point hp cut.transcript H v base o hactual
  have ho := programme_opening (Hdr := Hdr) hL JTrTag.stage.key tag tokOf d c cut.tree cut.active cut.claims
    f.cd f.cm f.point hp cut.transcript H v base o hactual
  have hd := programmeData_normal hL JTrTag.stage.key tokOf T cut.tree cut.active cut.claims
    f.cd f.cm f.point hp cut.transcript H v base o hactual guards.1 guards.2
  have he : D = N.data := hd.trans hn.symm
  have hf : N.form = f := tokenOfCut_form hL tokOf ref hg H v base ro hr
  rw [hf]
  exact ho.trans (congrArg (fun B : PcsStdData GF shdP_K Dt shdP_teSpec 256 =>
    openToken (tokenIndices v (base + 9)) f.tokenZClaim (fpVec v base 1) cut.tree (B.view d c)) he)

/-- Actual original token-program inputs at a global endpoint packet. -/
noncomputable def endTokenCut {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends) : TokenCut :=
  let P := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let st := mkStartState s h.header h.source
  let ei := incEndAt hL C s st h.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
    e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 H v jInOpenBase
  ⟨s.token,h.token,e.input.slots.2.2.1.isSome && ei.mah.1.isSome,ei.cur.acc.claims.inp,ei.mah.2⟩

theorem endTokenCut_generated {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    Generated (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e).claims :=
  ends_generated hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e he

theorem endTokenCut_success {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    (((endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e).programme hL).res
      H v (jInOpenBase + 338)).1 = some e.token := by
  have hk := he.2.2.2.2.2.1
  dsimp only [endTokenCut,TokenCut.programme,incEndAt] at hk ⊢
  exact hk

theorem endTokenCut_table {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends) :
    (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e).table =
      shdP_epTable (Hdr := Unit) cfg.P₀.stageTag x.val (jTeCoinsToEpx cs.1.1.1.1) := by
  exact sampled_token_table (dInstStatic cfg (verdictOf x)) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x.val (cfg.hStmt₀.symm ▸ hvOf x) dBase cs

theorem endTokenCut_tree {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends) :
    (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e).tree = levelsOfV v 11 0 := by
  dsimp only [endTokenCut,headAt]


theorem endTokenCut_parts {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂) :
    claimParts (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁).claims =
      claimParts (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂).claims := by
  have hp := SolB1DPhaseValues.ends_heads_parts hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁ e₂ h₁ h₂
  exact hp.2.2.1.inp

/-- Reference construction uses the public admissible-input type directly;
there is no transport through a private input or endpoint coin. -/
noncomputable def nativeTokenOfEnds {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (verdict : ℕ) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) : NativeToken (AdmissibleFor R verdict) :=
  tokenOfCut hL (fun y : AdmissibleFor R verdict => y.val)
    (endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e)
    (endTokenCut_generated hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e he)
    H v (jInOpenBase + 338) e.token (endTokenCut_success hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e he)

/-- Exact actual token opening at reference data, with its cache replaced
by the public fixed-answer cache, including all ordered repeated samples. -/
theorem ends_reference_token {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (verdict : ℕ) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂)
    (y : AdmissibleFor R verdict) (hy : x₁.val = y.val) :
    let N := nativeTokenOfEnds hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v verdict e₂ h₂
    e₁.token = openToken (tokenIndices v (jInOpenBase + 338 + 9)) N.form.tokenZClaim
      (fpVec v (jInOpenBase + 338) 1) (levelsOfV v 11 0) (N.data.view y cs₁.1.1.1.1) := by
  intro N
  let c₁ := endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁
  let c₂ := endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂
  have ht : c₁.table = shdP_epTable (Hdr := Unit) cfg.P₀.stageTag y.val (jTeCoinsToEpx cs₁.1.1.1.1) :=
    (endTokenCut_table hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁).trans
      (congrArg (fun tok => shdP_epTable (Hdr := Unit) cfg.P₀.stageTag tok (jTeCoinsToEpx cs₁.1.1.1.1)) hy)
  have hp := endTokenCut_parts hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁ e₂ h₁ h₂
  have hh := reference_cut_opening (Hdr := Unit) hL cfg.P₀.stageTag (fun y : AdmissibleFor R verdict => y.val)
    c₁ c₂ hp (endTokenCut_generated hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂ h₂)
    y cs₁.1.1.1.1 ht H v (jInOpenBase + 338) e₁.token e₂.token
    (endTokenCut_success hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁ h₁)
    (endTokenCut_success hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂ h₂)
  have htree := endTokenCut_tree hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁
  exact hh.trans (congrArg (fun tree : MerkleLevels 11 =>
    openToken (tokenIndices v (jInOpenBase + 338 + 9)) N.form.tokenZClaim
      (fpVec v (jInOpenBase + 338) 1) tree (N.data.view y cs₁.1.1.1.1)) htree)

/-- Fully native idle data for refused vectors or empty verdict classes. -/
noncomputable def idleToken (R : ClassifyRunPublicP shieldS0) (verdict : ℕ) : NativeToken (AdmissibleFor R verdict) :=
  ⟨⟨SolB1DTokenWeights.fixtureCd,SolB1DTokenWeights.fixtureCm,SolB1DTokenWeights.fixturePoint⟩,
    auditedTokenData (fun y : AdmissibleFor R verdict => y.val) (fun _ => 0)
      SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint
      [Fp2.one] SolB1DTokenWeights.fixtureProx SolB1DTokenWeights.fixture_header SolB1DTokenWeights.fixture_audit⟩

/-- One public reference input and one public reference coin are chosen per
verdict and fixed-answer vector; evaluated inputs do not enter this choice. -/
noncomputable def nativeTokenServing {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hc : Nonempty (AdmissibleFor R verdict)) : NativeToken (AdmissibleFor R verdict) :=
  let xr := asAdm (Classical.choice hc)
  let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
  let ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
  let er := SolB1DViewTransport.chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
  nativeTokenOfEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) verdict er
    (SolB1DViewTransport.chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar)

/-- Total native token data at exact256 counts, with only public setup
arguments and the public fixed-answer vector. -/
noncomputable def nativeTokenTotal {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ) : NativeToken (AdmissibleFor R verdict) := by
  classical
  exact if hx0 : Nonempty (JAdmInput R) then
    if ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v then
      if hc : Nonempty (AdmissibleFor R verdict) then
        nativeTokenServing hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v verdict ha hc
      else idleToken R verdict
    else idleToken R verdict
  else idleToken R verdict

theorem nativeTokenTotal_serving {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hc : Nonempty (AdmissibleFor R verdict)) :
    nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v verdict =
      nativeTokenServing hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v verdict ha hc := by
  classical
  simp only [nativeTokenTotal,dite_eq_left hx0,dite_eq_left ha,dite_eq_left hc]

/-- Refused fixed-answer vectors select the native idle component. -/
theorem nativeTokenTotal_refused {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : ¬ jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v verdict = idleToken R verdict := by
  classical
  simp only [nativeTokenTotal,dite_eq_left hx0,dite_eq_right ha]

/-- Serving implies an exact actual token opening at the total native data
for every admissible input and every original full native coin. -/
theorem total_token_value {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v verdict
    e.token = openToken (tokenIndices (extend v) (jInOpenBase + 338 + 9)) N.form.tokenZClaim
        (fpVec (extend v) (jInOpenBase + 338) 1) (levelsOfV (extend v) 11 0) (N.data.view y cs.1.1.1.1) := by
  intro N
  let hc : Nonempty (AdmissibleFor R verdict) := ⟨y⟩
  let xr := asAdm (Classical.choice hc)
  let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
  have ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
  let er := SolB1DViewTransport.chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
  have hr := SolB1DViewTransport.chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
  have hv : verdictOf (asAdm y) = verdictOf xr := (verdict_asAdm y).trans (verdict_asAdm (Classical.choice hc)).symm
  have hh := ends_reference_token hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) xr hv cs cr
    (fun _ => zeroDig) (extend v) verdict e er he hr y rfl
  have hn := nativeTokenTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v verdict ha hc
  have heq : N = nativeTokenOfEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) verdict er hr := hn
  rw [heq]
  exact hh


open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (nativeAH_total)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (phaseDraws)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues (InputFacts OutputFacts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (inputSum outputSum)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (openA openH)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jOutOpenBase)

/-- All five actual native endpoint PCS data, at the exact original
endpoint specification and all five256-column counts. -/
noncomputable def nativeEndpointsTotal {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ) :
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec AstParams.astKs :=
  ⟨(nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v verdict).data,
    (nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict).input,
    (nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict).output⟩

/-- A single actual global endpoint packet agrees with all five total
native views, including the complete returned wire values and public paths. -/
theorem endpoints_total_openings {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let xr := asAdm (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))
    let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
    let ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
    let er := SolB1DViewTransport.chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
    let sr := dSampleStatic R hR hW hIn hOut cfg dBase xr cr
    let hr := headAt hL cfg hdom hsh cr sr (verdictOf xr) (fun _ => zeroDig) (extend v)
    let str := mkStartState sr hr.header hr.source
    let cir := cursorOf str er.input.slots.2.1 er.input.slots.2.2.1 er.input.slots.2.2.2
    let cor := cursorOf er.stages.block.1 er.output.slots.2.1 er.output.slots.2.2.1 er.output.slots.2.2.2
    let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
    let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
    let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v verdict
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e ∧
      ∃ (fi : InputFacts Di cir.acc.claims.a cir.acc.claims.h)
        (fo : OutputFacts Do cor.acc.claims.a cor.acc.claims.h),
      e.token = openToken (tokenIndices (extend v) (jInOpenBase + 338 + 9)) N.form.tokenZClaim
        (fpVec (extend v) (jInOpenBase + 338) 1) (levelsOfV (extend v) 11 0) (E.te.view y cs.1.1.1.1) ∧
      e.inOpen.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di cir.acc.claims.a fi.auditA (levelsOfV (extend v) 14 (jInBase + 4)) (E.inAH.view y cs.1.1.1.2.1) ∧
      e.inOpen.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (cir.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH (levelsOfV (extend v) 14 (jInBase + 4 + inputAMLen)) (E.inAH.view y cs.1.1.1.2.1) ∧
      e.outOpen.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do cor.acc.claims.a fo.auditA (levelsOfV (extend v) 14 jOutBase) (E.outAH.view y cs.1.1.1.2.2) ∧
      e.outOpen.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (cor.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH (levelsOfV (extend v) 14 (jOutBase + outputAMLen)) (E.outAH.view y cs.1.1.1.2.2) := by
  intro xr cr ar er sr hr str cir cor Di Do N E
  obtain ⟨e,he,fi,fo,hia,hih,hoa,hoh⟩ := SolB1DGlobalValues.total_opening_values_public_trees
    hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict ha y cs
  have ht := total_token_value hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v verdict ha y cs e he
  refine ⟨e,he,fi,fo,?_,?_,?_,?_,?_⟩
  · exact ht
  · exact hia
  · exact hih
  · exact hoa
  · exact hoh

open SolB1DFixedDraws (fixtureAnswers fixtureTr)
open SolB1DTreeValues (fixtureTokenCoins)
open SolB1DTokenOpen (fixtureTokenTable fixtureTokenClaim fixture_programme_pass fixture_zero_scalar_refuses)

def tokenTotalInputNV : AdmissibleFor AdmTokSJ.admRunS 0 := ⟨AdmTokSJ.admTokS,AdmTokSJ.admTokS_admissible⟩
noncomputable def tokenTotalCutNV (tree : MerkleLevels 11) : TokenCut :=
  ⟨fixtureTokenTable,tree,true,[fixtureTokenClaim],fixtureTr⟩

theorem token_total_generated_nv (tree : MerkleLevels 11) : Generated (tokenTotalCutNV tree).claims :=
  ⟨SolB1DTokenWeights.fixtureCd,SolB1DTokenWeights.fixtureCm,SolB1DTokenWeights.fixturePoint,rfl⟩

noncomputable def tokenTotalValueNV (tree : MerkleLevels 11) : Block.OpeningZk :=
  SolB1DPcsProg.value shdP_epPrm 11 6 1 1 fixtureTokenTable tree [fixtureTokenClaim] fixtureAnswers 38

theorem token_total_accept_nv (tree : MerkleLevels 11) :
    (((tokenTotalCutNV tree).programme (by decide : 2 ^ 20 ≤ 2 ^ 20)).res
      (fun _ => zeroDig) fixtureAnswers 38).1 = some (tokenTotalValueNV tree) := by
  dsimp only [TokenCut.programme,tokenTotalCutNV,tokenTotalValueNV]
  rw [SolB1DPcsProg.opening_value (by decide),fixture_programme_pass,ite_eq_left rfl]

noncomputable def tokenTotalNativeNV (tree : MerkleLevels 11) : NativeToken (AdmissibleFor AdmTokSJ.admRunS 0) :=
  tokenOfCut (by decide : 2 ^ 20 ≤ 2 ^ 20) (fun y : AdmissibleFor AdmTokSJ.admRunS 0 => y.val)
    (tokenTotalCutNV tree) (token_total_generated_nv tree) (fun _ => zeroDig) fixtureAnswers 38
    (tokenTotalValueNV tree) (token_total_accept_nv tree)

/-- The checked reference-cut theorem reconstructs a genuinely accepting
native table, using the generated form chosen by the constructor itself. -/
theorem token_total_recover_nv (tree : MerkleLevels 11) :
    tokenTotalValueNV tree = openToken (tokenIndices fixtureAnswers (38 + 9)) (tokenTotalNativeNV tree).form.tokenZClaim
      (fpVec fixtureAnswers 38 1) tree ((tokenTotalNativeNV tree).data.view tokenTotalInputNV fixtureTokenCoins) := by
  have ht : (tokenTotalCutNV tree).table =
      shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag tokenTotalInputNV.val (jTeCoinsToEpx fixtureTokenCoins) := by
    dsimp only [tokenTotalCutNV,tokenTotalInputNV]
    unfold fixtureTokenTable
    rfl
  exact reference_cut_opening (Hdr := Unit) (by decide : 2 ^ 20 ≤ 2 ^ 20) SolB1DEncoder.fixtureTag
    (fun y : AdmissibleFor AdmTokSJ.admRunS 0 => y.val) (tokenTotalCutNV tree) (tokenTotalCutNV tree)
    rfl (token_total_generated_nv tree) tokenTotalInputNV fixtureTokenCoins ht (fun _ => zeroDig) fixtureAnswers 38
    (tokenTotalValueNV tree) (tokenTotalValueNV tree) (token_total_accept_nv tree) (token_total_accept_nv tree)

theorem token_total_zero_refuses_nv (tree : MerkleLevels 11) :
    (((tokenTotalCutNV tree).programme (by decide : 2 ^ 20 ≤ 2 ^ 20)).res
      (fun _ => zeroDig) (fun _ => zeroDig) 38).1 = none := by
  have hn := fixture_zero_scalar_refuses tree
  rw [SolB1DPcsProg.opening_value (by decide)] at hn
  dsimp only [TokenCut.programme,tokenTotalCutNV]
  rw [SolB1DPcsProg.opening_value (by decide)]
  exact hn

/-- Non-vacuity uses the original token PProg, a real native table and the
constructor's chosen generated form; zero scalar answers refuse. This is a
component witness, not a full production serving-vector fixture. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧ Generated [fixtureTokenClaim]
  honestAccepts _ := ∀ tree : MerkleLevels 11,
    ((((tokenTotalCutNV tree).programme (by decide : 2 ^ 20 ≤ 2 ^ 20)).res
      (fun _ => zeroDig) fixtureAnswers 38).1 = some (tokenTotalValueNV tree)) ∧
    (tokenTotalValueNV tree = openToken (tokenIndices fixtureAnswers (38 + 9)) (tokenTotalNativeNV tree).form.tokenZClaim
      (fpVec fixtureAnswers 38 1) tree ((tokenTotalNativeNV tree).data.view tokenTotalInputNV fixtureTokenCoins)) ∧
    (((tokenTotalCutNV tree).programme (by decide : 2 ^ 20 ≤ 2 ^ 20)).res
      (fun _ => zeroDig) (fun _ => zeroDig) 38).1 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨AdmTokSJ.admTokS_admissible,⟨SolB1DTokenWeights.fixtureCd,SolB1DTokenWeights.fixtureCm,
    SolB1DTokenWeights.fixturePoint,rfl⟩⟩,
    fun tree => ⟨token_total_accept_nv tree,token_total_recover_nv tree,token_total_zero_refuses_nv tree⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal
