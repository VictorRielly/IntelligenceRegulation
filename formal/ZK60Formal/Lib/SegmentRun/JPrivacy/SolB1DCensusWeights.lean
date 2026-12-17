/-
Original joint preprocessing at the actual retained census claims.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCensusTerms

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusWeights

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestShield ZK60.ZKHonest
open ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gJ fpAt jointBatPos batchTerms termsWList termsOnly)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk jTerms selTerms)
open private jntPrepTuple from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
open private canon_true_iff from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape

/-- ORIGINAL batching succeeds on the same canonical term table, for ANY canonical retained values.
The required point geometry is derived from the original selected table metadata. -/
theorem census_weights_batch (Sel : Fin sites → SiteSel) (hsel : ∀ i, SelOk (Sel i)) (claims : List SiteJ)
    (ht : claims.map (fun c => c.terms) = jTerms Sel) (hv : ∀ c ∈ claims, canon c.value = true)
    (u : ℕ → Dig) (p : ℕ) :
    ∃ tgt ts, claimBatch gJ.rowVars gJ.width true [(0,claims.map fun c => (c.terms,c.value))]
      (fpAt u p sites) = some (tgt,ts) ∧ canon tgt = true := by
  have hl := congrArg List.length ht
  simp only [List.length_map,jTerms,List.length_ofFn] at hl
  apply TowerTotal.claimBatch_true_total
  · decide +kernel
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,
      ZkSDRead.fpAt,List.length_range]
    exact hl
  · intro g hg c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    subst g
    change c ∈ claims.map (fun q => (q.terms,q.value)) at hc
    obtain ⟨c0,hmem,rfl⟩ := List.mem_map.mp hc
    exact hv c0 hmem
  · intro w hw
    rw [ZkSDJCen.fpAt_ofFn] at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (canon_true_iff _).2 (challengeFp2Of_canon _)
  · intro g hg c hc m hm pt hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    subst g
    change c ∈ claims.map (fun q => (q.terms,q.value)) at hc
    obtain ⟨c0,hmem,rfl⟩ := List.mem_map.mp hc
    have hmemb : c0.terms ∈ jTerms Sel := by
      rw [← ht]
      exact List.mem_map_of_mem hmem
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hmemb
    rw [← he] at hm
    exact SolB1DTowerWeights.towerWeights_site_point i.val (Sel i) (hsel i) m hm pt hp

/-- Original preprocessing on the SAME claim list gives the COMPLETE public coefficient words. -/
theorem census_weights_prep (Sel : Fin sites → SiteSel) (hsel : ∀ i, SelOk (Sel i)) (claims : List SiteJ)
    (ht : claims.map (fun c => c.terms) = jTerms Sel) (hv : ∀ c ∈ claims, canon c.value = true)
    (u : ℕ → Dig) (p : ℕ) (source : Committed) :
    (jntPrepTuple OutWire.shield3bOutJointGeo source claims (fpAt u p sites)).2.1 =
      termsWList gJ [(0,jTerms Sel)] (fpAt u p sites) := by
  obtain ⟨tgt,ts,hb,_⟩ := census_weights_batch Sel hsel claims ht hv u p
  have hterms := ZkSDRead.claimBatch_snd hb
  have hn : termsOnly [(0,claims.map fun c => (c.terms,c.value))] = [(0,jTerms Sel)] := by
    simp only [termsOnly,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rw [ht]
  rw [hn] at hterms
  dsimp only at hterms
  unfold jntPrepTuple
  dsimp only
  unfold gJ at hb
  rw [hb,Option.getD_some,hterms]
  rfl

/-- The original claim-batch target word on an arbitrary public claim list. -/
def censusJointTargetWords (claims : List SiteJ) (u : ℕ → Dig) (p : ℕ) : Fp2 :=
  ((claimBatch gJ.rowVars gJ.width true [(0,claims.map fun c => (c.terms,c.value))]
    (fpAt u p sites)).getD (Fp2.zero,[])).1

/-- Canonicality is proved over an ABSTRACT original claim list, before applying actual retained providers. -/
theorem census_weights_target_canon (Sel : Fin sites → SiteSel) (hsel : ∀ i, SelOk (Sel i)) (claims : List SiteJ)
    (ht : claims.map (fun c => c.terms) = jTerms Sel) (hv : ∀ c ∈ claims, canon c.value = true)
    (u : ℕ → Dig) (p : ℕ) : canon (censusJointTargetWords claims u p) = true := by
  obtain ⟨tgt,ts,hb,hcan⟩ := census_weights_batch Sel hsel claims ht hv u p
  unfold censusJointTargetWords
  rw [hb,Option.getD_some]
  exact hcan

/-- The SAME original preprocessing target is this pure word reader, independently of private source cells. -/
theorem census_weights_target_source (claims : List SiteJ) (u : ℕ → Dig) (p : ℕ) (source : Committed) :
    (jntPrepTuple OutWire.shield3bOutJointGeo source claims (fpAt u p sites)).1.1 =
      censusJointTargetWords claims u p := rfl

/-- The ORIGINAL joint binder squeezes the same public batch weights, at its actual fixed answer positions. -/
theorem census_weights_bind_draws {L : ℕ} (hL : 2 ^ 20 ≤ L) (root : Dig) (claims : List SiteJ)
    (outer : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerBindProg L hL root claims outer).res H u base).1 = fpAt u (jointBatPos base 0) sites := by
  unfold B1TowerJnt.jointTowerBindProg
  rw [PProg.res_andThen H u _ _ B1TowerJnt.jointOuterAbsLen base
    (trAbsOpsFixedProg_pad_ptLen hL .stage B1TowerJnt.jointOuterAbsLen outer _ _)]
  rw [B1PackRes.trChallengeFp2VecKeyed_res L (by omega) B1SliceCore.JTrTag.stage.key H u sites _ _]
  unfold fpAt jointBatPos
  rw [Nat.add_zero]

open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusRun (censusRetained censusRetainedClaims)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs astJointRung)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- The original joint batched target word, reconstructed ONLY from existing retained views and public answers. -/
noncomputable def censusJointTargetRead (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (seg : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec seg) (astQs seg)) : Fp2 :=
  censusJointTargetWords (censusRetainedClaims B hdom hsh hx0 hPins W v vd x1 x2)
    (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0)

variable (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

include ha in
/-- EVERY admitted branch supplies the original canonical terms and values; no original census or claim equation is a premise. -/
theorem census_weights_claim_fields :
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)
    let claims := censusRetainedClaims B hdom hsh hx0 hPins W v vd x1 x2
    claims.map (fun c => c.terms) = jTerms (ZkSDSelMap.selOf cfg hx0 (vJ B W v)) ∧
      ∀ c ∈ claims, canon c.value = true := by
  intro x1 x2 claims
  have h := SolB1DCensusTerms.census_retained_claim_fields B hdom hsh hx0 hPins W v vd x1 x2
    (SolB1DCensusRun.census_retained_some B hdom hsh hx0 hPins W v vd ha y cs)
  have he : ZkSDSelMap.siteSel (incCfg cfg vd) (extend (vJ B W v)) = ZkSDSelMap.selOf cfg hx0 (vJ B W v) :=
    funext fun i => ZkSDSelAt.selOf_verdict cfg hx0 vd (vJ B W v) i
  rw [he] at h
  exact h

include ha in
/-- Original preprocessing on the ACTUAL existing view providers yields the current first parameter's COMPLETE matrix.
Original claim-batch guards, full coefficient length and canonicality are discharged internally. -/
theorem census_weights_view_prep (source : Committed) :
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)
    let claims := censusRetainedClaims B hdom hsh hx0 hPins W v vd x1 x2
    let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo source claims
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) sites)).2.1
    coeff = termsWList gJ [(0,jTerms (ZkSDSelMap.selOf cfg hx0 (vJ B W v)))]
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) sites) ∧
      coeff.length = gJ.rows * gJ.width ∧ (∀ x ∈ coeff, x.Canon) ∧
      towerRowsMatrix gJ.rows gJ.width coeff = (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.w ∧
      canon (censusJointTargetRead B hdom hsh hx0 hPins W v vd x1 x2) = true := by
  intro x1 x2 claims coeff
  have hf := census_weights_claim_fields B hdom hsh hx0 hPins W v vd ha y cs
  have hs := ZkSDSelMap.selOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha
  have hc := census_weights_prep _ hs claims hf.1 hf.2 (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) source
  change coeff = _ at hc
  have hw := SolB1DTowerWeights.towerWeights_joint_at B hdom hsh hx0 W v ha
  refine ⟨hc,?_,?_,?_,?_⟩
  · rw [hc]; exact hw.2.1
  · rw [hc]; exact hw.2.2
  · rw [hc]; exact (SolB1DTowerWeights.towerWeights_joint_param B hdom hsh hx0 W v).symm
  · exact census_weights_target_canon _ hs claims hf.1 hf.2 _ _

include ha in
/-- The SAME original whole-run joint tower gets the exact existing-view target and current coefficient matrix.
Its native census/claims are DERIVED from original execution cuts; no census, source, target or matrix equation is a premise. -/
theorem census_weights_native (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let before := e.stages.block.1
    let eo := outEndAt hL cs (incCfg cfg vd) s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    let prep := jntPrepTuple OutWire.shield3bOutJointGeo before.owner.sourceSeal.source eo.claims
      ((B1TowerJnt.jointTowerBindProg L hL before.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
        (fun _ => zeroDig) u ZkSDRead.jointBase).1
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)
    prep.1.1 = censusJointTargetRead B hdom hsh hx0 hPins W v vd x1 x2 ∧
      prep.2.1 = termsWList gJ [(0,jTerms (ZkSDSelMap.selOf cfg hx0 (vJ B W v)))]
        (fpAt u (jointBatPos ZkSDRead.jointBase 0) sites) ∧
      prep.2.1.length = gJ.rows * gJ.width ∧ (∀ x ∈ prep.2.1, x.Canon) ∧
      towerRowsMatrix gJ.rows gJ.width prep.2.1 = (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.w := by
  intro u s before eo prep x1 x2
  dsimp only [prep]
  rw [census_weights_bind_draws hL before.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2
    (fun _ => zeroDig) u ZkSDRead.jointBase]
  have hclaims := SolB1DCensusRun.census_retained_claims B hdom hsh hx0 hPins W v vd ha y cs e he
  have hp := census_weights_view_prep B hdom hsh hx0 hPins W v vd ha y cs before.owner.sourceSeal.source
  dsimp only at hclaims hp
  rw [hclaims] at hp
  refine ⟨?_,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
  unfold censusJointTargetRead
  rw [hclaims]
  exact census_weights_target_source _ _ _ _

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- The delivered REAL deployed accepting answer vector realizes the full first matrix and target readback
for every admitted verdict/input and every original installed coin. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB) (source : Committed),
        let x1 := ((towSideAt B admDom admSh ⟨x⟩).D1 (epTot B admDom admSh CompleteSVJ.jConfigPinsS_adm) W v vd).view y
          (proofCoins B admDom admSh ⟨x⟩ W v cs)
        let x2 := fun seg => (d2At B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd seg).view y
          (proofCoins B admDom admSh ⟨x⟩ W v cs) (cs.1.2 seg)
        let claims := censusRetainedClaims B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd x1 x2
        let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo source claims
          (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) sites)).2.1
        coeff.length = gJ.rows * gJ.width ∧ (∀ w ∈ coeff, w.Canon) ∧
          towerRowsMatrix gJ.rows gJ.width coeff = (astJointRung ((towSideAt B admDom admSh ⟨x⟩).jdOf W v)).P.w ∧
          canon (censusJointTargetRead B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd x1 x2) = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  refine ⟨v,ha,?_⟩
  intro vd y cs source
  exact (census_weights_view_prep B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs source).2

/-- One original claim-batch geometry guard at the REAL installed joint shape.
Only the term's point length changes in the failure control; no dense weight array is evaluated. -/
def censusWeightsFixture (bad : Bool) : Option (Fp2 × List WTerm) :=
  claimBatch gJ.rowVars gJ.width true
    [(0,[([{row := 0,column := 0,log := 0,coef := Fp2.one,point := if bad then some [Fp2.one] else some []}],Fp2.one)])]
    [Fp2.one]

/-- The ORIGINAL batch accepts the bounded claim and refuses the SAME claim after the point-length change. -/
theorem nonVacuity_discriminates : (censusWeightsFixture false).isSome = true ∧
    (censusWeightsFixture true).isSome = false := by decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusWeights
