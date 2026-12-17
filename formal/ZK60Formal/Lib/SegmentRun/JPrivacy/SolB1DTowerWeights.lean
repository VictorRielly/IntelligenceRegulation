/-
Original first-rung weight arrays at the deployed public term readers.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerWeights

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (initialWeights Committed)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gJ gB fpAt batchTerms termsWList termsOnly tableOf jointBatPos blkBatPos)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkTowerClaims)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk jTerms selTerms)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk tA tH)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)

open private jntPrepTuple from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private canon_true_iff from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal

/-- The ORIGINAL weight builder's default is unreachable on bounded terms; no evaluation of its large array. -/
theorem towerWeights_total (s : Shp) (terms : List WTerm)
    (hb : ∀ t ∈ terms, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width) :
    let coeff := (initialWeights s terms).getD []
    initialWeights s terms = some coeff ∧ coeff.length = s.rows * s.width ∧ ∀ x ∈ coeff, x.Canon := by
  obtain ⟨w,hw,hl,hc⟩ := TowerTotal.initialWeights_total s terms hb
  rw [hw,Option.getD_some]
  refine ⟨rfl,hl,?_⟩
  intro x hx
  exact (canon_true_iff x).1 (hc x hx)

/-- Existing joint census bounds discharge every native initialWeights row/column guard. -/
theorem towerWeights_joint_fit (Sel : Fin ZK60.J.sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (u : ℕ → Dig) (p : ℕ) :
    ∀ t ∈ batchTerms [(0,jTerms Sel)] (fpAt u p ZK60.J.sites),
      t.1 < gJ.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ gJ.width := by
  intro t ht
  obtain ⟨i,m,hm,rfl⟩ := ZkSDJCen.batch_mem ht
  obtain ⟨hr,hc⟩ := ZkSDJCen.selTerms_fit (hsel i) i m hm
  exact ⟨by simpa only [Nat.zero_add] using hr,hc⟩

/-- The SAME original joint weight list succeeds and has ALL native size/canonical facts. -/
theorem towerWeights_joint (Sel : Fin ZK60.J.sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (u : ℕ → Dig) (p : ℕ) :
    let coeff := termsWList gJ [(0,jTerms Sel)] (fpAt u p ZK60.J.sites)
    initialWeights gJ (batchTerms [(0,jTerms Sel)] (fpAt u p ZK60.J.sites)) = some coeff ∧
      coeff.length = gJ.rows * gJ.width ∧ ∀ x ∈ coeff, x.Canon :=
  towerWeights_total gJ _ (towerWeights_joint_fit Sel hsel u p)

/-- All logical-union block coefficient words follow from the ORIGINAL selected terms and arbitrary public draws. -/
theorem towerWeights_block (S : BlkSel) (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) :
    let coeff := termsWList (unionShape gB) [(0,tA S),(gB.a.rows,tH S)] (fpAt u p blkTowerClaims)
    initialWeights (unionShape gB) (batchTerms [(0,tA S),(gB.a.rows,tH S)] (fpAt u p blkTowerClaims)) = some coeff ∧
      coeff.length = (unionShape gB).rows * (unionShape gB).width ∧ ∀ x ∈ coeff, x.Canon :=
  towerWeights_total (unionShape gB) _ (ZkSDBCen.batch_fit hS u p)

/-- ORIGINAL joint parameter weight matrix is exactly the original reader vector's row-major matrix. -/
theorem towerWeights_joint_reader (Sel : Fin ZK60.J.sites → SiteSel) (u : ℕ → Dig) (b : ℕ) :
    (AstParams.astJointRung (ZkSDRead.jointDrawsAt u b (jTerms Sel))).P.w =
      SolB1DTowerRows.towerRowsMatrix gJ.rows gJ.width
        (termsWList gJ [(0,jTerms Sel)] (fpAt u (jointBatPos b 0) ZK60.J.sites)) := by
  rw [ZkSDJCen.astJointRung_w,ZkSDJCen.jointDrawsAt_w]
  exact (SolB1DTowerRows.towerRows_matrix_tableOf gJ.rows gJ.width _).symm

/-- ORIGINAL block parameter matrices use the SAME full A/H-union word order. -/
theorem towerWeights_block_reader (S : BlkSel) (u : ℕ → Dig) (b : ℕ) (k : Fin ZK60.J.blocks) :
    (AstParams.astBlkRung (ZkSDRead.blkDrawsAt k u b (tA S) (tH S))).P.w =
      SolB1DTowerRows.towerRowsMatrix (unionShape gB).rows (unionShape gB).width
        (termsWList (unionShape gB) [(0,tA S),(gB.a.rows,tH S)] (fpAt u (blkBatPos b 0) blkTowerClaims)) := by
  rw [ZkSDBCen.astBlkRung_w,ZkSDBCen.blkDrawsAt_w]
  exact (SolB1DTowerRows.towerRows_matrix_tableOf (unionShape gB).rows (unionShape gB).width _).symm

/-- The original projected census terms are independent of the supplied terminal value. -/
theorem towerWeights_site_terms (i : ℕ) (s : SiteSel) (hs : SelOk s) (x : Fp2) :
    (WideExec.projectSite (i,ZkSDJCen.selTc s x)).terms = selTerms i s := by
  obtain ⟨_,_,_,_,_,hlog,o,κ,hsl,_⟩ := hs
  unfold ZkSDJCen.selTc
  rw [ZkSDJCen.selRec_eq s o κ hsl hlog x,Option.getD_some]
  exact (ZkSDJCen.selTerms_eq i s o κ hsl hlog x).symm

/-- ORIGINAL projected census preserves the terminal's native canonical word. -/
theorem towerWeights_site_value (i : ℕ) (s : SiteSel) (hs : SelOk s) (x : Fp2) :
    (WideExec.projectSite (i,ZkSDJCen.selTc s x)).value = x := by
  obtain ⟨_,_,_,_,_,hlog,o,κ,hsl,_⟩ := hs
  unfold ZkSDJCen.selTc
  rw [ZkSDJCen.selRec_eq s o κ hsl hlog x,Option.getD_some]
  exact ZK60.J.Run.fromW2_w2 x

/-- Every ORIGINAL selected data term has the native point length; the mask terms remain point-free. -/
theorem towerWeights_site_point (i : ℕ) (s : SiteSel) (hs : SelOk s) :
    ∀ m ∈ selTerms i s, ∀ pt, m.point = some pt → pt.length = m.log := by
  obtain ⟨_,_,_,_,hplen,hlog,o,κ,hsl,_⟩ := hs
  intro m hm pt hp
  rw [ZkSDJCen.selTerms_eq i s o κ hsl hlog Fp2.zero] at hm
  simp only [WideExec.projectSite,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have he := Option.some.inj hp
    rw [← he]
    simpa only [ZK60.J.Run.termJ,ZkSDJCen.selTcOf,List.length_map] using hplen
  · cases hp
  · cases hp

/-- Original census records/projectSite, with terminal words decoded from the existing field-valued view. -/
noncomputable def towerWeightsSites (Sel : Fin ZK60.J.sites → SiteSel) (vals : Fin ZK60.J.sites → shdP_K) : List SiteJ :=
  List.ofFn fun i => WideExec.projectSite (i.val,ZkSDJCen.selTc (Sel i) (ofK shdP_U shdP_hbij (vals i)))

/-- SAME full original projected term list, preserving every site in original order. -/
theorem towerWeightsSites_terms (Sel : Fin ZK60.J.sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (vals : Fin ZK60.J.sites → shdP_K) :
    (towerWeightsSites Sel vals).map (fun c => c.terms) = jTerms Sel := by
  unfold towerWeightsSites jTerms
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact towerWeights_site_terms i.val (Sel i) (hsel i) _

/-- The ORIGINAL claimBatch accepts every native projected census with arbitrary existing view terminal values. -/
theorem towerWeights_joint_batch (Sel : Fin ZK60.J.sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (vals : Fin ZK60.J.sites → shdP_K) (u : ℕ → Dig) (p : ℕ) :
    ∃ tgt terms, claimBatch gJ.rowVars gJ.width true
      [(0,(towerWeightsSites Sel vals).map fun c => (c.terms,c.value))] (fpAt u p ZK60.J.sites) = some (tgt,terms) ∧
      canon tgt = true := by
  apply TowerTotal.claimBatch_true_total
  · decide +kernel
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    simp only [towerWeightsSites,List.length_ofFn,ZkSDRead.fpAt,List.length_range,List.length_map]
  · intro g hg c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    subst g
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    rw [towerWeights_site_value i.val (Sel i) (hsel i)]
    exact (canon_true_iff _).2 (ofK_canon shdP_U shdP_hbij _)
  · intro w hw
    rw [ZkSDJCen.fpAt_ofFn] at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (canon_true_iff _).2 (challengeFp2Of_canon _)
  · intro g hg c hc m hm pt hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    subst g
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    rw [towerWeights_site_terms i.val (Sel i) (hsel i)] at hm
    exact towerWeights_site_point i.val (Sel i) (hsel i) m hm pt hp

/-- Original preprocessing on these SAME projected census records gives the exact public-only coefficient list. -/
theorem towerWeights_joint_prep (Sel : Fin ZK60.J.sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (vals : Fin ZK60.J.sites → shdP_K) (u : ℕ → Dig) (p : ℕ) (source : Committed) :
    (jntPrepTuple OutWire.shield3bOutJointGeo source (towerWeightsSites Sel vals) (fpAt u p ZK60.J.sites)).2.1 =
      termsWList gJ [(0,jTerms Sel)] (fpAt u p ZK60.J.sites) := by
  obtain ⟨tgt,ts,hb,_⟩ := towerWeights_joint_batch Sel hsel vals u p
  have ht := ZkSDRead.claimBatch_snd hb
  have hterms : termsOnly [(0,(towerWeightsSites Sel vals).map fun c => (c.terms,c.value))] = [(0,jTerms Sel)] := by
    simp only [termsOnly,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rw [towerWeightsSites_terms Sel hsel vals]
  rw [hterms] at ht
  dsimp only at ht
  unfold jntPrepTuple
  dsimp only
  unfold ZkSDRead.gJ at hb
  rw [hb,Option.getD_some,ht]
  rfl

private theorem towerWeights_siteClaims (g : BlockSources.SourceLayout) (cs : List Block.ZClaim)
    (claims : List (List TermJ × Fp2)) (hs : BlockSources.siteClaims g cs = some claims) :
    ∀ c ∈ claims, canon c.2 = true ∧ ∀ m ∈ c.1, ∀ pt, m.point = some pt → pt.length = m.log := by
  obtain ⟨_,hlen,_,hat⟩ := ZkSDBSite.siteClaims_at hs
  intro c hc
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hc
  obtain ⟨hi',hone⟩ := hat i (by omega)
  rw [he] at hone
  obtain ⟨_,_,_,_,_,_,_,_,hv,hcan,_⟩ := BlkDotJ.oneSite_facts g hone
  refine ⟨by rw [hv]; exact hcan,?_⟩
  intro m hm pt hp
  exact ((BlkDotJ.site_terms_ok g hone m hm).2.2 pt hp).1

/-- ORIGINAL block source mapping supplies all first-batch value and point guards, including the final balance. -/
theorem towerWeights_block_guards (S : BlkSel) (hS : BlkSelOk S) :
    let groups := [(0,(ZkSDBCen.srcOf S).a),(gB.a.rows,(ZkSDBCen.srcOf S).h)]
    (∀ g ∈ groups, ∀ c ∈ g.2, canon c.2 = true) ∧
    (∀ g ∈ groups, ∀ c ∈ g.2, ∀ m ∈ c.1, ∀ pt, m.point = some pt → pt.length = m.log) := by
  obtain ⟨sa,sh,terms,ha,hh,ht,hsrc⟩ := ZkSDBCen.sel_facts hS
  have hA := towerWeights_siteClaims BlockSources.shieldA S.ac sa ha
  have hH := towerWeights_siteClaims BlockSources.shieldH S.hc sh hh
  intro groups
  unfold groups
  rw [hsrc]
  dsimp only
  constructor
  · intro g hg c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact (hA c hc).1
    · rcases List.mem_append.mp hc with hc | hc
      · exact (hH c hc).1
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        subst c
        exact (canon_true_iff _).2 Fp2.canon_zero
  · intro g hg c hc m hm pt hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact (hA c hc).2 m hm pt hp
    · rcases List.mem_append.mp hc with hc | hc
      · exact (hH c hc).2 m hm pt hp
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        subst c
        obtain ⟨p,_,t,hp',hmt⟩ := BlkDotJ.mapM_flatten_mem (fun p => dataPart BlockSources.shieldH p false)
          S.bal.parts terms ht m hm
        exact ((BlkDotJ.dataTerms_ok hp' m hmt).2.2 pt hp).1

/-- The original block batch accepts the EXISTING selected source, with all source/value/point guards derived. -/
theorem towerWeights_block_batch (S : BlkSel) (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) :
    ∃ tgt terms, claimBatch gB.k gB.a.width true
      [(0,(ZkSDBCen.srcOf S).a),(gB.a.rows,(ZkSDBCen.srcOf S).h)] (fpAt u p blkTowerClaims) = some (tgt,terms) ∧
      canon tgt = true := by
  obtain ⟨hval,hpt⟩ := towerWeights_block_guards S hS
  apply TowerTotal.claimBatch_true_total _ _ _ _ (by decide +kernel) _ hval _ hpt
  · obtain ⟨hA,hH⟩ := ZkSDBCen.lengths hS
    unfold tA at hA
    unfold tH at hH
    simp only [List.length_map] at hA hH
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.length_map,
      ZkSDRead.fpAt,List.length_range]
    rw [hA,hH]
    rfl
  · intro w hw
    rw [ZkSDJCen.fpAt_ofFn] at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (canon_true_iff _).2 (challengeFp2Of_canon _)

/-- Original block preprocessing's COMPLETE coefficient vector is exactly its existing term-only reader. -/
theorem towerWeights_block_prep (S : BlkSel) (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) (a h : Committed) :
    (B1TowerBlk.blkPrepTuple gB (unionShape gB) a h (ZkSDBCen.srcOf S) (fpAt u p blkTowerClaims)).2.2.1 =
      termsWList (unionShape gB) [(0,tA S),(gB.a.rows,tH S)] (fpAt u p blkTowerClaims) := by
  obtain ⟨tgt,ts,hb,_⟩ := towerWeights_block_batch S hS u p
  have ht := ZkSDRead.claimBatch_snd hb
  have hterms : termsOnly [(0,(ZkSDBCen.srcOf S).a),(gB.a.rows,(ZkSDBCen.srcOf S).h)] =
      [(0,tA S),(gB.a.rows,tH S)] := rfl
  rw [hterms] at ht
  dsimp only at ht
  unfold B1TowerBlk.blkPrepTuple
  dsimp only
  rw [hb,Option.getD_some,ht]
  rfl

/-- Replace ONLY terminal values in the existing ordered term list, at its existing global claim indices. -/
noncomputable def towerWeightsRevalue (vals : ℕ → shdP_K) : List (List TermJ × Fp2) → ℕ → List (List TermJ × Fp2)
  | [],_ => []
  | c::cs,n => (c.1,ofK shdP_U shdP_hbij (vals n)) :: towerWeightsRevalue vals cs (n+1)

/-- This value replacement preserves every term, point and source offset in the original order. -/
theorem towerWeights_revalue_terms (vals : ℕ → shdP_K) (cs : List (List TermJ × Fp2)) (n : ℕ) :
    (towerWeightsRevalue vals cs n).map Prod.fst = cs.map Prod.fst := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => simp only [towerWeightsRevalue,List.map_cons,ih]

/-- Existing claim counts are unchanged by native terminal readback. -/
theorem towerWeights_revalue_length (vals : ℕ → shdP_K) (cs : List (List TermJ × Fp2)) (n : ℕ) :
    (towerWeightsRevalue vals cs n).length = cs.length := by
  have h := congrArg List.length (towerWeights_revalue_terms vals cs n)
  simpa only [List.length_map] using h

/-- EVERY replaced terminal word is canonical by the original field-to-word embedding. -/
theorem towerWeights_revalue_canon (vals : ℕ → shdP_K) (cs : List (List TermJ × Fp2)) (n : ℕ) :
    ∀ c ∈ towerWeightsRevalue vals cs n, canon c.2 = true := by
  induction cs generalizing n with
  | nil => simp only [towerWeightsRevalue,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons c cs ih =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | h
    · exact (canon_true_iff _).2 (ofK_canon shdP_U shdP_hbij _)
    · exact ih (n+1) c' h

private theorem towerWeights_revalue_point (vals : ℕ → shdP_K) (cs : List (List TermJ × Fp2)) (n : ℕ)
    (hpt : ∀ c ∈ cs, ∀ m ∈ c.1, ∀ pt, m.point = some pt → pt.length = m.log) :
    ∀ c ∈ towerWeightsRevalue vals cs n, ∀ m ∈ c.1, ∀ pt, m.point = some pt → pt.length = m.log := by
  intro c hc m hm pt hp
  have hmem : c.1 ∈ (towerWeightsRevalue vals cs n).map Prod.fst := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [towerWeights_revalue_terms] at hmem
  obtain ⟨c',hc',he⟩ := List.mem_map.mp hmem
  rw [← he] at hm
  exact hpt c' hc' m hm pt hp

/-- Value at an existing claim index after replacing ONLY its terminal word. -/
theorem towerWeights_revalue_value (vals : ℕ → shdP_K) (cs : List (List TermJ × Fp2))
    (n j : ℕ) (hj : j < cs.length) :
    ((towerWeightsRevalue vals cs n).getD j ([],Fp2.zero)).2 = ofK shdP_U shdP_hbij (vals (n+j)) := by
  induction cs generalizing n j with
  | nil => cases hj
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change ((towerWeightsRevalue vals cs (n+1)).getD j ([],Fp2.zero)).2 = _
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (n+1) j (by simpa using hj)

/-- The original A/H claim groups with the EXISTING compact terminal getter; the balance remains zero. -/
noncomputable def towerWeightsBlock (S : BlkSel) (vals : Fin TowerView.blkTowerSites → shdP_K) : BlockSrc :=
  let read := fun n => if h : n < TowerView.blkTowerSites then vals ⟨n,h⟩ else 0
  ⟨towerWeightsRevalue read (ZkSDBCen.srcOf S).a 0,
    towerWeightsRevalue read (ZkSDBCen.srcOf S).h 111,(ZkSDBCen.srcOf S).auditOk⟩

/-- The final H balance remains EXACTLY the original zero word, outside the compact terminal vector. -/
theorem towerWeights_block_balance (S : BlkSel) (hS : BlkSelOk S)
    (vals : Fin TowerView.blkTowerSites → shdP_K) :
    (((towerWeightsBlock S vals).h).getD 44 ([],Fp2.zero)).2 = Fp2.zero := by
  have hH := (ZkSDBCen.lengths hS).2
  unfold tH at hH
  rw [List.length_map] at hH
  unfold towerWeightsBlock
  dsimp only
  rw [towerWeights_revalue_value _ _ 111 44 (by omega)]
  rw [dite_eq_right (by decide)]
  apply Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) Fp2.canon_zero
  rw [toK_ofK,Fp2.toK_zero]

/-- The exact original selected term groups survive compact terminal readback. -/
theorem towerWeightsBlock_terms (S : BlkSel) (vals : Fin TowerView.blkTowerSites → shdP_K) :
    termsOnly [(0,(towerWeightsBlock S vals).a),(gB.a.rows,(towerWeightsBlock S vals).h)] =
      [(0,tA S),(gB.a.rows,tH S)] := by
  simp only [termsOnly,towerWeightsBlock,List.map_cons,List.map_nil,towerWeights_revalue_terms,tA,tH]

/-- ORIGINAL block batching succeeds for EVERY retained compact value vector; all term guards come from S. -/
theorem towerWeights_block_value_batch (S : BlkSel) (hS : BlkSelOk S)
    (vals : Fin TowerView.blkTowerSites → shdP_K) (u : ℕ → Dig) (p : ℕ) :
    ∃ tgt terms, claimBatch gB.k gB.a.width true
      [(0,(towerWeightsBlock S vals).a),(gB.a.rows,(towerWeightsBlock S vals).h)] (fpAt u p blkTowerClaims) = some (tgt,terms) ∧
      canon tgt = true := by
  obtain ⟨_,hpt⟩ := towerWeights_block_guards S hS
  apply TowerTotal.claimBatch_true_total
  · decide +kernel
  · obtain ⟨hA,hH⟩ := ZkSDBCen.lengths hS
    unfold tA at hA
    unfold tH at hH
    simp only [List.length_map] at hA hH
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.length_map,
      ZkSDRead.fpAt,List.length_range,towerWeightsBlock,towerWeights_revalue_length]
    rw [hA,hH]
    rfl
  · intro g hg c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact towerWeights_revalue_canon _ _ _ c hc
    · exact towerWeights_revalue_canon _ _ _ c hc
  · intro w hw
    rw [ZkSDJCen.fpAt_ofFn] at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (canon_true_iff _).2 (challengeFp2Of_canon _)
  · intro g hg c hc m hm pt hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact towerWeights_revalue_point _ _ _ (hpt (0,(ZkSDBCen.srcOf S).a) (by simp)) c hc m hm pt hp
    · exact towerWeights_revalue_point _ _ _ (hpt (gB.a.rows,(ZkSDBCen.srcOf S).h) (by simp)) c hc m hm pt hp

/-- COMPLETE ORIGINAL preprocessing coefficient words are independent of the replaced private terminal values. -/
theorem towerWeights_block_value_prep (S : BlkSel) (hS : BlkSelOk S)
    (vals : Fin TowerView.blkTowerSites → shdP_K) (u : ℕ → Dig) (p : ℕ) (a h : Committed) :
    (B1TowerBlk.blkPrepTuple gB (unionShape gB) a h (towerWeightsBlock S vals) (fpAt u p blkTowerClaims)).2.2.1 =
      termsWList (unionShape gB) [(0,tA S),(gB.a.rows,tH S)] (fpAt u p blkTowerClaims) := by
  obtain ⟨tgt,ts,hb,_⟩ := towerWeights_block_value_batch S hS vals u p
  have ht := ZkSDRead.claimBatch_snd hb
  rw [towerWeightsBlock_terms] at ht
  dsimp only at ht
  unfold B1TowerBlk.blkPrepTuple
  dsimp only
  rw [hb,Option.getD_some,ht]
  rfl

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig) (ha : goodAt B hdom hsh hx0 W v)

include ha

/-- The current deployed joint reader's coefficient vector has its full native invariant on EVERY good branch. -/
theorem towerWeights_joint_at :
    let Sel := ZkSDSelMap.selOf cfg hx0 (vJ B W v)
    let coeff := termsWList gJ [(0,jTerms Sel)]
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) ZK60.J.sites)
    initialWeights gJ (batchTerms [(0,jTerms Sel)]
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) ZK60.J.sites)) = some coeff ∧
      coeff.length = gJ.rows * gJ.width ∧ ∀ x ∈ coeff, x.Canon := by
  intro Sel coeff
  exact towerWeights_joint Sel
    (ZkSDSelMap.selOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha) _ _

/-- ALL26 actual block reader coefficient vectors, without caller fit/canonicality or source assumptions. -/
theorem towerWeights_block_at (k : Fin ZK60.J.blocks) :
    let S := ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k
    let coeff := termsWList (unionShape gB) [(0,tA S),(gB.a.rows,tH S)]
      (fpAt (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) blkTowerClaims)
    initialWeights (unionShape gB) (batchTerms [(0,tA S),(gB.a.rows,tH S)]
      (fpAt (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) blkTowerClaims)) = some coeff ∧
      coeff.length = (unionShape gB).rows * (unionShape gB).width ∧ ∀ x ∈ coeff, x.Canon := by
  intro S coeff
  exact towerWeights_block S
    (ZkSDBSel.blkSelOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha k) _ _

omit ha

/-- The ACTUAL current joint first parameter uses the SAME coefficient matrix, without a caller matrix equation. -/
theorem towerWeights_joint_param :
    (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.w =
      SolB1DTowerRows.towerRowsMatrix gJ.rows gJ.width
        (termsWList gJ [(0,jTerms (ZkSDSelMap.selOf cfg hx0 (vJ B W v)))]
          (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) ZK60.J.sites)) := by
  rw [ZkSDTowAt.towSideAt_jdOf]
  exact towerWeights_joint_reader _ _ _

/-- ALL26 ACTUAL first block parameters use their native source-union coefficient matrices. -/
theorem towerWeights_block_param (k : Fin ZK60.J.blocks) :
    (AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.w =
      SolB1DTowerRows.towerRowsMatrix (unionShape gB).rows (unionShape gB).width
        (termsWList (unionShape gB) [(0,tA (ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k)),
          (gB.a.rows,tH (ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k))]
          (fpAt (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) blkTowerClaims)) := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  unfold ZkSDTowAt.bdAt
  exact towerWeights_block_reader _ _ _ _

include ha

/-- Actual deployed joint parameters and ORIGINAL preprocessing at arbitrary retained terminal values:
full native coefficient size/canonicity and exact parameter matrix, no caller fit or matrix equation. -/
theorem towerWeights_joint_prep_at (vals : Fin ZK60.J.sites → shdP_K) (source : Committed) :
    let Sel := ZkSDSelMap.selOf cfg hx0 (vJ B W v)
    let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo source (towerWeightsSites Sel vals)
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) ZK60.J.sites)).2.1
    coeff.length = gJ.rows * gJ.width ∧ (∀ x ∈ coeff, x.Canon) ∧
      SolB1DTowerRows.towerRowsMatrix gJ.rows gJ.width coeff =
        (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.w := by
  intro Sel coeff
  have hs := ZkSDSelMap.selOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha
  have hc := towerWeights_joint_prep Sel hs vals (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) source
  change coeff = _ at hc
  rw [hc]
  have hf := towerWeights_joint_at B hdom hsh hx0 W v ha
  exact ⟨hf.2.1,hf.2.2,(towerWeights_joint_param B hdom hsh hx0 W v).symm⟩

/-- ALL26 actual deployed block parameters at arbitrary EXISTING compact view terminal values.
Native A/H ordering, zero balance slot, full coefficient vector and parameter matrix are preserved. -/
theorem towerWeights_block_prep_at (k : Fin ZK60.J.blocks)
    (vals : Fin TowerView.blkTowerSites → shdP_K) (a h : Committed) :
    let S := ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k
    let coeff := (B1TowerBlk.blkPrepTuple gB (unionShape gB) a h (towerWeightsBlock S vals)
      (fpAt (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) blkTowerClaims)).2.2.1
    coeff.length = (unionShape gB).rows * (unionShape gB).width ∧ (∀ x ∈ coeff, x.Canon) ∧
      SolB1DTowerRows.towerRowsMatrix (unionShape gB).rows (unionShape gB).width coeff =
        (AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.w := by
  intro S coeff
  have hs := ZkSDBSel.blkSelOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha k
  have hc := towerWeights_block_value_prep S hs vals (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) a h
  change coeff = _ at hc
  rw [hc]
  have hf := towerWeights_block_at B hdom hsh hx0 W v ha k
  exact ⟨hf.2.1,hf.2.2,(towerWeights_block_param B hdom hsh hx0 W v k).symm⟩

/-- Direct consumer of the EXISTING complete Level-1 joint terminal field. -/
theorem towerWeights_joint_view
    (view : NativeSourceAndTrace.JNativeL1View CompleteNativeCoinsBridge.jInstalledEpSpec AstParams.astKs
      (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (fun k => AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))) (source : Committed) :
    let Sel := ZkSDSelMap.selOf cfg hx0 (vJ B W v)
    let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo source (towerWeightsSites Sel view.2.1.2.1)
      (fpAt (extend (vJ B W v)) (jointBatPos ZkSDRead.jointBase 0) ZK60.J.sites)).2.1
    coeff.length = gJ.rows * gJ.width ∧ (∀ x ∈ coeff, x.Canon) ∧
      SolB1DTowerRows.towerRowsMatrix gJ.rows gJ.width coeff =
        (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.w :=
  towerWeights_joint_prep_at B hdom hsh hx0 W v ha view.2.1.2.1 source

/-- Direct consumer of EACH existing complete Level-1 compact terminal field, including the separate zero balance. -/
theorem towerWeights_block_view (k : Fin ZK60.J.blocks)
    (view : NativeSourceAndTrace.JNativeL1View CompleteNativeCoinsBridge.jInstalledEpSpec AstParams.astKs
      (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (fun k => AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))) (a h : Committed) :
    let S := ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k
    let coeff := (B1TowerBlk.blkPrepTuple gB (unionShape gB) a h (towerWeightsBlock S (view.2.2 k).2.1)
      (fpAt (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0) blkTowerClaims)).2.2.1
    coeff.length = (unionShape gB).rows * (unionShape gB).width ∧ (∀ x ∈ coeff, x.Canon) ∧
      SolB1DTowerRows.towerRowsMatrix (unionShape gB).rows (unionShape gB).width coeff =
        (AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.w :=
  towerWeights_block_prep_at B hdom hsh hx0 W v ha k (view.2.2 k).2.1 a h

omit ha

/-- ORIGINAL projected 54-site census, altered only at the first data term's point length in the failure control. -/
def towerWeightsFixtureSites (changed : Bool) : List SiteJ :=
  let cs := List.ofFn fun i : Fin ZK60.J.sites => WideExec.projectSite (i.val,ZkSDJCen.selTc ZkSDJCen.nvSel Fp2.one)
  if changed then cs.modify 0 (fun c => {c with terms := c.terms.modify 0 (fun m => {m with point := some [Fp2.one]})}) else cs

/-- ORIGINAL native first batch, with unchanged source geometry, public draws and original site order. -/
def towerWeightsFixtureBatch (changed : Bool) : Option (Fp2 × List WTerm) :=
  claimBatch gJ.rowVars gJ.width true
    [(0,(towerWeightsFixtureSites changed).map fun c => (c.terms,c.value))]
    (fpAt (fun _ => SolB1DFixedDraws.fixtureOne) 0 ZK60.J.sites)

private theorem towerWeights_fixture_batch : (towerWeightsFixtureBatch false).isSome = true := by
  decide +kernel

private theorem towerWeights_fixture_terms :
    termsOnly [(0,(towerWeightsFixtureSites false).map fun c => (c.terms,c.value))] =
      [(0,jTerms (fun _ => ZkSDJCen.nvSel))] := by
  have hs : (towerWeightsFixtureSites false).map (fun c => c.terms) = jTerms (fun _ => ZkSDJCen.nvSel) := by
    simp only [towerWeightsFixtureSites,Bool.false_eq_true,ite_false,jTerms,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact towerWeights_site_terms i.val _ ZkSDJCen.nvSel_ok Fp2.one
  simp only [termsOnly,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
  rw [hs]

/-- Component witness uses ORIGINAL claimBatch and initialWeights on the actual joint shape and54 projected sites.
The final honest-S witness is reused separately. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises changed := changed = false ∧ SelOk ZkSDJCen.nvSel
  honestAccepts changed := ∃ batch coeff, towerWeightsFixtureBatch changed = some batch ∧
    initialWeights gJ batch.2 = some coeff ∧ coeff.length = gJ.rows * gJ.width ∧ ∀ x ∈ coeff, x.Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨batch,hb⟩ := Option.isSome_iff_exists.mp towerWeights_fixture_batch
  have ht := ZkSDRead.claimBatch_snd hb
  rw [towerWeights_fixture_terms] at ht
  have hw := towerWeights_joint (fun _ => ZkSDJCen.nvSel) (fun _ => ZkSDJCen.nvSel_ok)
    (fun _ => SolB1DFixedDraws.fixtureOne) 0
  refine ⟨false,⟨rfl,ZkSDJCen.nvSel_ok⟩,batch,_,hb,?_,hw.2.1,hw.2.2⟩
  rw [ht]
  exact hw.1

/-- Changing ONLY that first data term's point length makes the SAME native batch reject. -/
theorem towerWeights_fixture_reject : towerWeightsFixtureBatch true = none := by
  decide +kernel

/-- The altered native census cannot satisfy the positive preprocessing/array contract. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  rintro ⟨_,_,hb,_⟩
  rw [towerWeights_fixture_reject] at hb
  cases hb

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerWeights
