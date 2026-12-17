/-
Original compact source metadata and first block preprocessing from existing retained views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsWeights

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape (ZClaimShapeEq)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk srcOf tA tH)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB fpAt blkBatPos termsWList termsOnly)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkPrepTuple blkTowerClaims)
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape

/-- The ORIGINAL compact mapper's ordinals and complete terms depend on parts and canonicality, not values. -/
theorem claims_weights_one_shape (g : SourceLayout) {c₁ c₂ : Block.ZClaim} (hc : ZClaimShapeEq c₁ c₂) :
    match oneSite g c₁, oneSite g c₂ with
    | none,none => True
    | some (o₁,t₁,_),some (o₂,t₂,_) => o₁ = o₂ ∧ t₁ = t₂
    | _,_ => False := by
  unfold oneSite
  simp only [hc.2.1,hc.2.2,hc.1]
  cases (c₂.parts.take (c₂.parts.length - 2)).head? with
  | none => trivial
  | some main =>
    simp only [Bind.bind,Option.bind_some,guard,↓reduceIte,Option.pure_def]
    cases c₂.parts.drop (c₂.parts.length - 2) with
    | nil => trivial
    | cons re r1 =>
      cases r1 with
      | nil => trivial
      | cons im r2 =>
        cases r2 with
        | cons _ _ => trivial
        | nil =>
          dsimp only
          split_ifs
          all_goals simp only [Option.bind_some,failure,Option.bind_none]
          all_goals first
            | trivial
            | (cases (c₂.parts.take (c₂.parts.length - 2)).mapM (fun p => dataPart g p true) with
                | none => trivial
                | some _ => exact ⟨rfl,rfl⟩)

/-- The original ordered site map preserves ALL ordinals and ALL term lists under the same shape relation. -/
theorem claims_weights_mapM_shape (g : SourceLayout) {l₁ l₂ : List Block.ZClaim}
    (hl : List.Forall₂ ZClaimShapeEq l₁ l₂) :
    match l₁.mapM (oneSite g),l₂.mapM (oneSite g) with
    | none,none => True
    | some m₁,some m₂ => m₁.map Prod.fst = m₂.map Prod.fst ∧
        m₁.map (fun c => c.2.1) = m₂.map (fun c => c.2.1)
    | _,_ => False := by
  induction hl with
  | nil => exact ⟨rfl,rfl⟩
  | cons h1 _ ih =>
    simp only [List.mapM_cons]
    have ho := claims_weights_one_shape g h1
    cases hs1 : oneSite g _ <;> cases hs2 : oneSite g _
    · trivial
    · rw [hs1,hs2] at ho; exact False.elim ho
    · rw [hs1,hs2] at ho; exact False.elim ho
    · rw [hs1,hs2] at ho
      simp only [Bind.bind,Option.bind_some]
      cases hm1 : List.mapM (oneSite g) _ <;> cases hm2 : List.mapM (oneSite g) _
      · trivial
      · rw [hm1,hm2] at ih; exact False.elim ih
      · rw [hm1,hm2] at ih; exact False.elim ih
      · rw [hm1,hm2] at ih
        simp only [Option.bind_some,Option.pure_def,List.map_cons,ho.1,ho.2,ih.1,ih.2]
        trivial

/-- ORIGINAL siteClaims has identical refusal and exact complete term lists, after discarding only values. -/
theorem claims_weights_sites_shape (g : SourceLayout) {l₁ l₂ : List Block.ZClaim}
    (hl : List.Forall₂ ZClaimShapeEq l₁ l₂) :
    (siteClaims g l₁).map (fun cs => cs.map Prod.fst) =
      (siteClaims g l₂).map (fun cs => cs.map Prod.fst) := by
  unfold siteClaims
  rw [hl.length_eq]
  simp only [Bind.bind,guard]
  split_ifs
  · simp only [Option.pure_def,Option.bind_some]
    have hm := claims_weights_mapM_shape g hl
    cases hm1 : l₁.mapM (oneSite g) <;> cases hm2 : l₂.mapM (oneSite g)
    · rfl
    · rw [hm1,hm2] at hm; exact False.elim hm
    · rw [hm1,hm2] at hm; exact False.elim hm
    · rw [hm1,hm2] at hm
      simp only [Option.bind_some,hm.1]
      split_ifs
      · simp only [Option.bind_some,Option.map_some,List.map_map,Function.comp_def]
        exact congrArg some hm.2
      · rfl
  · rfl

/-- Two ORIGINAL accepted compact source maps on the SAME parts have EXACT A/H term lists,
including the SAME final balance; all ordinal, dyadic, mask and canonicality checks remain original. -/
theorem claims_weights_map_terms {a₁ a₂ h₁ h₂ : List Block.ZClaim}
    (ha : List.Forall₂ ZClaimShapeEq a₁ a₂) (hh : List.Forall₂ ZClaimShapeEq h₁ h₂)
    (bal : Block.ZClaim) (src₁ src₂ : BlockSrc)
    (hs₁ : mapShieldClaims a₁ h₁ bal = some src₁) (hs₂ : mapShieldClaims a₂ h₂ bal = some src₂) :
    src₁.a.map Prod.fst = src₂.a.map Prod.fst ∧ src₁.h.map Prod.fst = src₂.h.map Prod.fst := by
  obtain ⟨sa₁,sh₁,terms₁,hA₁,hH₁,_,ht₁,rfl⟩ := BlkTowerTrueJ.mapShield_facts hs₁
  obtain ⟨sa₂,sh₂,terms₂,hA₂,hH₂,_,ht₂,rfl⟩ := BlkTowerTrueJ.mapShield_facts hs₂
  have hA := claims_weights_sites_shape shieldA ha
  have hH := claims_weights_sites_shape shieldH hh
  rw [hA₁,hA₂] at hA
  rw [hH₁,hH₂] at hH
  have ht := Option.some.inj (ht₁.symm.trans ht₂)
  dsimp only [Option.map_some] at hA hH
  obtain hA := Option.some.inj hA
  obtain hH := Option.some.inj hH
  dsimp only
  rw [hA,List.map_append,List.map_append,hH,ht]
  exact ⟨rfl,rfl⟩

/-- The SAME original first block target word, without any private source cells. -/
def claimsBlockTargetWords (src : BlockSrc) (u : ℕ → Dig) (p : ℕ) : Fp2 :=
  ((claimBatch gB.k gB.a.width true [(0,src.a),(gB.a.rows,src.h)]
    (fpAt u p blkTowerClaims)).getD (Fp2.zero,[])).1

/-- Original preprocessing's target is independent of both committed private source arrays. -/
theorem claims_weights_target_source (src : BlockSrc) (u : ℕ → Dig) (p : ℕ) (a h : Committed) :
    (blkPrepTuple gB (unionShape gB) a h src (fpAt u p blkTowerClaims)).2.1.1 =
      claimsBlockTargetWords src u p := rfl

/-- The actual ORIGINAL block binder squeezes precisely the public weights at its installed addresses. -/
theorem claims_weights_bind_draws {L : ℕ} (hL : 2 ^ 20 ≤ L) (aRoot hRoot : Dig) (va vh : List Fp2)
    (outer : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerBindProg L hL aRoot hRoot va vh outer).res H u base).1 =
      fpAt u (blkBatPos base 0) blkTowerClaims := by
  unfold B1TowerBlk.blockTowerBindProg
  rw [PProg.res_andThen H u _ _ 4 base
    (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage outer _ _)]
  rw [B1PackRes.trChallengeFp2VecKeyed_res L (by omega) B1SliceCore.JTrTag.stage.key H u blkTowerClaims _ _]
  unfold fpAt blkBatPos
  rw [Nat.add_zero]

/-- Exact original source-map output gives successful batching, target canonicity and all coefficient words. -/
theorem claims_weights_source_prep (S : BlkSel) (src : BlockSrc)
    (hs : mapShieldClaims S.ac S.hc S.bal = some src) (u : ℕ → Dig) (p : ℕ) (a h : Committed) :
    canon (claimsBlockTargetWords src u p) = true ∧
    (blkPrepTuple gB (unionShape gB) a h src (fpAt u p blkTowerClaims)).2.2.1 =
      termsWList (unionShape gB) [(0,src.a.map Prod.fst),(gB.a.rows,src.h.map Prod.fst)] (fpAt u p blkTowerClaims) := by
  have hS : BlkSelOk S := by unfold BlkSelOk; rw [hs]; rfl
  have hsrc : srcOf S = src := by unfold srcOf; rw [hs]; rfl
  obtain ⟨tgt,terms,hb,hcan⟩ := SolB1DTowerWeights.towerWeights_block_batch S hS u p
  rw [hsrc] at hb
  constructor
  · unfold claimsBlockTargetWords
    rw [hb,Option.getD_some]
    exact hcan
  · have hp := SolB1DTowerWeights.towerWeights_block_prep S hS u p a h
    unfold tA tH at hp
    rw [hsrc] at hp
    exact hp

/-- The ORIGINAL accepted map and run/reader claim relation give the EXACT reference selector's term order. -/
theorem claims_weights_rel_terms (cl₁ cl₂ : ZK60.Exec.Block.Claims4) (bal : Block.ZClaim)
    (hr : ZkSDBSel.ClRel cl₁ cl₂) (src : BlockSrc)
    (hop : (OwnedBlock.openingInput mapShieldClaims cl₁.a (cl₁.h ++ [bal])).isOk = true)
    (hsrc : mapShieldClaims cl₁.a cl₁.h bal = some src) :
    src.a.map Prod.fst = tA ⟨cl₂.a,cl₂.h,bal⟩ ∧ src.h.map Prod.fst = tH ⟨cl₂.a,cl₂.h,bal⟩ := by
  obtain ⟨sa,sh,terms,hA,hH,_,_,_⟩ := BlkTowerTrueJ.mapShield_facts hsrc
  have hshapeA := ZkSDBSel.rel_shape hr.a (ZkSDBSel.siteClaims_canon hA)
  have hshapeH := ZkSDBSel.rel_shape hr.h (ZkSDBSel.siteClaims_canon hH)
  have hS := ZkSDBSel.blkOk_of_rel hr bal hop
  obtain ⟨src₂,hs₂⟩ := Option.isSome_iff_exists.mp hS
  have ht := claims_weights_map_terms hshapeA hshapeH bal src src₂ hsrc hs₂
  have hsEq : srcOf ⟨cl₂.a,cl₂.h,bal⟩ = src₂ := by unfold srcOf; rw [hs₂]; rfl
  unfold tA tH
  rw [hsEq]
  exact ht

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic mkStartState jInBase jBlkBase jOutBase)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs
  (proofRetainedL1 proofCoins inputViewProof outputViewProof blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm StagesOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (incEndAt outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outChU outB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead (claimsReadLoop)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkLen jBlkChainFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead
  (claimsReadLoop claims_input_prefix claims_output_prefix claims_block_body claims_block_stage_cut claims_opening_map)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.B6b.TowerExec (BlockSrc)


open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt
  (ClaimsSourceData claimsRetainedSource claims_block_source_at)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)


/-- First block target from ONLY the existing views and fixed public answer vector. -/
noncomputable def claimsBlockTargetRead (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) : Fp2 :=
  ((claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2).map
    (fun d => claimsBlockTargetWords d.1 (extend (vJ B W v)) (blkBatPos (ZkSDRead.blkBase k) 0))).getD Fp2.zero

/-- Data-only reconstruction obligation for one original first block preprocessing call.
It is a conclusion predicate, Its committed-array arguments are arbitrary; no execution law is a parameter. -/
noncomputable def claimsBlockPrepOk (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k)))
    (a h : Committed) (outer : Tr) : Prop :=
  let u := extend (vJ B W v)
  ∃ data : ClaimsSourceData,
      claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data ∧
      let ws := ((B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root data.2.1 data.2.2 outer).res
        (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1
      let prep := blkPrepTuple gB (unionShape gB) a h data.1 ws
      prep.2.2.1.length = (unionShape gB).rows * (unionShape gB).width ∧
      (∀ w ∈ prep.2.2.1, w.Canon) ∧
      SolB1DTowerRows.towerRowsMatrix (unionShape gB).rows (unionShape gB).width prep.2.2.1 =
        (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.w ∧
      prep.2.1.1 = claimsBlockTargetRead B hdom hsh hx0 W v vd x1 k x2 ∧ canon prep.2.1.1 = true

variable (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

include ha in
/-- EACH original accepted block source, target and COMPLETE first coefficient matrix use the SAME retained views.
The original source-map success and run/selector term relation are derived internally from the SAME accepted run.
The committed source arrays are arbitrary because this preprocessing projection never reads their cells. -/
theorem claims_weights_native (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) (a h : Committed) (outer : Tr) :
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
    claimsBlockPrepOk B hdom hsh hx0 W v vd x1 k x2 a h outer := by
  intro x1 x2
  let u := extend (vJ B W v)
  unfold claimsBlockPrepOk
  dsimp only
  obtain ⟨before,act,t,sps,cur,mo,tr,data,hbody,hcl,hopen,hs,hmap,hrel⟩ :=
    claims_block_source_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  have hOk : (OwnedBlock.openingInput mapShieldClaims cur.acc.claims.a
      (cur.acc.claims.h ++ [((incCfg cfg vd).middle k).logupSumClaim])).isOk = true := by rw [hopen]; rfl
  have ht := claims_weights_rel_terms cur.acc.claims
    (ZkSDBSel.blkClAt ((incCfg cfg vd).middle k) k u (blkBgaU u k) (blkB0 k))
    ((incCfg cfg vd).middle k).logupSumClaim hrel data.1 hOk hmap
  have hsel : (⟨(ZkSDBSel.blkClAt ((incCfg cfg vd).middle k) k u (blkBgaU u k) (blkB0 k)).a,
      (ZkSDBSel.blkClAt ((incCfg cfg vd).middle k) k u (blkBgaU u k) (blkB0 k)).h,
      ((incCfg cfg vd).middle k).logupSumClaim⟩ : BlkSel) = ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k :=
    ZkSDBSel.blkSelOf_verdict cfg hx0 vd (vJ B W v) k
  rw [hsel] at ht
  have hp := claims_weights_source_prep ⟨cur.acc.claims.a,cur.acc.claims.h,((incCfg cfg vd).middle k).logupSumClaim⟩
    data.1 hmap u (blkBatPos (ZkSDRead.blkBase k) 0) a h
  rw [ht.1,ht.2] at hp
  have hf := SolB1DTowerWeights.towerWeights_block_at B hdom hsh hx0 W v ha k
  dsimp only at hf
  refine ⟨data,hs,?_⟩
  rw [claims_weights_bind_draws, hp.2]
  refine ⟨hf.2.1,hf.2.2,(SolB1DTowerWeights.towerWeights_block_param B hdom hsh hx0 W v k).symm,?_,?_⟩
  · rw [claims_weights_target_source]
    unfold claimsBlockTargetRead
    rw [hs]
    rfl
  · rw [claims_weights_target_source]
    exact hp.1

include ha in
/-- EVERY actual first block target and full coefficient matrix, with the accepted native cuts constructed internally. -/
theorem claims_weights_ready (k : Fin blocks) (a h : Committed) (outer : Tr) :
    claimsBlockPrepOk B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k)))
      a h outer := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  exact claims_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he k a h outer

/-- The ORIGINAL first block claimBatch at its REAL installed geometry, before and after one point-length change. -/
def claimsWeightsFixture (bad : Bool) : Option (Fp2 × List WTerm) :=
  claimBatch gB.k gB.a.width true
    [(0,[([{row := 0,column := 0,log := 0,coef := Fp2.one,point := if bad then some [Fp2.one] else some []}],Fp2.one)])]
    [Fp2.one]

/-- This original geometry guard accepts the intended point and refuses after changing ONLY its length. -/
theorem claims_weights_fixture : (claimsWeightsFixture false).isSome = true ∧
    (claimsWeightsFixture true).isSome = false := by decide +kernel

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- The REAL deployed accepting answer vector realizes all26 original block target/coefficient consumers,
for ALL admitted inputs, full installed coins and committed sources. The ORIGINAL guard refusal is in this spec. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (a h : Committed) (outer : Tr),
        claimsBlockPrepOk B admDom admSh ⟨x⟩ W v vd
          (((towSideAt B admDom admSh ⟨x⟩).D1 (epTot B admDom admSh CompleteSVJ.jConfigPinsS_adm) W v vd).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs)) k
          ((d2At B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd (blkSeg k)).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs) (cs.1.2 (blkSeg k))) a h outer) ∧
    (claimsWeightsFixture false).isSome = true ∧ (claimsWeightsFixture true).isSome = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,claims_weights_fixture⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs k a h outer => claims_weights_ready B admDom admSh ⟨admX⟩
    CompleteSVJ.jConfigPinsS_adm W v vd ha y cs k a h outer⟩

/-- A changed point length is refused by the SAME original first block batch. -/
theorem nonVacuity_discriminates : (claimsWeightsFixture true).isSome = false := claims_weights_fixture.2

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsWeights
