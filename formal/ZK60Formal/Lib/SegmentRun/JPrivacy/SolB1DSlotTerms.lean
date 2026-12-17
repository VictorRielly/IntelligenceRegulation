/-
Terminal word vectors from the retained endpoint and tower views.
The native selected word is recovered canonically before reconstructing the whole list.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TOu
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TBk

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotTerms

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Exec.StageCheck (supp kI)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (fp2GetD_canon inc_slotShape1)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain
  JEndpointPcsData JEndpointPcsView)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segRhos_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (vBp_eq vElog_eq draws_withV define_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incBp incEl incB0 incDfU incPlaneL1 incPolyL1 incFL1
  incAsgL1 incN_eq incPairL1 incPlaneL1_emb inc_premises incChU_len incChU_canon slotDr_len slotDr_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm (slotPolyFromViewJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn (csSel hterm_unsel hterm_sel)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal (nativeEndpointsTotal)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders (endpointReadersTotal)
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (fp2GetD_canon)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (outc_slotShape0 planeIsOut_prepare)
open ZK60.HonestShieldU1 (shdU1_blkState_last)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (define_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 incTraj incCfg slotDr_len slotDr_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (vO_bp outBp outB0 outHistU outDfU outWit outAsgL1 outPlaneL1
  outPolyL1 outFL1 outAtLog outV_premises outN_eq)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf_spec slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (segRhos_canon epTot epRdOf)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (priv_tabCanon claimPoint_canon)
open ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ (blk_sel21 blk_sel22)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain
  JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView (blkTowerSites)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg dInst_stmt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF (jMid_withV jMid_endpointLogN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns blkB0 blkHistU blkDfU blkPolyL1 blkN_eq pairAt blkW
  blkPlaneL1 drL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1 selected_none blk_premises_of_jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS (pairAt_canon blkPlane_in blkPlane_out)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (segRhos_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBClm (blkCsA blkCsH blkClaimReadsA blkClaimReadsH)
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (lanePriv)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn (sel_last terminal_exists csSel_on csSel_off)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (v_slot1_tabs v_slot1_shape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TOu (vO_slot0_tabs vO_slot0_shape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TBk (blkCsV jBlk_io_tabs)

/-- All private terminal words, in the original table order, from a parts reader. -/
noncomputable def termsVectorFromView (P : BlockParams) (reader : Cm → List Block.ZPart → shdP_K)
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2) : List Fp2 :=
  stgPrivValsFromView P reader (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) df.tabs

/-- The current native callback uses exactly these split challenge words. -/
theorem native_terms_callback (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (rhoFull : List Fp2) :
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair).terms s hist acc df c rhoFull =
      ConcreteSlots.privateWords shdP_U shdP_hbij P (assign hist) (sel s) plane pair df
        (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) := rfl

/-- A generic normal form for the selected wrapper's only overridden field. -/
theorem owned_terms_as_patch (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane)
    (plane : Lane → List Fp) (pair : Fp2) (s : ℕ) (hist : Hist) (acc : Acc)
    (df : SlotDef) (c : Fp2) (rhoFull : List Fp2) :
    (OwnedSlot.ownSlotData P D lane (plane lane) pair).terms s hist acc df c rhoFull =
      ConcreteSlots.patchSelected (some lane) plane pair df.tabs
        (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1)
        ((D pair).terms s hist acc df c rhoFull) := rfl

/-- The original selected wrapper preserves the already patched native terms. -/
theorem owned_native_terms_callback (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (lane : Lane) (pair : Fp2)
    (s : ℕ) (hs : sel s = some lane) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (rhoFull : List Fp2) :
    (OwnedSlot.ownSlotData P (fun pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair) lane (plane lane) pair).terms
      s hist acc df c rhoFull =
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair).terms s hist acc df c rhoFull := by
  rw [owned_terms_as_patch, native_terms_callback, hs]
  unfold ConcreteSlots.privateWords
  exact ConcreteSlots.patchSelected_idempotent _ _ _ _ _ _ _

/-- Extract the emitted terms from the ORIGINAL fixed slot at its exact draw offsets. -/
theorem original_slot_term_words {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sp : SlotProof) (rec : SlotRec) (out : Acc)
    (hdef : P.define s hist (ZkSD2Def.slotDr P u base s) = .ok df)
    (hrun : ((slotProveFixedProg L hL key P
      (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair)
      s active hist acc tr).res H u base).1 = some (sp,rec,out)) :
    sp.terms = ConcreteSlots.privateWords shdP_U shdP_hbij P (assign hist) (sel s) plane pair df
      ((ZkSD2Acc.slotRhoFull P u base s).take (slotShape P s).1)
      ((ZkSD2Acc.slotRhoFull P u base s).drop (slotShape P s).1) := by
  obtain ⟨df',vals,_,_,hd',_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := slotProveFixedProg_res_some L hL key P
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair)
    s active hist acc tr H u base sp rec out hrun
  have he : df' = df := Except.ok.inj (hd'.symm.trans hdef)
  subst df'
  exact ht.trans (native_terms_callback P assign sel plane M pair s hist acc df _ _)

/-- The same emitted-word extraction for the ORIGINAL selected writer wrapper. -/
theorem original_owned_slot_term_words {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (lane : Lane) (pair : Fp2)
    (s : ℕ) (hsel : sel s = some lane) (hist : Hist) (acc : Acc) (df : SlotDef) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sp : SlotProof) (rec : SlotRec) (out : Acc)
    (hdef : P.define s hist (ZkSD2Def.slotDr P u base s) = .ok df)
    (hrun : ((slotProveFixedProg L hL key P
      (OwnedSlot.ownSlotData P (fun pair =>
        ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair) lane (plane lane) pair)
      s active hist acc tr).res H u base).1 = some (sp,rec,out)) :
    sp.terms = ConcreteSlots.privateWords shdP_U shdP_hbij P (assign hist) (sel s) plane pair df
      ((ZkSD2Acc.slotRhoFull P u base s).take (slotShape P s).1)
      ((ZkSD2Acc.slotRhoFull P u base s).drop (slotShape P s).1) := by
  obtain ⟨df',vals,_,_,hd',_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := slotProveFixedProg_res_some L hL key P
    (OwnedSlot.ownSlotData P (fun pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair) lane (plane lane) pair)
    s active hist acc tr H u base sp rec out hrun
  have he : df' = df := Except.ok.inj (hd'.symm.trans hdef)
  subst df'
  exact ht.trans ((owned_native_terms_callback P assign sel plane M lane pair s hsel hist acc df _ _).trans
    (native_terms_callback P assign sel plane M pair s hist acc df _ _))

/-- Replace the unique selected lane word by its canonical retained value.
Off-lane values are read only at the original private claims. -/
theorem term_words_selected (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K)
    (csView : Cm → List Block.ZPart → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2)
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (idx : ℕ) (p : Priv) (Tm : SelectedTerminal)
    (hs : selectedPrivate lane 0 df.tabs = some (idx, p))
    (hT : terminalFor (plane lane) p (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) = some Tm)
    (hf : df.tabs.filter (lanePriv lane) = [.priv p]) (hTc : (Tm.value pair).Canon)
    (hcs : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      assign q.cm z = csView q.cm z.parts)
    (hlv : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm = some lane →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      csView q.cm z.parts = (Tm.value pair).toK shdP_U) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P assign (some lane) plane pair df
        (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) =
      termsVectorFromView P csView s df rhoFull := by
  let cs₂ : Cm → Block.ZClaim → shdP_K := fun cm z =>
    if Blk.ioLane cm = some lane then (Tm.value pair).toK shdP_U else assign cm z
  have hpl : Blk.ioLane p.cm = some lane := by
    have hm : Tab.priv p ∈ df.tabs.filter (lanePriv lane) := by rw [hf]; exact List.mem_cons_self
    have := (List.mem_filter.mp hm).2
    simpa [lanePriv] using this
  have hag : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, assign q.cm z = cs₂ q.cm z := by
    intro q _ hq z
    simp only [cs₂, ite_eq_right hq]
  have hval : ∀ z, ZK60.HonestClassify.ofK shdP_U shdP_hbij (cs₂ p.cm z) = Tm.value pair := by
    intro z
    simp only [cs₂, ite_eq_left hpl]
    exact Fp2.toK_injective shdP_U shdP_hU (ZK60.HonestClassify.ofK_canon shdP_U shdP_hbij _) hTc
      (ZK60.HonestClassify.toK_ofK shdP_U shdP_hbij _)
  have hcs₂ : ∀ q, Tab.priv q ∈ df.tabs →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      cs₂ q.cm z = csView q.cm z.parts := by
    intro q hq
    dsimp only
    by_cases hql : Blk.ioLane q.cm = some lane
    · simp only [cs₂, ite_eq_left hql]
      exact (hlv q hq hql).symm
    · simp only [cs₂, ite_eq_right hql]
      exact hcs q hq hql
  unfold ConcreteSlots.privateWords termsVectorFromView
  rw [PlaneTermJ.patchSelected_eq P lane plane pair df.tabs _ _ assign cs₂ idx p Tm
    hs hT hf hag (hval _), stgPrivVals_eq_fromView P cs₂ csView _ _ df.tabs hcs₂]

/-- At an unselected slot the retained reader reconstructs every private word. -/
theorem term_words_unsel (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K) (tv : shdP_K)
    (base : Cm → List Block.ZPart → shdP_K) (plane : Lane → List Fp) (pair : Fp2) (s : ℕ) (df : SlotDef)
    (rhoFull : List Fp2) (_hlen : rhoFull.length = slotN P s) (_hcan : ∀ a ∈ rhoFull, a.Canon)
    (hcs : ∀ p, Tab.priv p ∈ df.tabs →
      assign p.cm (buildClaim P p (claimPoint p (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) p.extRound)
        Fp2.zero) =
      base p.cm (buildClaim P p (claimPoint p (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) p.extRound)
        Fp2.zero).parts) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P assign none plane pair df
        (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) =
      termsVectorFromView P (csSel none tv base) s df rhoFull := by
  unfold ConcreteSlots.privateWords termsVectorFromView
  rw [ConcreteSlots.patchSelected]
  exact stgPrivVals_eq_fromView P assign (csSel none tv base) _ _ df.tabs hcs

/-- Discharge selected-word existence and canonicality from the native table geometry. -/
theorem term_words_sel (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K) (tv : shdP_K)
    (base : Cm → List Block.ZPart → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2) (s : ℕ)
    (df : SlotDef) (rhoFull : List Fp2) (_hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (l : List Tab) (p : Priv) (htabs : df.tabs = l ++ [.priv p]) (hp : Blk.ioLane p.cm = some lane)
    (hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) (hsl : p.slices = [(0, Fp2.one)])
    (hpl : (claimPoint p (rhoFull.take (slotShape P s).1)).length = p.log)
    (hfit : 2 ^ p.log ≤ (plane lane).length)
    (hpc : ∀ a ∈ claimPoint p (rhoFull.take (slotShape P s).1), a.Canon)
    (hext : p.extRound < (rhoFull.drop (slotShape P s).1).length) (hpair : pair.Canon)
    (hcs : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane →
      assign q.cm (buildClaim P q (claimPoint q (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) q.extRound)
        Fp2.zero) =
      base q.cm (buildClaim P q (claimPoint q (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) q.extRound)
        Fp2.zero).parts)
    (hlaw : ∀ (idx : ℕ) (Tm : SelectedTerminal), selectedPrivate lane 0 df.tabs = some (idx, p) →
      terminalFor (plane lane) p (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) = some Tm →
      tv = (Tm.value pair).toK shdP_U) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P assign (some lane) plane pair df
        (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) =
      termsVectorFromView P (csSel (some lane) tv base) s df rhoFull := by
  have hes : ∀ e ∈ rhoFull.drop (slotShape P s).1, e.Canon := fun e he => hcan e (List.mem_of_mem_drop he)
  obtain ⟨Tm, hT, hTc⟩ := terminal_exists (plane lane) p _ _ pair hsl hpl hfit hpc hes hext hpair
  obtain ⟨hs, hf⟩ := sel_last lane l p hp hl
  rw [← htabs] at hs hf
  have htv := hlaw _ Tm hs hT
  refine term_words_selected P assign (csSel (some lane) tv base) lane plane pair s df rhoFull
    _ p Tm hs hT hf hTc ?_ ?_
  · intro q hq hql
    dsimp only
    rw [csSel_off lane tv base _ _ hql]
    exact hcs q hq hql
  · intro q _ hql
    dsimp only
    rw [csSel_on lane tv base _ _ hql]
    exact htv

section

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

noncomputable def incTermWords (vd : ℕ) (u : ℕ → Dig) (epRd : Cm → List Block.ZPart → shdP_K) (jt : shdP_K)
    (t : Fin (shdSegNS ⟨0, by decide⟩)) : List Fp2 :=
  termsVectorFromView (atLog (incBp cfg vd u) (incEl cfg vd t.val)) (csSel (jIncSel t.val) jt epRd) t.val
    (incDfU cfg vd u t.val) (segRhos u ⟨0, by decide⟩ t)

end

section

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

noncomputable def outTermWords (vd : ℕ) (u : ℕ → Dig) (epRd : Cm → List Block.ZPart → shdP_K) (jt : shdP_K)
    (t : Fin (shdSegNS ⟨27, by decide⟩)) : List Fp2 :=
  termsVectorFromView (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) (csSel (jOutcSel t.val) jt epRd)
    t.val (outDfU cfg vd u t.val) (segRhos u ⟨27, by decide⟩ t)

end

section

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

noncomputable def blkTermWords (vd : ℕ) (u : ℕ → Dig) (tc : Fin blkTowerSites → shdP_K) (jtIn jtOut : shdP_K)
    (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) : List Fp2 :=
  termsVectorFromView (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN)
    (csSel (Blk.selected k.val t.val) (if t.val = 21 then jtIn else jtOut) (blkCsV tc)) t.val
    (blkDfU cfg vd u k t.val) (segRhos u (blkSeg k) t)

end
section

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg)

variable (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))

include hacc in
/-- The complete native terminal vector at the retained view, with no reader-law premise. -/
theorem input_term_words (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    ConcreteSlots.privateWords shdP_U shdP_hbij (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val))
      (incAsgL1 cfg dBase l2₀ verdict d ω (extend (vJ B W v))) (jIncSel t.val) (incPlaneL1 hR hWeights hIn verdict d ω) (incPairL1 ω) (incDfU cfg verdict (extend (vJ B W v)) t.val)
      ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).take (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1) ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1) =
      incTermWords cfg verdict (extend (vJ B W v))
        (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).1
        ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).2.1.2.1 ⟨0, by decide⟩)
        t := by
  have hlen : (segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).length =
      slotN (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val :=
    (segRhos_length _ _ t).trans (incN_eq cfg hPins verdict _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) ⟨0, by decide⟩ t
  have hrd : ∀ p, Tab.priv p ∈ (incDfU cfg verdict (extend (vJ B W v)) t.val).tabs →
      recB (jIncSel t.val) p = false →
      incAsgL1 cfg dBase l2₀ verdict d ω (extend (vJ B W v)) p.cm
        (buildClaim (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).take
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1)
            p.extRound) Fp2.zero) =
      (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).1 p.cm
        (buildClaim (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).take
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1)
            p.extRound) Fp2.zero).parts :=
    fun p hp hn => SolB1DEpReads.InEpReads hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) verdict hacc
      hPins.hV d ω l2₀ t p hp hn
  unfold incTermWords
  by_cases h1 : t.val = 1
  · have ht : t = ⟨1, by decide⟩ := Fin.ext h1
    subst ht
    obtain ⟨hp, hg, hb⟩ := inc_premises cfg hPins verdict
    obtain ⟨-, hdef⟩ := ZkSD2IncF.inc_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) hacc verdict d
    have hd := loopDf_spec (hdef 1 (by decide))
    rw [Nat.zero_add] at hd
    obtain ⟨l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hlcm⟩ :=
      v_slot1_tabs _ _ _ _ (incCfg cfg verdict).input hp hg hb (incChU (extend (vJ B W v)))
        (incChU_len _) (incChU_canon _) _ _ (slotDr_len _ _ _ _) (slotDr_canon _ _ _ _) _ hd
    have hshape := v_slot1_shape _ _ _ _ (incCfg cfg verdict).input hp hg hb (incChU (extend (vJ B W v)))
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ ⟨1, by decide⟩).drop
        (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict 1)) 1).1).length := by
      rw [hext0, List.length_drop, segRhos_length, hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
      intro q hq h
      rcases hlcm q hq with hc | hc <;> rw [hc] at h <;> cases h
    rw [ZkSD2Pln.incPairL1_eq ω]
    refine term_words_sel _ _ _ _ .output _ _ 1 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact le_trans (by norm_num) (incPlaneL1_emb hR hWeights hIn verdict d ω).2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (ZkSD2BlkS.pairAt_canon ω _ _) ?_ ?_
    · intro q hq hql
      refine hrd q hq ?_
      show recB (some Lane.output) q = false
      exact decide_eq_false hql
    · intro idx Tm hs hT
      exact ZkSDSelT.selTermAt_inC B hdom hsh hx0 (epTot B hdom hsh hPins) W v verdict d ω hacc idx p hs Tm hT
  · have hsel : jIncSel t.val = none := by unfold jIncSel; rw [ite_eq_right h1]
    rw [hsel]
    refine term_words_unsel _ _ _ _ _ _ _ _ _ hlen hcan fun p hp => ?_
    exact hrd p hp (by rw [hsel]; rfl)

end

section

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)

include hacc in
/-- The complete native terminal vector at the retained view, with no reader-law premise. -/
theorem output_term_words (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    ConcreteSlots.privateWords shdP_U shdP_hbij (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN)
      (outAsgL1 hOut dBase l2₀ verdict d ω (extend (vJ B W v))) (jOutcSel t.val) (outPlaneL1 hR hWeights hIn verdict d ω) (pairAt ω .outC (jOutcSel t.val)) (outDfU cfg verdict (extend (vJ B W v)) t.val)
      ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).take (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1) ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1) =
      outTermWords cfg verdict (extend (vJ B W v))
        (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).2
        ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).2.1.2.1 ⟨53, by decide⟩)
        t := by
  have hlen : (segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).length =
      slotN (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val :=
    (segRhos_length _ _ t).trans (outN_eq (dInstStatic cfg verdict) _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) ⟨27, by decide⟩ t
  have hrd : ∀ p, Tab.priv p ∈ (outDfU cfg verdict (extend (vJ B W v)) t.val).tabs →
      recB (jOutcSel t.val) p = false →
      outAsgL1 hOut dBase l2₀ verdict d ω (extend (vJ B W v)) p.cm
        (buildClaim (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).take
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1)
            p.extRound) Fp2.zero) =
      (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).2 p.cm
        (buildClaim (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).take
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1)
            p.extRound) Fp2.zero).parts :=
    fun p hp hn => SolB1DEpReads.OutEpReads hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) verdict
      hacc hPins.hV d ω l2₀ t p hp hn
  unfold outTermWords
  by_cases h0 : t.val = 0
  · have ht : t = ⟨0, by decide⟩ := Fin.ext h0
    subst ht
    obtain ⟨hp, hg, hb⟩ := outV_premises hOut cfg verdict d
    obtain ⟨-, hdef⟩ := ZkSD2OutF.out_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) hacc verdict d
    have hd0 := loopDf_spec (hdef 0 (by decide))
    rw [Nat.zero_add] at hd0
    have hd1 : (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN).define 0
        (outHistU cfg verdict (extend (vJ B W v)) 0)
        (slotDr (outBp cfg verdict) (extend (vJ B W v)) (outB0 + slotsFixedLen (outBp cfg verdict) 0 0) 0) =
        .ok (outDfU cfg verdict (extend (vJ B W v)) 0) := hd0
    rw [outAtLog cfg verdict] at hd1
    obtain ⟨l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hlcm⟩ :=
      vO_slot0_tabs _ R _ _ (outWit hOut verdict d) (incCfg cfg verdict).output hp hg hb _ _ _ hd1
    have hshape := vO_slot0_shape _ R _ _ (outWit hOut verdict d) (incCfg cfg verdict).output hp hg hb
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ ⟨0, by decide⟩).drop
        (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) 0).1).length := by
      rw [hext0, List.length_drop, segRhos_length, outAtLog cfg verdict, hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .input := by
      intro q hq h
      rw [hlcm q hq] at h
      cases h
    have hPl := planeIsOut_prepare (outWit hOut verdict d).y25 (incTraj hR hWeights hIn verdict d) (pairsL1 ω)
      (fun p => congrFun (shdU1_blkState_last R hR hWeights hIn hOut d.1 ⟨verdict, d.2⟩) p)
    refine term_words_sel _ _ _ _ .input _ _ 0 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact le_trans (by norm_num) hPl.2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (ZkSD2BlkS.pairAt_canon ω _ _) ?_ ?_
    · intro q hq hql
      refine hrd q hq ?_
      show recB (some Lane.input) q = false
      exact decide_eq_false hql
    · intro idx Tm hs hT
      exact ZkSDSelT.selTermAt_outC B hdom hsh hx0 (epTot B hdom hsh hPins) W v verdict d ω hacc idx p hs Tm hT
  · have hsel : jOutcSel t.val = none := by unfold jOutcSel; rw [ite_eq_right h0]
    rw [hsel]
    refine term_words_unsel _ _ _ _ _ _ _ _ _ hlen hcan fun p hp => ?_
    exact hrd p hp (by rw [hsel]; rfl)

end

section

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)

include hacc in
/-- The complete native terminal vector at the retained view, with no reader-law premise. -/
theorem block_term_words (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    ConcreteSlots.privateWords shdP_U shdP_hbij (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
      (blkRdJ (blkW hR hWeights hIn verdict d k) ((drL1 dBase l2₀ ω).block k) ((drL1 dBase l2₀ ω).compact k) (blkHistU cfg verdict (extend (vJ B W v)) k t.val)) (Blk.selected k.val t.val) (blkPlaneL1 hR hWeights hIn verdict d ω k) (pairAt ω (.block k.val) (Blk.selected k.val t.val)) (blkDfU cfg verdict (extend (vJ B W v)) k t.val)
      ((segRhos (extend (vJ B W v)) (blkSeg k) t).take (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t.val).1) ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t.val).1) =
      blkTermWords cfg verdict (extend (vJ B W v))
        (((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1)
        ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
          ⟨2 * k.val + 1, by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
        ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
          ⟨2 * (k.val + 1), by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
        k t := by
  have ht23 : t.val < 23 := lt_of_lt_of_eq t.isLt (segOf_ns k)
  have hlen : (segRhos (extend (vJ B W v)) (blkSeg k) t).length =
      slotN (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t.val :=
    (segRhos_length _ _ t).trans (blkN_eq (dInstStatic cfg verdict) k _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) (blkSeg k) t
  have hrd : ∀ q, Tab.priv q ∈ (blkDfU cfg verdict (extend (vJ B W v)) k t.val).tabs →
      blkRdJ (blkW hR hWeights hIn verdict d k) ((drL1 dBase l2₀ ω).block k) ((drL1 dBase l2₀ ω).compact k)
          (blkHistU cfg verdict (extend (vJ B W v)) k t.val) q.cm
        (buildClaim (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) q
          (claimPoint q ((segRhos (extend (vJ B W v)) (blkSeg k) t).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1) q.extRound) Fp2.zero) =
      blkCsV (((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1) q.cm
        (buildClaim (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) q
          (claimPoint q ((segRhos (extend (vJ B W v)) (blkSeg k) t).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) (blkSeg k) t).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
              t.val).1) q.extRound) Fp2.zero).parts := by
    intro q hq
    cases hcm : q.cm with
    | a => exact blkClaimReadsA B hdom hsh hx0 ep W v verdict d ω hacc l2₀ k t.val ht23 q hq hcm
    | h => exact blkClaimReadsH B hdom hsh hx0 ep W v verdict d ω hacc l2₀ k t.val ht23 q hq hcm
    | inp => exact Fp2.toK_zero shdP_U
    | out => exact Fp2.toK_zero shdP_U
  unfold blkTermWords
  by_cases h21 : t.val = 21
  · have ht : t = ⟨21, by rw [segOf_ns]; decide⟩ := Fin.ext h21
    subst ht
    rw [blk_sel21 k]
    obtain ⟨-, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB
      (vJ B W v) hacc verdict d k
    have hd := loopDf_spec (hdef 21 (by decide))
    rw [Nat.zero_add] at hd
    obtain ⟨hshape, l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hla⟩ :=
      jBlk_io_tabs (dInstStatic cfg verdict) (dInst_stmt cfg verdict) hR k 21 (Or.inl rfl) _ _ _ hd
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).drop
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 21).1).length := by
      rw [hext0, List.length_drop, hlen, hshape]
      unfold slotN
      rw [hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .input := by
      intro q hq h
      rw [hla q hq] at h
      cases h
    refine term_words_sel _ _ _ _ .input _ _ 21 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact (blkPlane_in hR hWeights hIn verdict d ω k).2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (pairAt_canon ω _ _)
      (fun q hq _ => hrd q hq) ?_
    intro idx Tm hs hT
    simpa only [ite_true] using (ZkSDSelT.selTermAt_blkIn B hdom hsh hx0 ep W v verdict d ω hacc k idx p hs Tm hT)
  · by_cases h22 : t.val = 22
    · have ht : t = ⟨22, by rw [segOf_ns]; decide⟩ := Fin.ext h22
      subst ht
      rw [blk_sel22 k]
      obtain ⟨-, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB
        (vJ B W v) hacc verdict d k
      have hd := loopDf_spec (hdef 22 (by decide))
      rw [Nat.zero_add] at hd
      obtain ⟨hshape, l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hla⟩ :=
        jBlk_io_tabs (dInstStatic cfg verdict) (dInst_stmt cfg verdict) hR k 22 (Or.inr rfl) _ _ _ hd
      have hext : p.extRound < ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).drop
          (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
            22).1).length := by
        rw [hext0, List.length_drop, hlen, hshape]
        unfold slotN
        rw [hshape]
        decide
      have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
        intro q hq h
        rw [hla q hq] at h
        cases h
      refine term_words_sel _ _ _ _ .output _ _ 22 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
        ((hplen _).trans hlog.symm)
        (by rw [hlog]; exact (blkPlane_out hR hWeights hIn verdict d ω k).2)
        (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (pairAt_canon ω _ _)
        (fun q hq _ => hrd q hq) ?_
      intro idx Tm hs hT
      simpa only [ite_eq_right (by decide : ¬ (22 : ℕ) = 21)] using
        (ZkSDSelT.selTermAt_blkOut B hdom hsh hx0 ep W v verdict d ω hacc k idx p hs Tm hT)
    · rw [selected_none k.val t.val h21 h22]
      exact term_words_unsel _ _ _ _ _ _ _ _ _ hlen hcan hrd

end

/-- A component fixture reads an ordered list containing the same private table twice. -/
def termFixtureTable : Priv := ⟨.out, [], 0, [], 0, 0⟩

/-- Repeated native private words retain their positions and their canonical value. -/
theorem repeated_term_fixture (P : BlockParams) (a : shdP_K) (s : ℕ) (rho : List Fp2) :
    termsVectorFromView P (fun _ _ => a) s
      ⟨[.priv termFixtureTable, .priv termFixtureTable], fun _ => Fp2.zero, []⟩ rho =
      [ofK shdP_U shdP_hbij a, ofK shdP_U shdP_hbij a] := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shdP_K
  premises a := a = 1
  honestAccepts a := ∀ P s rho,
    termsVectorFromView P (fun _ _ => a) s
      ⟨[.priv termFixtureTable, .priv termFixtureTable], fun _ => Fp2.zero, []⟩ rho =
      [ofK shdP_U shdP_hbij 1, ofK shdP_U shdP_hbij 1]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : shdP_K), rfl, ?_⟩
  exact fun P s rho => repeated_term_fixture P 1 s rho

/-- An incorrect retained value changes the actual two-word vector. -/
theorem nonVacuity_discriminates (P : BlockParams) (s : ℕ) (rho : List Fp2) :
    termsVectorFromView P (fun _ _ => 0) s
      ⟨[.priv termFixtureTable, .priv termFixtureTable], fun _ => Fp2.zero, []⟩ rho ≠
      [ofK shdP_U shdP_hbij 1, ofK shdP_U shdP_hbij 1] := by
  rw [repeated_term_fixture]
  intro h
  have hw := (List.cons.inj h).1
  have hk := congrArg (Fp2.toK shdP_U) hw
  rw [toK_ofK, toK_ofK] at hk
  exact zero_ne_one hk

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotTerms
