/-
Original routed claim bundles read back from the same emitted slot proofs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCensusWeights

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestClassify (SlotData)
open ZK60.J
open ZK60.J.Blk (jSlotClaims)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoAt selEsAt)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps

/-- The ORIGINAL fixed writer returns the SAME terminal words in its proof and slot record. -/
theorem claims_raw_words {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (slot : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sp : SlotProof) (rc : SlotRec) (ac : Acc)
    (h : ((slotProveFixedProg L hL key P D slot active hist acc tr).res H u base).1 = some (sp,rc,ac)) :
    rc.terms = sp.terms := by
  obtain ⟨df,vals,_,_,_,_,_,_,_,_,_,_,_,hrt,_,_,hsp,_⟩ :=
    slotProveFixedProg_res_some L hL key P D slot active hist acc tr H u base sp rc ac h
  exact hrt.trans hsp.symm

/-- One exact original claim update using ONLY public slot readers and the SAME emitted terminal words. -/
def claimsReadStep (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2)) (base slot : ℕ)
    (cl : Claims4) (sp : SlotProof) : Option Claims4 :=
  let df := ZkSD2Def.loopDf P elog u beta gamma alpha pre base slot 0
  match jSlotClaims (atLog P (elog slot)) (sel slot) (selRhoAt (atLog P (elog slot)) u base slot)
    (selEsAt (atLog P (elog slot)) u base slot) sp.terms df.tabs 0 cl [] with
  | .error _ => none
  | .ok r => some r.1

attribute [local irreducible] slotProveFixedProg

/-- EVERY accepted original owned step supplies this exact proof-word claim update.
Its private callbacks, prepared planes/pairs and raw record are absent from the getter. -/
theorem claims_step {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (slot : ℕ) (active : Bool) (cur : SlotCursor) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha slot active cur).res H u base).1 = some out) :
    claimsReadStep P elog sel beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.acc.claims out.1 =
      some out.2.acc.claims := by
  let Ps := atLog P (elog slot)
  let info : Option (Lane × Fp2 × List Fp) := match sel slot with
    | none => none
    | some lane => (cur.pairs.take stage lane).map
        (fun pn => (lane,pn.1,OwnedSlot.sourcePlane prepared cur.pairs.next))
  let act := active && match sel slot with | none => true | some _ => info.isSome
  let data := match info with
    | none => D slot Fp2.zero
    | some (lane,pair,plane) => OwnedSlot.ownSlotData Ps (D slot) lane plane pair
  let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps data slot act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base
  have hp : (if act then ownedSlotPost Ps (sel slot) stage prepared slot cur beta gamma alpha raw else none) = some out := by
    unfold ownedSlotStepProg at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen Ps slot) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    exact h
  have hpost : ownedSlotPost Ps (sel slot) stage prepared slot cur beta gamma alpha raw = some out := by
    cases ha : act with
    | false => rw [ha] at hp; cases hp
    | true => rw [ha] at hp; exact hp
  obtain ⟨sp,rc,ac,r,hr,ht,hcl⟩ := SolB1DTokenClaim.post_tail Ps (sel slot) stage prepared slot cur beta gamma alpha raw out hpost
  obtain ⟨rc0,ac0,hraw,_,_⟩ := SolB1DStepWords.post_original_proof Ps (sel slot) stage prepared slot cur beta gamma alpha raw out hpost
  have hsp : sp = out.1 := congrArg Prod.fst (Option.some.inj (hr.symm.trans hraw))
  obtain ⟨df,new,hd,hc⟩ := SolB1DTokenClaim.tail_claims Ps (sel slot) slot _ cur.acc sp rc ac raw.2 r ht
  obtain ⟨_,_,_,_,_,_,_,_,hdr,_,_,hrho,hes,_⟩ :=
    slotProveFixedProg_res_some L hL B1SliceCore.JTrTag.stage.key Ps data slot act
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr H u base sp rc ac hr
  have hw := claims_raw_words hL B1SliceCore.JTrTag.stage.key Ps data slot act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr H u base sp rc ac hr
  rw [hdr] at hd
  have hdf := SolB1DCensus.census_df0 P elog u beta gamma alpha cur base slot df hd
  have hrho' : rc.rho = selRhoAt Ps u base slot := by rw [hrho]; rfl
  have hes' : rc.es = selEsAt Ps u base slot := by rw [hes]; rfl
  rw [hrho',hes',hw,hsp,← hcl] at hc
  unfold claimsReadStep
  rw [hdf]
  dsimp only
  rw [hc]

/-- Complete original routed claim bundle from ordered proof words and public slot readers. -/
def claimsReadLoop (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) :
    List (List Fp2) → ℕ → ℕ → Claims4 → List SlotProof → Option Claims4
  | _,_,_,cl,[] => some cl
  | pre,base,slot,cl,sp :: tail => do
    let next ← claimsReadStep P elog sel beta gamma alpha u pre base slot cl sp
    claimsReadLoop P elog sel beta gamma alpha u (pre ++ [slotDr P u base slot])
      (base + slotFixedLen P slot) (slot + 1) next tail

/-- The ENTIRE original loop's complete claims, including every value and original order, are this proof-only getter. -/
theorem claims_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (n : ℕ) (active : Bool) (slot : ℕ) (cur : SlotCursor) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active slot cur).res H u base).1 =
      some (sps,last)) :
    claimsReadLoop P elog sel beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.acc.claims sps =
      some last.acc.claims := by
  induction n generalizing active slot cur base sps last with
  | zero =>
    change (if active then some ([],cur) else none) = some (sps,last) at h
    cases active
    · cases h
    · cases Option.some.inj h
      rfl
  | succ n ih =>
    obtain ⟨sp,next,tail,hs,ht,hl⟩ := SolB1DSlotScalar.scalar_loop_cons hL P elog sel D prepared stage beta gamma alpha
      n active slot cur H u base sps last h
    have hc := claims_step hL P elog sel D prepared stage beta gamma alpha slot active cur H u base (sp,next) hs
    have hd := (ZkSD2Def.ownedSlotStep_def hL P elog sel D prepared stage beta gamma alpha slot active cur H u base hs).2
    have hi := ih true (slot + 1) next (base + slotFixedLen P slot) tail last ht
    rw [hl,claimsReadLoop,hc]
    change claimsReadLoop P elog sel beta gamma alpha u (cur.recs.map SlotRec.draws ++ [slotDr P u base slot])
      (base + slotFixedLen P slot) (slot + 1) next.acc.claims tail = some last.acc.claims
    rw [← hd]
    exact hi

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InStageCuts OutStageCuts InPrefixOk OutPrefixOk inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.ProtocolClassify (StgSame)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0 jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.J.Run (jIncSel jOutcSel)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Actual original input-prefix claims, at the exact original returned proof list and public position. -/
theorem claims_input_prefix {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : InStageCuts) (hp : InPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    claimsReadLoop (C.input.bp (incCtx C.input.pub c.am.2.2.1)) (incElog C.input.pub C.input.geo.bLogN)
      jIncSel Fp2.zero Fp2.zero Fp2.zero u [] (base + 4 + inputAMLen + treePtLen (.inl .inH) + 3)
      0 {} sps = some cur.acc.claims := by
  have hl := SolB1DEndProofs.input_prefix_original_loop hL C hStg cs s active before H u base c hp sps cur hs
  exact claims_loop hL _ _ _ _ _ _ _ _ _ 4 _ 0 _ H u _ sps cur hl

/-- Actual original output-prefix claims, retaining SAME head challenges and every original emitted proof. -/
theorem claims_output_prefix {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts) (hp : OutPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    claimsReadLoop C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2 u []
      (base + outputAMLen + treePtLen (.inl .outH) + 3) 0 {} sps = some cur.acc.claims := by
  have hl := SolB1DEndProofs.output_prefix_original_loop hL C hStg cs s active before H u base c hp sps cur hs
  exact claims_loop hL _ _ _ _ _ _ _ _ _ 8 _ 0 _ H u _ sps cur hl

/-- Actual original block body's COMPLETE routed claims at its SAME native slot-loop cut, for EVERY block. -/
theorem claims_block_body {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (h : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    claimsReadLoop (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
      bga.1 bga.2.1 bga.2.2 u [] base 0 {} sps = some cur.acc.claims := by
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before active bga tree t H u base sps cur mo tr h
  unfold SolB1DMidCode.midBodySlots at hl
  exact claims_loop hL _ _ _ _ _ _ _ _ _ 23 active 0 _ H u base sps cur hl

open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (jBlkFixedProgGen jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga blkSlotBase jBlkDrawHProg_res_bga)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open private jBlkFixedProgGen_res_eq jBlkEndProg_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- The original accepted block supplies its SAME body and the ORIGINAL source-map success on its exact claim bundle. -/
theorem claims_block_stage_cut {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin ZK60.J.blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin ZK60.J.blocks, StgSame (C.middle j) QLTopB.cBlkP)
    (s : NativeSample) (k : Fin ZK60.J.blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    ∃ (act : Bool) (t : Tr) (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr),
      (jBlkBodyProg L hL C s k before act (blkBga tidA tidM u base)
        (levelsOfV u 12 (base + 2 + treePtLen tidA)) t).res H u (blkSlotBase tidA tidM tidH base) =
        (some (sps,cur),mo,tr) ∧ (OwnedBlock.openingInput BlockSources.mapShieldClaims cur.acc.claims.a
        (cur.acc.claims.h ++ [(C.middle k).logupSumClaim])).isOk = true := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  have htree0 : rAM.2.2 = levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA) := by
    rw [← hrAM]
    exact SolB1DMidCode.mid_commit_mtree hL cs tidA tidM C s k before H u base
  have htree := (congrArg (cast (congrArg MerkleLevels hdM)) htree0).trans (SolB1DMidCode.mid_levels_cast hdM u _)
  generalize hrH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  have hbga : rH.1 = blkBga tidA tidM u base := by
    rw [← hrH]
    exact jBlkDrawHProg_res_bga hL cs _ _ _ s k _ _ _ H u base
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
  generalize hrB : (jBlkBodyProg L hL C s k before act rH.1
    (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = rBdy at h
  rw [jBlkEndProg_res_eq hL cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  rcases rBdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at h
    cases h
  · have hc := ZkSDBSel.assemble_srcOk h
    refine ⟨act,rH.2.2,sps,cur,mo,tr,?_,hc⟩
    rw [← hbga,← htree]
    exact hrB

open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)

/-- Original opening-input success hands the compact tower precisely this original source-map result. -/
theorem claims_opening_map (a h : List Block.ZClaim) (bal : Block.ZClaim)
    (data : BlockSrc × List Fp2 × List Fp2)
    (hdata : openingInput mapShieldClaims a (h ++ [bal]) = .ok data) :
    mapShieldClaims a h bal = some data.1 := by
  unfold openingInput at hdata
  rw [BlkBalJ.splitLast_snoc] at hdata
  cases hb : Blk.balanceOk bal with
  | false => simp only [hb,Bool.not_false,ite_true,bind,Except.bind] at hdata; cases hdata
  | true =>
    simp only [hb,Bool.not_true,bind,Except.bind] at hdata
    cases hm : mapShieldClaims a h bal with
    | none => rw [hm] at hdata; cases hdata
    | some src =>
      rw [hm] at hdata
      cases Except.ok.inj hdata
      rfl

/-- A single A-table definition exercises the original proof-word claim reader. -/
def claimsFixturePriv : Priv := { ZkSDJCen.nvPriv with cm := .a }

def claimsFixtureDef : SlotDef := ⟨[.priv claimsFixturePriv],fun _ => Fp2.zero,[]⟩
def claimsFixtureP : BlockParams := { cBlkP with define := fun _ _ _ => .ok claimsFixtureDef }

def claimsFixture (keep : Bool) : Option (List Fp2) :=
  (claimsReadStep claimsFixtureP (fun _ => 0) (fun _ => none) Fp2.zero Fp2.zero Fp2.zero (fun _ => zeroDig)
    [] 0 0 {} ⟨Fp2.zero,[],if keep then [Fp2.one] else []⟩).map (fun cl => cl.a.map Block.ZClaim.value)

/-- The SAME original reader returns the emitted word, and its zero fallback when ONLY that word is removed. -/
theorem claims_fixture_words : claimsFixture true = some [Fp2.one] ∧ claimsFixture false = some [Fp2.zero] := by
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises keep := keep = true
  honestAccepts keep := claimsFixture keep = some [Fp2.one]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true,rfl,by change claimsFixture true = some [Fp2.one]; decide +kernel⟩

/-- Removing ONLY the emitted word changes the SAME original claim value readback. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := by
  change claimsFixture false ≠ some [Fp2.one]
  decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead
