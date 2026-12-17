/-
Original complete routed claims and compact source inputs from existing retained views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open OwnedSchedule (SlotCursor)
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

/-- The original input claims at exact public slot positions, from returned proof words. -/
def claimsInputWords (C : NativeConfig) (u : ℕ → Dig) (sps : List SlotProof) : Option Claims4 :=
  claimsReadLoop (C.input.bp (incCtx C.input.pub (incChU u))) (incElog C.input.pub C.input.geo.bLogN)
    jIncSel Fp2.zero Fp2.zero Fp2.zero u [] incB0 0 {} sps

/-- The original output claims at exact public slot positions. -/
def claimsOutputWords (C : NativeConfig) (u : ℕ → Dig) (sps : List SlotProof) : Option Claims4 :=
  claimsReadLoop C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
    (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 u [] outB0 0 {} sps

/-- The original complete block claims, including each value and the original order. -/
def claimsBlockWords (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) (sps : List SlotProof) : Option Claims4 :=
  claimsReadLoop (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
    (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 u [] (blkB0 k) 0 {} sps

/-- Actual source-map output and original A/H value vectors. This contains data only. -/
abbrev ClaimsSourceData := BlockSrc × List Fp2 × List Fp2

/-- The ORIGINAL compact opening input, preserving balance and source-map refusals. -/
def claimsSourceOf (P : BlockParams) (cl : Claims4) : Option ClaimsSourceData :=
  match openingInput mapShieldClaims cl.a (cl.h ++ [P.logupSumClaim]) with
  | .error _ => none
  | .ok d => some d

/-- The original successful opening input is exactly the pure source getter's returned data. -/
theorem claims_source_of_opening (P : BlockParams) (cl : Claims4) (data : ClaimsSourceData)
    (h : openingInput mapShieldClaims cl.a (cl.h ++ [P.logupSumClaim]) = .ok data) :
    claimsSourceOf P cl = some data := by
  unfold claimsSourceOf
  rw [h]

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- Complete IN claim readback from the EXISTING L1 and segment views. -/
noncomputable def claimsRetainedInput (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) : Option Claims4 :=
  claimsInputWords (incCfg cfg vd) (extend (vJ B W v))
    (List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 x2))

/-- Complete OUT claim readback from the SAME existing view types. -/
noncomputable def claimsRetainedOutput (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩)) : Option Claims4 :=
  claimsOutputWords (incCfg cfg vd) (extend (vJ B W v))
    (List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd x1 x2))

/-- Complete original block claim bundle from existing joint/compact terminal and segment views. -/
noncomputable def claimsRetainedBlock (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) : Option Claims4 :=
  claimsBlockWords (incCfg cfg vd) (extend (vJ B W v)) k
    (List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k x2))

/-- Original compact source and A/H value vectors from ONLY the existing views and public parameters. -/
noncomputable def claimsRetainedSource (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) : Option ClaimsSourceData := do
  let cl ← claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2
  claimsSourceOf ((incCfg cfg vd).middle k) cl

/-- All28 complete claim getters and all26 original source inputs are successful. -/
noncomputable def claimsRetainedReady (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (seg : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec seg) (astQs seg)) : Prop :=
  (claimsRetainedInput B hdom hsh hx0 hPins W v vd x1 (x2 ⟨0,by decide⟩)).isSome = true ∧
  (claimsRetainedOutput B hdom hsh hx0 hPins W v vd x1 (x2 ⟨27,by decide⟩)).isSome = true ∧
  ∀ k, (claimsRetainedBlock B hdom hsh hx0 W v vd x1 k (x2 (blkSeg k))).isSome = true ∧
    (claimsRetainedSource B hdom hsh hx0 W v vd x1 k (x2 (blkSeg k))).isSome = true

variable (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

include ha in
/-- SAME original input closing cursor, all claims and values, derived from its accepted original prefix. -/
theorem claims_input_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let hd := headAt hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
    let st := mkStartState s hd.header hd.source
    let ei := incEndAt hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
      e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
    claimsRetainedInput B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)) =
        some ei.cur.acc.claims := by
  intro u s C hd st ei
  obtain ⟨sps,hs,hview,_,_⟩ := SolB1DViewProofs.accepted_input_retained_proofs B hdom hsh hx0 hPins W v vd ha y cs e he
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  have hp := hE.2.1
  have hh := (congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) hp.2.1).trans
    (ZkSD2Stg.jIncAMHeadProg_res_ch hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) C s e.input.bind.2
      (fun _ => zeroDig) u jInBase)
  have hc := claims_input_prefix hL C (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd))
    cs s true st (fun _ => zeroDig) u jInBase e.input hp sps ei.cur hs
  rw [hh,hview] at hc
  exact hc

include ha in
/-- SAME original output closing cursor, all claims and values, read from the existing views. -/
theorem claims_output_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    claimsRetainedOutput B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩)) =
        some eo.cur.acc.claims := by
  intro u s C before eo
  obtain ⟨sps,hs,hview,_,_⟩ := SolB1DViewProofs.accepted_output_retained_proofs B hdom hsh hx0 hPins W v vd ha y cs e he
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  have hp := hE.2.2.1
  have hh := (congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) hp.1).trans
    (ZkSD2Stg.jOutcHeadProg_res_ch hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) C s before
      (fun _ => zeroDig) u jOutBase)
  have hc := claims_output_prefix hL C (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg vd))
    cs s true before (fun _ => zeroDig) u jOutBase e.output hp sps eo.cur hs
  rw [hh,hview] at hc
  exact hc

/-- The SAME accepted native body relates the full claim values to the EXISTING answer-only selection. -/
theorem claims_block_body_rel {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) QLTopB.cBlkP) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (h : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    ZkSDBSel.ClRel cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u bga base) := by
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before active bga tree t H u base sps cur mo tr h
  unfold SolB1DMidCode.midBodySlots at hl
  exact ZkSDBSel.loop_cl hL _ _ _ _ _ _ _ _ _ H u 23 active 0 _ base {} hl ZkSDBSel.clRel_empty

include ha in
/-- EACH actual original block's compact source input and full claim bundle equal the existing-view getters.
All native body/source-map success and source custody are derived from the SAME original accepted parent run. -/
theorem claims_block_source_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
    ∃ (before : WireRun.RunState Committed) (act : Bool) (t : Tr) (sps : List SlotProof) (cur : SlotCursor)
      (mo : Block.MaskOpening) (tr : Tr) (data : ClaimsSourceData),
      (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res
        (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) ∧
      claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some cur.acc.claims ∧
      openingInput mapShieldClaims cur.acc.claims.a (cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) = .ok data ∧
      claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data ∧
      mapShieldClaims cur.acc.claims.a cur.acc.claims.h (C.middle k).logupSumClaim = some data.1 ∧
      ZkSDBSel.ClRel cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) := by
  intro u s C x1 x2
  have hp := SolB1DSourceRun.stages_source_custody hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1
  dsimp only at hp
  rw [verdict_asAdm y] at hp
  obtain ⟨active,before,ws,q,hsrc,hq,_⟩ := hp.2.2 k
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  obtain ⟨act,t,sps,cur,mo,tr,hbody,hsrcOk⟩ := claims_block_stage_cut hL cs
    (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) hStg s k active before ws (fun _ => zeroDig) u
    (jBlkBase + jBlkLen * k.val) q hq
  have hb : (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res
      (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) := hbody
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before act (blkBgaU u k)
    (middleMaskTree u k) t (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig,zeroDig,zeroDig,[],t⟩
  have hn : ((B1StageOps.ownedSlotsFixedProg L hL (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) s.prepared (.block k.val)
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (shdSegNS (blkSeg k)) act 0
      (OwnedSchedule.slotStart head before.owner.pairs before.joint.census)).res (fun _ => zeroDig) u (blkB0 k)).1 =
        some (sps,cur) := by
    rw [ZkSD2BlkG.segOf_ns]
    exact hl
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act sps cur hsrc.2 hn
  have hview := hv.trans (SolB1DViewProofs.block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)
  have hc := claims_block_body hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
    (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb
  rw [hview] at hc
  change claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some cur.acc.claims at hc
  cases hopen : openingInput mapShieldClaims cur.acc.claims.a (cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
  | error err => rw [hopen] at hsrcOk; cases hsrcOk
  | ok data =>
    refine ⟨before,act,t,sps,cur,mo,tr,data,hb,hc,hopen,?_,claims_opening_map _ _ _ _ hopen,
      claims_block_body_rel hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
        (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb⟩
    unfold claimsRetainedSource
    rw [hc]
    change claimsSourceOf (C.middle k) cur.acc.claims = some data
    unfold claimsSourceOf
    rw [hopen]

include ha in
/-- Good branches supply ALL28 full claim getters and ALL26 original compact source inputs, at ALL installed coins.
The original stage executions and source-map checks are constructed internally. -/
theorem claims_retained_ready :
    claimsRetainedReady B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)) := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  have hi := claims_input_at B hdom hsh hx0 hPins W v vd ha y cs e he
  have ho := claims_output_at B hdom hsh hx0 hPins W v vd ha y cs e he
  dsimp only at hi ho
  refine ⟨by rw [hi]; rfl,by rw [ho]; rfl,?_⟩
  intro k
  obtain ⟨before,act,t,sps,cur,mo,tr,data,_,hc,_,hs,_⟩ := claims_block_source_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  exact ⟨by rw [hc]; rfl,by rw [hs]; rfl⟩

include ha in
/-- The direct complete proof-word readers are inhabited by the SAME actual retained providers at all28 stages. -/
theorem claims_words_ready :
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)
    let C := incCfg cfg vd
    let u := extend (vJ B W v)
    (claimsInputWords C u (List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨0,by decide⟩)))).isSome = true ∧
    (claimsOutputWords C u (List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨27,by decide⟩)))).isSome = true ∧
    ∀ k, (claimsBlockWords C u k (List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k (x2 (blkSeg k))))).isSome = true := by
  have hr := claims_retained_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨hr.1,hr.2.1,fun k => (hr.2.2 k).1⟩

/-- Altering ONLY the original balance word to one is refused by the ORIGINAL opening input. -/
theorem claims_source_bad_balance (P : BlockParams) (cl : Claims4) :
    claimsSourceOf {P with logupSumClaim := {P.logupSumClaim with value := Fp2.one}} cl = none := by
  have hbad : Blk.balanceOk {P.logupSumClaim with value := Fp2.one} = false := by
    unfold Blk.balanceOk
    have hn : Fp2.one ≠ Fp2.zero := by decide +kernel
    simp only [hn,decide_false,Bool.false_and]
  unfold claimsSourceOf openingInput
  rw [BlkBalJ.splitLast_snoc]
  dsimp only [Bind.bind,Except.bind]
  rw [hbad]
  rfl

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- A REAL deployed accepting vector realizes ALL28 routed claim bundles and ALL26 compact sources
for EVERY admitted input and installed coin. The original balance refusal is part of the same fixture. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
        claimsRetainedReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd
          (((towSideAt B admDom admSh ⟨x⟩).D1 (epTot B admDom admSh CompleteSVJ.jConfigPinsS_adm) W v vd).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs))
          (fun seg => (d2At B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd seg).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs) (cs.1.2 seg))) ∧
    ∀ (P : BlockParams) (cl : Claims4),
      claimsSourceOf {P with logupSumClaim := {P.logupSumClaim with value := Fp2.one}} cl = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,claims_source_bad_balance⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => claims_retained_ready B admDom admSh ⟨admX⟩
    CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The failed control is the SAME getter, after changing only its balance value. -/
theorem nonVacuity_discriminates (P : BlockParams) (cl : Claims4) :
    claimsSourceOf {P with logupSumClaim := {P.logupSumClaim with value := Fp2.one}} cl = none :=
  claims_source_bad_balance P cl

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt
