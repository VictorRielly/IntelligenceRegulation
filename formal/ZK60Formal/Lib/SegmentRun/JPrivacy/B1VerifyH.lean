/-
Route (b1), D110: honesty proof for the deployed receipt verifier twin (`B1Verify.verifyT`) and the full top-level
deployed prover twin (`B1TopT.topT`).

* Section 1: Pure-reask combinators (`honest_obind0`, `honest_ebind0`, `honest_ofoldMT`, `honest_reaskOnly_of_prefix`,
  `honest_transfer`) and total accepted-replay transfer (`loop_replay_honest_of_accept`,
  `stage_loop_replay_honest_of_accept`), plus query-length bounds for `mColsOC` and `colsCheckOC`.
* Section 2: Unconditional wire decoder round-trip with no canonicality premise (`rdFp_of_enc_ok`, `rdMany_of_enc_ok`,
  `rdColumn_of_enc_ok`, `rdHiding_of_enc_ok`, `rdSlots_of_enc_ok`, `rdMask_of_enc_ok`, `rdCore_of_enc_ok`,
  `decodeStage_of_enc_ok`), `packOCR_ok_expand`, and decoder honesty + exact-recovery theorems
  (`decodeBlockT_honest_and_ok`, `decodeInT_honest_and_ok`, `decodeOutT_honest_and_ok`).
* Section 3: Replay extraction from successful stage twins (`produceJointTowerT_end`, `incStageT_ok_verify`,
  `blockStageT_ok_verify`, `outcStageT_ok_verify`).
* Section 4: Full verifier honesty (`honest_verifyT`) and top-level prover honesty (`honest_topT`) with no collision
  or canonicality premise.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1DriveH

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1VerifyH

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (JFrame jCfgV2 jCoreOf jSrcAV2 jSrcHV2 jLimit jValidates rdJHeader rdU32)
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab mCol mCol_length mCol_canon ofMO ofOZ toMO_ofMO toOZ_ofOZ)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg JointGeo jointWireLen decodeJoint)
open ZK60.ProtocolClassify (ClsStmt shdP_cin shdP_U shdP_hbij)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData Layout)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible Draws)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner FinalOut)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.Lib.SegmentRun.JHonest.WriterShape (validate_shape)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInWireGeomOk jInWirePrefix jInWireLimit
  jInStageGeom)
open ZK60.Lib.SegmentRun.JHonest.OutWire (DecodedOutAttachment jOutColumnsLimit jOutWireGeomOk jOutWirePrefix
  jOutWireLimit jOutStageGeom shield3bOutJointGeo)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open private packCandidate nativeTake rdRecord rdPosition sortedUnique node from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcAbOC jcAbOC_bounded jcSqOC jcSqOC_bounded
  jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotB jcScVerifyOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR shieldPublicR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC jointCommitOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskVerifyOC mColsOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC pcsAtOC pcsVerifyOC colsCheckOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps incHeadOps checkTokenEpOC incShape tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps outShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (clsStartOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLJInst (jIncARows jIncHRows jTokRows jOutARows jOutHRows)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre eiPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre ejPre ejPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (mtPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (PureR PureB entryChecks)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vPureR vPureB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (pPlaneOC instS pbOf sampleD pubS topEpTable_hdr tokShape_shieldConfigR
  stageTag_shieldConfigR fromAdmissible_token jInstallFullSaltedDrawsS_token)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited leafPs pathPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (foldPath_queries_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (mColsPs mvQ mvPQ maskVerifyOC_queries_prefix)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (PcsColOk pcsColsPs pvQ pvPQ pcsVerifyOC_queries_prefix)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (expPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1FrontTab (tabHcW tableTreeOC_packCandidate_hcW)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt leafCnt_v2)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (BInfo b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo jointTailT produceJointTowerT honest_produceJointTowerT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI exOk tagIf run_tagIf vFirst b1sl_run_ret b1sl_rlog_ret
  jcSlotStepX_ok vSlotT toOC_vSlotT)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (vLoopT toOC_vLoopT)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockEnd (againOf rlog_againOf honest_againOf nav_obindC nav_bindC
  verifyOfInfo produceBlockTowerT_end)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (OpenMAHI pcsList vStSlotT toOC_vStSlotT jcJStSlotStepX_ok vStLoopT
  toOC_vStLoopT pcsAtT openMAHT)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI incStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI maskList blockStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI outcStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Emit (reaskOnly toOC_reaskOnly run_reaskOnly rlog_reaskOnly honest_reaskOnly
  GrpInfo InEmitI BlkEmitI OutEmitI encodeBlockJT groupPackT writeGroupsT encodeInJT packOutT encodeJOutT
  emitJInT emitBlockT finishJointT emitJOutT rlog_encodeBlockJT rlog_encodeInJT rlog_encodeJOutT)
open ZK60.Lib.SegmentRun.JPrivacy.B1EmitH (PosStored honest_reaskOnly_expandOCR honest_reaskOnly_posOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Drive (TraceI schedStepT runTraceT planStepT driveT attachT emitInJT emitBlkJT
  emitOutJT driveJT startT traceT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Verify (honest_bind0 bind0 obind0 ebind0 qvLiftT qvBndT qvRestoreT qvJBodyT
  decodeBlockT decOpensT groupReadT decodeInT outReadT decodeOutT vSlotReaskT toOC_vSlotReaskT rlog_vSlotReaskT
  vLoopReaskT vStSlotReaskT toOC_vStSlotReaskT rlog_vStSlotReaskT vStLoopReaskT incVerifyT outcVerifyT
  jointAttInnerT jointAttT StepsT ofoldMT blockStepT accTailT accRunT acceptT inDecPs outDecPs vDecFrameT
  vStepsT verifyT rlog_verifyT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TopT (publishT pTraceT pTraceT_eq tailContT tailDT topTailT topT)
open ZK60.Lib.SegmentRun.JPrivacy.B1DriveH (lrV2OC_colLeaf_len planeTreeOC_eq_tableTreeOC jointCommitOC_some
  shield_inc_consts shield_out_consts shield_blk_consts shield_joint_consts incStageT_ok_meta blockStageT_ok_meta
  outcStageT_ok_meta emitJInT_ok_pos emitBlockT_ok_pos emitJOutT_ok_pos honest_pTraceT runTraceT_steps)

/-! ## 1. Pure-reask combinators and total accepted-replay transfer -/

section Comb

variable {L : ℕ} {α β : Type}

theorem honest_obind0 (G : QB L → Dig) (t : TOC (QB L) Dig (Option α)) (k : α → TOC (QB L) Dig (Option β))
    (log : List (QB L)) (hr : rlog G t = []) (ht : Honest G t log)
    (hk : ∀ a, t.run G = some a → Honest G (k a) log) :
    Honest G (obind0 t k) log := by
  refine honest_bind0 G t _ log hr ht ?_
  cases h : t.run G with
  | none => trivial
  | some a => exact hk a h

theorem honest_ebind0 {ε : Type} (G : QB L → Dig) (t : TOC (QB L) Dig (Except ε α))
    (k : α → TOC (QB L) Dig (Except ε β)) (log : List (QB L)) (hr : rlog G t = []) (ht : Honest G t log)
    (hk : ∀ a, t.run G = .ok a → Honest G (k a) log) :
    Honest G (ebind0 t k) log := by
  refine honest_bind0 G t _ log hr ht ?_
  cases h : t.run G with
  | error e => trivial
  | ok a => exact hk a h

theorem honest_ebind0_ret_ok {ε : Type} (G : QB L → Dig) (k : α → TOC (QB L) Dig (Except ε β))
    (a : α) (log : List (QB L)) (h : Honest G (k a) log) :
    Honest G (ebind0 (ret (.ok a)) k) log :=
  honest_ebind0 G (ret (.ok a)) k log rfl trivial (fun _ ha => by cases Except.ok.inj ha; exact h)

theorem honest_qvBndT (G : QB L → Dig) (r : B1Verify.RdT L α) (f : α → B1Verify.RdT L β) (bs : List UInt8)
    (log : List (QB L)) (hr : rlog G (r bs) = []) (hH : Honest G (r bs) log)
    (hf : ∀ a rest, (r bs).run G = .ok (a, rest) → Honest G (f a rest) log) :
    Honest G (qvBndT r f bs) log := by
  refine honest_bind0 G (r bs) _ log hr hH ?_
  cases h : (r bs).run G with
  | error e => trivial
  | ok p => exact hf p.1 p.2 h

theorem honest_ofoldMT (G : QB L → Dig) (f : β → α → TOC (QB L) Dig (Option β))
    (hr : ∀ b a, rlog G (f b a) = []) (log : List (QB L)) (Inv : β → List α → Prop) :
    ∀ (l : List α) (b : β), Inv b l →
      (∀ b' a rest, Inv b' (a :: rest) →
        Honest G (f b' a) log ∧ ∀ b'', (f b' a).run G = some b'' → Inv b'' rest) →
      Honest G (ofoldMT f b l) log
  | [], _, _, _ => trivial
  | a :: rest, b, hinv, hstep => by
      obtain ⟨hfH, hfI⟩ := hstep b a rest hinv
      refine honest_obind0 G (f b a) _ log (hr b a) hfH fun b'' hb'' => ?_
      exact honest_ofoldMT G f hr log Inv rest b'' (hfI b'' hb'') hstep

theorem run_bind0 (G : QB L → Dig) (t : TOC (QB L) Dig α) (k : α → TOC (QB L) Dig β) :
    (bind0 t k).run G = (k (t.run G)).run G := by
  unfold bind0; rw [run_bindC]

theorem run_obind0 (G : QB L → Dig) (t : TOC (QB L) Dig (Option α)) (k : α → TOC (QB L) Dig (Option β)) :
    (obind0 t k).run G = match t.run G with | none => none | some a => (k a).run G := by
  unfold obind0; rw [run_bind0]; cases t.run G <;> rfl

theorem run_ebind0 {ε : Type} (G : QB L → Dig) (t : TOC (QB L) Dig (Except ε α))
    (k : α → TOC (QB L) Dig (Except ε β)) :
    (ebind0 t k).run G = match t.run G with | .error e => .error e | .ok a => (k a).run G := by
  unfold ebind0; rw [run_bind0]; cases t.run G <;> rfl

theorem run_qvBndT (G : QB L → Dig) (r : B1Verify.RdT L α) (f : α → B1Verify.RdT L β) (bs : List UInt8) :
    (qvBndT r f bs).run G = match (r bs).run G with | .error e => .error e | .ok (a, rest) => (f a rest).run G := by
  unfold qvBndT; rw [run_bind0]; cases (r bs).run G <;> rfl

/-- Monotonicity of `Honest` on any zero-fresh (`rlog = []`) twin, e.g. `reaskOnly` or `reaskL` with `rlog = []`. -/
theorem honest_mono_noFresh {Q D γ : Type} [Inhabited Q] (H : Q → D) :
    ∀ (t : TOC Q D γ) (log₁ log₂ : List Q), rlog H t = [] → Honest H t log₁ → log₁ <+: log₂ → Honest H t log₂
  | .ret _, _, _, _, _, _ => trivial
  | .fresh _ _, _, _, hr, _, _ => by cases hr
  | .again p q k, log₁, log₂, hr, ⟨hp, hq, hH⟩, hpre => by
      refine ⟨lt_of_lt_of_le hp hpre.length_le, ?_, honest_mono_noFresh H (k (H q)) log₁ log₂ hr hH hpre⟩
      obtain ⟨u, rfl⟩ := hpre
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD, hq]

/-- Transfer `Honest` from `reaskL` to `reaskOnly` whenever `ps` covers every query asked by `A`. -/
theorem honest_transfer {Q D γ : Type} [Inhabited Q] (H : Q → D) :
    ∀ (ps : List ℕ) (A : OC Q D γ) (log : List Q),
      (OC.queries H A).length ≤ ps.length → Honest H (reaskL ps A) log → Honest H (reaskOnly ps A) log
  | _, .ret _, _, _, _ => trivial
  | [], .ask q k, _, hlen, _ => by simp [OC.queries_ask] at hlen
  | p :: ps, .ask q k, log, hlen, hH => by
      refine ⟨hH.1, hH.2.1, honest_transfer H ps (k (H q)) log ?_ hH.2.2⟩
      rw [OC.queries_ask, List.length_cons, List.length_cons] at hlen
      omega

/-- Converse: `rlog H (reaskL ps A) = []` forces `(OC.queries H A).length ≤ ps.length`. -/
theorem queries_le_of_rlog_reaskL_nil {Q D γ : Type} (H : Q → D) :
    ∀ (ps : List ℕ) (A : OC Q D γ), rlog H (reaskL ps A) = [] → (OC.queries H A).length ≤ ps.length
  | _, .ret _, _ => Nat.zero_le _
  | [], .ask _ _, hr => by cases hr
  | p :: ps, .ask q k, hr => by
      rw [OC.queries_ask, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (queries_le_of_rlog_reaskL_nil H ps (k (H q)) hr)

/-- `honest_reaskOnly` on a contiguous fresh block recorded in `log` at `[off, off + m)`. -/
theorem honest_reaskOnly_block {Q D γ : Type} [Inhabited Q] (H : Q → D) (A : OC Q D γ) (off n : ℕ) (log : List Q)
    (hlen : (OC.queries H A).length ≤ n)
    (hseg : ∀ i < (OC.queries H A).length, log[off + i]? = (OC.queries H A)[i]?) :
    Honest H (reaskOnly ((List.range n).map (off + ·)) A) log := by
  refine honest_reaskOnly H _ A log ?_ (by rw [List.length_map, List.length_range]; exact hlen)
  intro i hi hiA
  have hin : i < n := by rw [List.length_map, List.length_range] at hi; exact hi
  have hget := hseg i hiA
  rw [List.getElem?_eq_getElem hiA] at hget
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨(List.getElem?_eq_some_iff.mp hget).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget, List.getElem?_eq_getElem hiA]

/-! ### Accepted-replay transfer for block and stage slot loops -/

theorem vFirst_bounded (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    (vFirst (L := L) P s hist sp acc t).Bounded (jcSlotB P s) := by
  have hb : (vFirst (L := L) P s hist sp acc t).Bounded (P.draws s + (1 + (1 + (1 +
      (2 * ((slotShape P s).1 + (slotShape P s).2.1) + 0))))) :=
    OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) dr.2 _ _) fun t2 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq =>
          OC.Bounded.bind (jcAbOC_bounded (L := L) sq.2 _ _) fun t4 =>
            OC.Bounded.bind (jcScVerifyOC_bounded (L := L) _ _ _ sp.rounds t4) fun sv =>
              (trivial : OC.Bounded (OC.ret (dr, sq, sv) : OC (QB L) Dig _) 0)
  refine hb.mono ?_
  unfold jcSlotB
  omega

theorem spine_reask_noFresh (G : QB L → Dig) (P : BlockParams) (s : ℕ) (hist : Hist)
    (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) :
    rlog G (reaskL ((List.range (jcSlotB P s)).map (i.1 + ·)) (vFirst P s hist sp acc t)) = [] := by
  apply rlog_reaskL_of_le
  simpa using OC.length_queries_le G _ _ (vFirst_bounded (L := L) P s hist sp acc t)

theorem term_reask_noFresh (G : QB L → Dig) (t : Tr) (msg : List UInt8) (i : ℕ) :
    rlog G (reaskL [i] (jcAbOC t labPbTerm msg)) = [] := by
  apply rlog_reaskL_of_le
  exact OC.length_queries_le G _ _ (jcAbOC_bounded (L := L) t labPbTerm msg)

theorem slot_exOk_of_accept (G : QB L → Dig) (P : BlockParams) (k s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vSlotT P k s hist sp acc t i c).run G = .ok y) :
    exOk ((vFirst P s hist sp acc t).run G).2.2.1 = true := by
  unfold vSlotT at h
  rw [run_bindC, run_reaskL, run_bindC, run_tagIf, b1sl_run_ret] at h
  exact (B1Slot.jcJSlotStepX_ok _ _ _ _ _ _ _ _ _ _ y h).2

theorem slot_noFresh_of_accept (G : QB L → Dig) (P : BlockParams) (k s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vSlotT P k s hist sp acc t i c).run G = .ok y) :
    rlog G (vSlotT P k s hist sp acc t i c) = [] := by
  have hs := slot_exOk_of_accept G P k s hist sp acc t i c y h
  unfold vSlotT
  rw [rlog_bindC, spine_reask_noFresh, run_reaskL, List.nil_append]
  rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
  unfold tagIf
  rw [hs]
  exact term_reask_noFresh G _ _ _

theorem slot_replay_run (G : QB L → Dig) (P : BlockParams) (k s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ) :
    (vSlotReaskT P k s hist sp acc t i).run G = (vSlotT P k s hist sp acc t i c).run G := by
  rw [← toOC_run, toOC_vSlotReaskT, ← toOC_vSlotT P k s hist sp acc t i c, toOC_run]

theorem slot_replay_honest_of_accept (G : QB L → Dig) (P : BlockParams) (k s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (log : List (QB L)) (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (hH : Honest G (vSlotT P k s hist sp acc t i c) log)
    (h : (vSlotT P k s hist sp acc t i c).run G = .ok y) :
    Honest G (vSlotReaskT P k s hist sp acc t i) log := by
  have hs := slot_exOk_of_accept G P k s hist sp acc t i c y h
  unfold vSlotT at hH
  rw [honest_bindC, run_reaskL, spine_reask_noFresh, List.append_nil] at hH
  have ht := hH.2
  unfold tagIf at ht
  rw [hs, honest_bindC] at ht
  unfold vSlotReaskT bind0
  rw [honest_bindC, rlog_reaskOnly, run_reaskOnly, List.append_nil]
  refine ⟨honest_transfer G _ _ _ ?_ hH.1, ?_⟩
  · simpa using OC.length_queries_le G _ _ (vFirst_bounded (L := L) P s hist sp acc t)
  · rw [honest_bindC]
    refine ⟨honest_transfer G _ _ _ ?_ ht.1, trivial⟩
    exact OC.length_queries_le G _ _ (jcAbOC_bounded (L := L) _ _ _)

theorem loop_replay_honest_of_accept (G : QB L → Dig) (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc)
      (ios : List (Lane × TermClaim)) (t : Tr) (is : List SlotI) (c : ℕ) (log : List (QB L))
      (y : List SlotRec × Acc × List (Lane × TermClaim) × Tr),
      Honest G (vLoopT P k b g a recs s sps acc ios t is c) log →
      (vLoopT P k b g a recs s sps acc ios t is c).run G = .ok y →
      Honest G (vLoopReaskT P k b g a recs s sps acc ios t is) log
  | _, _, [], _, _, _, _, _, _, _, _, _ => trivial
  | recs, s, sp :: rest, acc, ios, t, is, c, log, y, hH, h => by
      rw [vLoopT, honest_bindC] at hH
      rw [vLoopT, run_bindC] at h
      cases hx : (vSlotT P k s (histOf b g a recs) sp acc t (is.headD (0, 0)) c).run G with
      | error e => rw [hx] at h; cases h
      | ok r =>
          have hSlot := hH.1
          have hR := slot_noFresh_of_accept G P k s (histOf b g a recs) sp acc t (is.headD (0, 0)) c r hx
          rw [hx, hR, List.append_nil, Nat.add_zero] at hH
          rw [hx, hR, Nat.add_zero] at h
          have ih := loop_replay_honest_of_accept G P k b g a (recs ++ [r.1]) (s + 1) rest r.2.1
            (ios ++ r.2.2.1) r.2.2.2 is.tail c log y hH.2 h
          rw [vLoopReaskT, ebind0, bind0, honest_bindC, rlog_vSlotReaskT, List.append_nil]
          refine ⟨slot_replay_honest_of_accept G P k s _ sp acc t (is.headD (0, 0)) c log r hSlot hx, ?_⟩
          rw [slot_replay_run G P k s _ sp acc t (is.headD (0, 0)) c, hx]
          exact ih

theorem stage_slot_exOk_of_accept (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vStSlotT P sel s hist sp acc t i c).run G = .ok y) :
    exOk ((vFirst P s hist sp acc t).run G).2.2.1 = true := by
  unfold vStSlotT at h
  rw [run_bindC, run_reaskL, run_bindC, run_tagIf, b1sl_run_ret] at h
  exact (jcJStSlotStepX_ok _ _ _ _ _ _ _ _ _ _ y h).2

theorem stage_slot_noFresh_of_accept (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vStSlotT P sel s hist sp acc t i c).run G = .ok y) :
    rlog G (vStSlotT P sel s hist sp acc t i c) = [] := by
  have hs := stage_slot_exOk_of_accept G P sel s hist sp acc t i c y h
  unfold vStSlotT
  rw [rlog_bindC, spine_reask_noFresh, run_reaskL, List.nil_append]
  rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
  unfold tagIf
  rw [hs]
  exact term_reask_noFresh G _ _ _

theorem stage_slot_replay_run (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ) :
    (vStSlotReaskT P sel s hist sp acc t i).run G = (vStSlotT P sel s hist sp acc t i c).run G := by
  rw [← toOC_run, toOC_vStSlotReaskT, ← toOC_vStSlotT P sel s hist sp acc t i c, toOC_run]

theorem stage_slot_replay_honest_of_accept (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ)
    (log : List (QB L)) (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (hH : Honest G (vStSlotT P sel s hist sp acc t i c) log)
    (h : (vStSlotT P sel s hist sp acc t i c).run G = .ok y) :
    Honest G (vStSlotReaskT P sel s hist sp acc t i) log := by
  have hs := stage_slot_exOk_of_accept G P sel s hist sp acc t i c y h
  unfold vStSlotT at hH
  rw [honest_bindC, run_reaskL, spine_reask_noFresh, List.append_nil] at hH
  have ht := hH.2
  unfold tagIf at ht
  rw [hs, honest_bindC] at ht
  unfold vStSlotReaskT bind0
  rw [honest_bindC, rlog_reaskOnly, run_reaskOnly, List.append_nil]
  refine ⟨honest_transfer G _ _ _ ?_ hH.1, ?_⟩
  · simpa using OC.length_queries_le G _ _ (vFirst_bounded (L := L) P s hist sp acc t)
  · rw [honest_bindC]
    refine ⟨honest_transfer G _ _ _ ?_ ht.1, trivial⟩
    exact OC.length_queries_le G _ _ (jcAbOC_bounded (L := L) _ _ _)

theorem stage_loop_replay_honest_of_accept (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ)
    (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc)
      (ios : List (Lane × TermClaim)) (t : Tr) (is : List SlotI) (c : ℕ) (log : List (QB L))
      (y : List SlotRec × Acc × List (Lane × TermClaim) × Tr),
      Honest G (vStLoopT P elog selOf b g a recs s sps acc ios t is c) log →
      (vStLoopT P elog selOf b g a recs s sps acc ios t is c).run G = .ok y →
      Honest G (vStLoopReaskT P elog selOf b g a recs s sps acc ios t is) log
  | _, _, [], _, _, _, _, _, _, _, _, _ => trivial
  | recs, s, sp :: rest, acc, ios, t, is, c, log, y, hH, h => by
      rw [vStLoopT, honest_bindC] at hH
      rw [vStLoopT, run_bindC] at h
      cases hx : (vStSlotT (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t (is.headD (0, 0)) c).run G with
      | error e => rw [hx] at h; cases h
      | ok r =>
          have hSlot := hH.1
          have hR := stage_slot_noFresh_of_accept G (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t
            (is.headD (0, 0)) c r hx
          rw [hx, hR, List.append_nil, Nat.add_zero] at hH
          rw [hx, hR, Nat.add_zero] at h
          have ih := stage_loop_replay_honest_of_accept G P elog selOf b g a (recs ++ [r.1]) (s + 1) rest r.2.1
            (ios ++ r.2.2.1) r.2.2.2 is.tail c log y hH.2 h
          rw [vStLoopReaskT, ebind0, bind0, honest_bindC, rlog_vStSlotReaskT, List.append_nil]
          refine ⟨stage_slot_replay_honest_of_accept G (atLog P (elog s)) (selOf s) s _ sp acc t (is.headD (0, 0))
            c log r hSlot hx, ?_⟩
          rw [stage_slot_replay_run G (atLog P (elog s)) (selOf s) s _ sp acc t (is.headD (0, 0)) c, hx]
          exact ih

/-! ### Query-length bounds for `maskVerifyOC` and `pcsVerifyOC` column loops -/

theorem mColsOC_queries_le {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (T : Table)
    (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) (cL : ℕ)
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (off : ℕ) (lv : List (Array Dig)) :
    ∀ (cs : List OCol) (wjs : List ℕ),
      (∀ x ∈ cs, x.1 < 2 ^ 12 ∧ x.2.1 = T.cols x.1 ∧ x.2.2.1 = T.salts x.1) →
      (OC.queries G (mColsOC lo tag ω512 ω4096 root S ws q prox rs cs wjs)).length ≤ (mColsPs cL off lv cs).length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | (j, col, salt, path) :: cs, wj :: wjs, hok => by
      obtain ⟨hj, hcol, hsalt⟩ := hok (j, col, salt, path) List.mem_cons_self
      dsimp only at hj hcol hsalt
      rw [mColsOC]
      by_cases g1 : j ≠ wj
      · rw [ite_eq_left g1]; exact Nat.zero_le _
      rw [ite_eq_right g1]
      by_cases g2 : col.length ≠ 2 * S + 4
      · rw [ite_eq_left g2]; exact Nat.zero_le _
      rw [ite_eq_right g2]
      by_cases g3 : path.length ≠ 12
      · rw [ite_eq_left g3]; exact Nat.zero_le _
      rw [ite_eq_right g3]
      have hpl : path.length = 12 := Classical.not_not.mp g3
      rw [mColsPs, List.map_cons, List.flatten_cons, List.length_append, List.length_append]
      rw [OC.queries_bind, List.length_append, hcol, hsalt, hc j hj]
      rw [OC.queries_bind, List.length_append, foldPath_queries_length G tag h64, hpl]
      have h1 : (leafPs cL off j).length = cL := by simp only [leafPs, List.length_map, List.length_range]
      have h2 : (pathPs cL (2 ^ 12) off j lv 0 12).length = 12 := by simp only [pathPs, List.length_map, List.length_range]
      rw [h1, h2]
      have ih := mColsOC_queries_le lo G tag T ω512 ω4096 root S ws q prox rs cL hc h64 off lv cs wjs
        (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      unfold mColsPs at ih
      split_ifs <;> (try simp only [queries_ret, List.length_nil]) <;> omega

theorem colsCheckOC_queries_le {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (depth : ℕ)
    (T : Table) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (cL : ℕ)
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (off : ℕ) (lv : List (Array Dig)) :
    ∀ (cs : List OCol) (wjs : List ℕ),
      (∀ x ∈ cs, PcsColOk depth T lv x) →
      (OC.queries G (colsCheckOC lo tag root rows rhos evAt cs wjs)).length ≤
        (pcsColsPs cL depth off lv cs).length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | (j, col, salt, path) :: cs, wj :: wjs, hok => by
      obtain ⟨hj, hcol, hsalt, hpl, _⟩ := hok (j, col, salt, path) List.mem_cons_self
      dsimp only at hj hcol hsalt hpl
      rw [colsCheckOC]
      by_cases g1 : j ≠ wj
      · rw [ite_eq_left g1]; exact Nat.zero_le _
      rw [ite_eq_right g1]
      by_cases g2 : col.length ≠ rows
      · rw [ite_eq_left g2]; exact Nat.zero_le _
      rw [ite_eq_right g2]
      rw [pcsColsPs, List.map_cons, List.flatten_cons, List.length_append, List.length_append]
      rw [OC.queries_bind, List.length_append, hcol, hsalt, hc j hj]
      rw [OC.queries_bind, List.length_append, foldPath_queries_length G tag h64, hpl]
      have h1 : (leafPs cL off j).length = cL := by simp only [leafPs, List.length_map, List.length_range]
      have h2 : (pathPs cL (2 ^ depth) off j lv 0 depth).length = depth := by
        simp only [pathPs, List.length_map, List.length_range]
      rw [h1, h2]
      have ih := colsCheckOC_queries_le lo G tag depth T root rows rhos evAt cL hc h64 off lv cs wjs
        (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      unfold pcsColsPs at ih
      split_ifs
      · simp only [queries_ret, List.length_nil]; omega
      · cases firstBad (T.cols j) 0 rhos (evAt j) <;> dsimp only <;>
          (try simp only [queries_ret, List.length_nil]) <;> omega

end Comb

/-! ## 2. Unconditional wire decoder round-trip (no canonicality premise) and decoder honesty -/

section WireDec

theorem rdFp_of_enc_ok (x y : Fp) (rest rest' : List UInt8)
    (h : rdFp (x.toBytes ++ rest) = .ok (y, rest')) : y = x ∧ rest' = rest := by
  obtain ⟨hb, _⟩ := Block.rdFp_ok h
  have hlen : x.toBytes.length = y.toBytes.length := by simp only [Fp.toBytes, le64_length]
  obtain ⟨h1, h2⟩ := List.append_inj hb hlen
  have hv : x.v = y.v := by
    have := congrArg ofLE64 h1
    simpa only [Fp.toBytes, ofLE64_le64] using this
  exact ⟨by cases x; cases y; cases hv; rfl, h2.symm⟩

theorem rdFp2_of_enc_ok (x y : Fp2) (rest rest' : List UInt8)
    (h : rdFp2 (x.toBytes ++ rest) = .ok (y, rest')) : y = x ∧ rest' = rest := by
  unfold rdFp2 at h
  rw [Fp2.toBytes, List.append_assoc] at h
  obtain ⟨a, m1, h1, h2⟩ := Block.Rd.bnd_ok h
  obtain ⟨rfl, rfl⟩ := rdFp_of_enc_ok x.c0 a _ m1 h1
  obtain ⟨b, m2, h3, h4⟩ := Block.Rd.bnd_ok h2
  obtain ⟨rfl, rfl⟩ := rdFp_of_enc_ok x.c1 b _ m2 h3
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h4
  exact ⟨by cases x; rfl, rfl⟩

theorem rdDig_of_enc_ok (x y : Dig) (rest rest' : List UInt8)
    (h : rdDig (x.toList ++ rest) = .ok (y, rest')) : y = x ∧ rest' = rest := by
  rw [Block.rdDig_enc x rest] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨h1.symm, h2.symm⟩

theorem rdMany_of_enc_ok {α : Type} (r : Rd α) (enc : α → List UInt8)
    (hr : ∀ x y rest rest', r (enc x ++ rest) = .ok (y, rest') → y = x ∧ rest' = rest) :
    ∀ (xs ys : List α) (rest rest' : List UInt8),
      rdMany r xs.length (xs.flatMap enc ++ rest) = .ok (ys, rest') → ys = xs ∧ rest' = rest
  | [], ys, rest, rest', h => by
      obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h
      exact ⟨rfl, rfl⟩
  | x :: xs, ys, rest, rest', h => by
      rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany] at h
      obtain ⟨a, m1, h1, h2⟩ := Block.Rd.bnd_ok h
      obtain ⟨rfl, rfl⟩ := hr x a _ m1 h1
      obtain ⟨as', m2, h3, h4⟩ := Block.Rd.bnd_ok h2
      obtain ⟨rfl, rfl⟩ := rdMany_of_enc_ok r enc hr xs as' rest m2 h3
      obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h4
      exact ⟨rfl, rfl⟩

theorem rdManyFp2_of_enc_ok (k : ℕ) (xs ys : List Fp2) (rest rest' : List UInt8) (hlen : xs.length = k)
    (h : rdMany rdFp2 k (encFp2s xs ++ rest) = .ok (ys, rest')) : ys = xs ∧ rest' = rest := by
  subst hlen
  exact rdMany_of_enc_ok rdFp2 Fp2.toBytes rdFp2_of_enc_ok xs ys rest rest' h

theorem rdColumn_of_enc_ok (rows bound path : ℕ) (c c' : Block.Column) (rest rest' : List UInt8)
    (hj : c.j < 2 ^ 64) (hrows : c.col.length = rows) (hpath : c.path.length = path)
    (h : rdColumn rows bound path (encColumn c ++ rest) = .ok (c', rest')) : c' = c ∧ rest' = rest := by
  unfold rdColumn encColumn at h
  simp only [List.append_assoc] at h
  rw [Block.Rd.bnd_of_ok (Block.rdU64_enc (UInt64.ofNat c.j) _)] at h
  obtain ⟨_, m1, hg, h2⟩ := Block.Rd.bnd_ok h
  obtain ⟨_, rfl⟩ := Block.Rd.guard_ok hg
  obtain ⟨col', m2, hc, h3⟩ := Block.Rd.bnd_ok h2
  obtain ⟨rfl, rfl⟩ := rdMany_of_enc_ok rdFp Fp.toBytes rdFp_of_enc_ok c.col col' _ m2 (hrows ▸ hc)
  obtain ⟨salt', m3, hs, h4⟩ := Block.Rd.bnd_ok h3
  obtain ⟨rfl, rfl⟩ := rdDig_of_enc_ok c.salt salt' _ m3 hs
  obtain ⟨p', m4, hp, h5⟩ := Block.Rd.bnd_ok h4
  obtain ⟨rfl, rfl⟩ := rdMany_of_enc_ok rdDig (fun d : Dig => d.toList) rdDig_of_enc_ok c.path p' rest m4 (hpath ▸ hp)
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h5
  have hjv : (UInt64.ofNat c.j).toNat = c.j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj]
  rw [hjv]
  exact ⟨by cases c; rfl, rfl⟩

theorem rdHiding_of_enc_ok (d : Dim) (groups rows : ℕ) (o o' : Block.OpeningZk) (rest rest' : List UInt8)
    (hs : HidingShape d groups rows o) (henc : d.encCols ≤ 2 ^ 64)
    (h : rdHiding d groups rows (encHiding o ++ rest) = .ok (o', rest')) : o' = o ∧ rest' = rest := by
  unfold rdHiding encHiding at h
  simp only [List.append_assoc] at h
  obtain ⟨gv', m1, h1, h2⟩ := Block.Rd.bnd_ok h
  have hgv : gv' = o.groupVecs ∧ m1 = encFp2s o.proxVec ++ (o.columns.flatMap encColumn ++ rest) := by
    have haux : ∀ (vs vs' : List (List Fp2)) (r r' : List UInt8),
        (∀ v ∈ vs, v.length = d.vec) →
        rdMany (rdMany rdFp2 d.vec) vs.length (vs.flatMap encFp2s ++ r) = .ok (vs', r') → vs' = vs ∧ r' = r := by
      intro vs
      induction vs with
      | nil =>
          intro vs' r r' _ h0
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h0; exact ⟨rfl, rfl⟩
      | cons v vs ih =>
          intro vs' r r' hv h0
          rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany] at h0
          obtain ⟨a, ma, ha, hb⟩ := Block.Rd.bnd_ok h0
          obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok d.vec v a _ ma (hv v List.mem_cons_self) ha
          obtain ⟨b, mb, hc, hd⟩ := Block.Rd.bnd_ok hb
          obtain ⟨rfl, rfl⟩ := ih b r mb (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hc
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok hd
          exact ⟨rfl, rfl⟩
    exact haux o.groupVecs gv' _ m1 hs.2.1 (hs.1 ▸ h1)
  obtain ⟨rfl, rfl⟩ := hgv
  obtain ⟨pv', m2, h3, h4⟩ := Block.Rd.bnd_ok h2
  obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok d.vec o.proxVec pv' _ m2 hs.2.2.1 h3
  obtain ⟨cs', m3, h5, h6⟩ := Block.Rd.bnd_ok h4
  have hcs : cs' = o.columns ∧ m3 = rest := by
    have haux : ∀ (cs cs' : List Block.Column) (r r' : List UInt8),
        (∀ c ∈ cs, c.j < d.encCols ∧ c.col.length = rows ∧ c.path.length = d.path) →
        rdMany (rdColumn rows d.encCols d.path) cs.length (cs.flatMap encColumn ++ r) = .ok (cs', r') →
        cs' = cs ∧ r' = r := by
      intro cs
      induction cs with
      | nil =>
          intro cs' r r' _ h0
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h0; exact ⟨rfl, rfl⟩
      | cons c cs ih =>
          intro cs' r r' hc h0
          rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany] at h0
          obtain ⟨a, ma, ha, hb⟩ := Block.Rd.bnd_ok h0
          have hc0 := hc c List.mem_cons_self
          obtain ⟨rfl, rfl⟩ := rdColumn_of_enc_ok rows d.encCols d.path c a _ ma (by omega) hc0.2.1 hc0.2.2 ha
          obtain ⟨b, mb, hcc, hd⟩ := Block.Rd.bnd_ok hb
          obtain ⟨rfl, rfl⟩ := ih b r mb (fun w hw => hc w (List.mem_cons_of_mem _ hw)) hcc
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok hd
          exact ⟨rfl, rfl⟩
    exact haux o.columns cs' rest m3 hs.2.2.2.2 (hs.2.2.2.1 ▸ h5)
  obtain ⟨rfl, rfl⟩ := hcs
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h6
  exact ⟨by cases o; rfl, rfl⟩

theorem rdSlot_of_enc_ok (s : (ℕ × ℕ × ℕ) × ℕ) (p p' : SlotProof) (rest rest' : List UInt8)
    (hrl : p.rounds.length = s.1.1 + s.1.2.1) (hr : ∀ r ∈ p.rounds, r.length = s.1.2.2 + 1)
    (ht : p.terms.length = s.2)
    (h : rdSlot s (encSlot p ++ rest) = .ok (p', rest')) : p' = p ∧ rest' = rest := by
  unfold rdSlot encSlot at h
  simp only [List.append_assoc] at h
  obtain ⟨sc', m1, h1, h2⟩ := Block.Rd.bnd_ok h
  obtain ⟨rfl, rfl⟩ := rdFp2_of_enc_ok p.scalar sc' _ m1 h1
  obtain ⟨rs', m2, h3, h4⟩ := Block.Rd.bnd_ok h2
  have hrs : rs' = p.rounds ∧ m2 = encFp2s p.terms ++ rest := by
    have haux : ∀ (vs vs' : List (List Fp2)) (r r' : List UInt8),
        (∀ v ∈ vs, v.length = s.1.2.2 + 1) →
        rdMany (rdMany rdFp2 (s.1.2.2 + 1)) vs.length (vs.flatMap encFp2s ++ r) = .ok (vs', r') →
        vs' = vs ∧ r' = r := by
      intro vs
      induction vs with
      | nil =>
          intro vs' r r' _ h0
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h0; exact ⟨rfl, rfl⟩
      | cons v vs ih =>
          intro vs' r r' hv h0
          rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany] at h0
          obtain ⟨a, ma, ha, hb⟩ := Block.Rd.bnd_ok h0
          obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok (s.1.2.2 + 1) v a _ ma (hv v List.mem_cons_self) ha
          obtain ⟨b, mb, hc, hd⟩ := Block.Rd.bnd_ok hb
          obtain ⟨rfl, rfl⟩ := ih b r mb (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hc
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok hd
          exact ⟨rfl, rfl⟩
    exact haux p.rounds rs' _ m2 hr (hrl ▸ h3)
  obtain ⟨rfl, rfl⟩ := hrs
  obtain ⟨ts', m3, h5, h6⟩ := Block.Rd.bnd_ok h4
  obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok s.2 p.terms ts' rest m3 ht h5
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h6
  exact ⟨by cases p; rfl, rfl⟩

theorem rdSlots_of_enc_ok
    (specs : List ((ℕ × ℕ × ℕ) × ℕ)) (ps ps' : List SlotProof) (rest rest' : List UInt8)
    (hlen : ps.length = specs.length)
    (hsh : ∀ (i : ℕ) (p : SlotProof) (s : (ℕ × ℕ × ℕ) × ℕ), ps[i]? = some p → specs[i]? = some s →
      p.rounds.length = s.1.1 + s.1.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.1.2.2 + 1) ∧ p.terms.length = s.2)
    (h : rdSlots specs (ps.flatMap encSlot ++ rest) = .ok (ps', rest')) : ps' = ps ∧ rest' = rest := by
  induction specs generalizing ps ps' rest rest' with
  | nil =>
      cases ps with
      | nil =>
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h; exact ⟨rfl, rfl⟩
      | cons _ _ => cases hlen
  | cons s specs ih =>
      cases ps with
      | nil => cases hlen
      | cons p ps =>
          rw [List.flatMap_cons, List.append_assoc, rdSlots] at h
          obtain ⟨p1, m1, h1, h2⟩ := Block.Rd.bnd_ok h
          have h0 := hsh 0 p s rfl rfl
          obtain ⟨rfl, rfl⟩ := rdSlot_of_enc_ok s p p1 _ m1 h0.1 h0.2.1 h0.2.2 h1
          obtain ⟨ps1, m2, h3, h4⟩ := Block.Rd.bnd_ok h2
          obtain ⟨rfl, rfl⟩ := ih ps ps1 rest m2 (Nat.succ.inj hlen)
            (fun i q t hq ht => hsh (i + 1) q t hq ht) h3
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h4
          exact ⟨rfl, rfl⟩

theorem rdMask_of_enc_ok (g : Geom) (m m' : Block.MaskOpening) (rest rest' : List UInt8)
    (hq : m.q.length = g.maskVec) (hp : m.prox.length = g.maskVec) (hc : m.columns.length = g.maskChecks)
    (hcols : ∀ c ∈ m.columns, c.j < g.maskDom ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath)
    (hdom : g.maskDom ≤ 2 ^ 64)
    (h : rdMask g (encMask m ++ rest) = .ok (m', rest')) : m' = m ∧ rest' = rest := by
  unfold rdMask encMask at h
  simp only [List.append_assoc] at h
  obtain ⟨q', m1, h1, h2⟩ := Block.Rd.bnd_ok h
  obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok g.maskVec m.q q' _ m1 hq h1
  obtain ⟨p', m2, h3, h4⟩ := Block.Rd.bnd_ok h2
  obtain ⟨rfl, rfl⟩ := rdManyFp2_of_enc_ok g.maskVec m.prox p' _ m2 hp h3
  obtain ⟨cs', m3, h5, h6⟩ := Block.Rd.bnd_ok h4
  have hcs : cs' = m.columns ∧ m3 = rest := by
    have haux : ∀ (cs cs' : List Block.Column) (r r' : List UInt8),
        (∀ c ∈ cs, c.j < g.maskDom ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath) →
        rdMany (rdColumn g.mRows g.maskDom g.maskPath) cs.length (cs.flatMap encColumn ++ r) = .ok (cs', r') →
        cs' = cs ∧ r' = r := by
      intro cs
      induction cs with
      | nil =>
          intro cs' r r' _ h0
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h0; exact ⟨rfl, rfl⟩
      | cons c cs ih =>
          intro cs' r r' hcs0 h0
          rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany] at h0
          obtain ⟨a, ma, ha, hb⟩ := Block.Rd.bnd_ok h0
          have hc0 := hcs0 c List.mem_cons_self
          obtain ⟨rfl, rfl⟩ := rdColumn_of_enc_ok g.mRows g.maskDom g.maskPath c a _ ma (by omega) hc0.2.1 hc0.2.2 ha
          obtain ⟨b, mb, hcc, hd⟩ := Block.Rd.bnd_ok hb
          obtain ⟨rfl, rfl⟩ := ih b r mb (fun w hw => hcs0 w (List.mem_cons_of_mem _ hw)) hcc
          obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok hd
          exact ⟨rfl, rfl⟩
    exact haux m.columns cs' rest m3 hcols (hc ▸ h5)
  obtain ⟨rfl, rfl⟩ := hcs
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h6
  exact ⟨by cases m; rfl, rfl⟩

theorem rdCore_of_enc_ok (g : Geom) (c c' : Core) (rest rest' : List UInt8)
    (hgt : g.slots.length = g.terms.length) (hdom : g.maskDom ≤ 2 ^ 64) (henc : g.blk.encCols ≤ 2 ^ 64)
    (hsh : CoreShape g c)
    (h : rdCore g (encCore c ++ rest) = .ok (c', rest')) : c' = c ∧ rest' = rest := by
  unfold rdCore encCore at h
  simp only [List.append_assoc] at h
  obtain ⟨a', m1, h1, h2⟩ := Block.Rd.bnd_ok h
  obtain ⟨rfl, rfl⟩ := rdDig_of_enc_ok c.aRoot a' _ m1 h1
  obtain ⟨h', m2, h3, h4⟩ := Block.Rd.bnd_ok h2
  obtain ⟨rfl, rfl⟩ := rdDig_of_enc_ok c.hRoot h' _ m2 h3
  obtain ⟨m', m3, h5, h6⟩ := Block.Rd.bnd_ok h4
  obtain ⟨rfl, rfl⟩ := rdDig_of_enc_ok c.maskRoot m' _ m3 h5
  obtain ⟨sl', m4, h7, h8⟩ := Block.Rd.bnd_ok h6
  have hsl_len : c.slots.length = (g.slots.zip g.terms).length := by
    rw [List.length_zip, ← hgt, min_self]; exact hsh.1
  have hsl_sh : ∀ (i : ℕ) (p : SlotProof) (s : (ℕ × ℕ × ℕ) × ℕ),
      c.slots[i]? = some p → (g.slots.zip g.terms)[i]? = some s →
      p.rounds.length = s.1.1 + s.1.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.1.2.2 + 1) ∧ p.terms.length = s.2 := by
    intro i p s hp hs
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hs
    exact hsh.2.1 i p s.1 s.2 hp h1 h2
  obtain ⟨rfl, rfl⟩ := rdSlots_of_enc_ok (g.slots.zip g.terms) c.slots sl' _ m4 hsl_len hsl_sh h7
  obtain ⟨mo', m5, h9, h10⟩ := Block.Rd.bnd_ok h8
  obtain ⟨rfl, rfl⟩ := rdMask_of_enc_ok g c.maskOpen mo' _ m5 hsh.2.2.1 hsh.2.2.2.1 hsh.2.2.2.2.1
    hsh.2.2.2.2.2.1 hdom h9
  have hHA : HidingShape g.blk g.aGroups g.aRows c.aOpen := by
    have h0 := hsh.2.2.2.2.2.2.1 c.aOpen (by simp)
    exact ⟨hsh.2.2.2.2.2.2.2.1, h0.2.1, h0.1, h0.2.2.1, fun col hc =>
      ⟨(h0.2.2.2 col hc).1, hsh.2.2.2.2.2.2.2.2.2.1 col hc, (h0.2.2.2 col hc).2⟩⟩
  have hHH : HidingShape g.blk g.hGroups g.hRows c.hOpen := by
    have h0 := hsh.2.2.2.2.2.2.1 c.hOpen (by simp)
    exact ⟨hsh.2.2.2.2.2.2.2.2.1, h0.2.1, h0.1, h0.2.2.1, fun col hc =>
      ⟨(h0.2.2.2 col hc).1, hsh.2.2.2.2.2.2.2.2.2.2 col hc, (h0.2.2.2 col hc).2⟩⟩
  obtain ⟨ao', m6, h11, h12⟩ := Block.Rd.bnd_ok h10
  obtain ⟨rfl, rfl⟩ := rdHiding_of_enc_ok g.blk g.aGroups g.aRows c.aOpen ao' _ m6 hHA henc h11
  obtain ⟨ho', m7, h13, h14⟩ := Block.Rd.bnd_ok h12
  obtain ⟨rfl, rfl⟩ := rdHiding_of_enc_ok g.blk g.hGroups g.hRows c.hOpen ho' rest m7 hHH henc h13
  obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h14
  exact ⟨by cases c; rfl, rfl⟩

theorem rdCloses_of_enc_ok :
    ∀ (cs : List (Dim × ℕ × ℕ)) (os os' : List Block.OpeningZk) (rest rest' : List UInt8),
      List.Forall₂ (fun c o => HidingShape c.1 c.2.1 c.2.2 o ∧ c.1.encCols ≤ 2 ^ 64) cs os →
      rdCloses cs (os.flatMap encHiding ++ rest) = .ok (os', rest') → os' = os ∧ rest' = rest
  | [], [], os', rest, rest', _, h => by
      obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h; exact ⟨rfl, rfl⟩
  | c :: cs, o :: os, os', rest, rest', .cons ⟨hsh, henc⟩ hrest, h => by
      rw [List.flatMap_cons, List.append_assoc, rdCloses] at h
      obtain ⟨o1, m1, h1, h2⟩ := Block.Rd.bnd_ok h
      obtain ⟨rfl, rfl⟩ := rdHiding_of_enc_ok c.1 c.2.1 c.2.2 o o1 _ m1 hsh henc h1
      obtain ⟨os1, m2, h3, h4⟩ := Block.Rd.bnd_ok h2
      obtain ⟨rfl, rfl⟩ := rdCloses_of_enc_ok cs os os1 rest m2 hrest h3
      obtain ⟨rfl, rfl⟩ := Block.Rd.ret_ok h4
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h

/-- **Unconditional stage-decoder round-trip**: if `decodeStage` accepts `encStage g binding start sg endTag`, it
returns `(sg, endTag)` with no canonicality premise. -/
theorem decodeStage_of_enc_ok (g : StageGeom) (binding start endTag endTag' : Dig) (sg sg' : StageSeg)
    (hmag : g.magic.length = 8) (hgt : g.g.slots.length = g.g.terms.length) (hdom : g.g.maskDom ≤ 2 ^ 64)
    (henc : g.g.blk.encCols ≤ 2 ^ 64) (hsh : CoreShape g.g sg.core) (hbr : sg.bRoot = none) (hgb : g.hasB = false)
    (hcl : List.Forall₂ (fun c o => HidingShape c.1 c.2.1 c.2.2 o ∧ c.1.encCols ≤ 2 ^ 64) g.closes sg.closes)
    (h : decodeStage g binding start (encStage g binding start sg endTag) = .ok (sg', endTag')) :
    sg' = sg ∧ endTag' = endTag := by
  unfold decodeStage at h
  by_cases hlen : (encStage g binding start sg endTag).length ≠ g.len
  · rw [ite_eq_left hlen] at h; cases h
  rw [ite_eq_right hlen] at h
  cases hbd : rdStageBody g binding start (encStage g binding start sg endTag) with
  | error e => rw [hbd] at h; cases h
  | ok pr =>
      obtain ⟨⟨s1, e1⟩, rest⟩ := pr
      rw [hbd] at h; dsimp only at h
      by_cases hne : rest ≠ []
      · rw [ite_eq_left hne] at h; cases h
      rw [ite_eq_right hne] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      unfold rdStageBody encStage at hbd
      rw [hbr, hgb] at hbd
      simp only [encOpt, List.nil_append] at hbd
      rw [Block.Rd.bnd_of_ok (rdStageHeader_enc g hmag binding start _)] at hbd
      have hopt : rdOpt false rdDig (encCore sg.core ++ (sg.closes.flatMap encHiding ++ endTag.toList)) =
          .ok (none, encCore sg.core ++ (sg.closes.flatMap encHiding ++ endTag.toList)) := rfl
      rw [Block.Rd.bnd_of_ok hopt] at hbd
      obtain ⟨c1, m1, h1, h2⟩ := Block.Rd.bnd_ok hbd
      obtain ⟨rfl, rfl⟩ := rdCore_of_enc_ok g.g sg.core c1 _ m1 hgt hdom henc hsh h1
      obtain ⟨cl1, m2, h3, h4⟩ := Block.Rd.bnd_ok h2
      obtain ⟨rfl, rfl⟩ := rdCloses_of_enc_ok g.closes sg.closes cl1 _ m2 hcl h3
      obtain ⟨e2, m3, h5, h6⟩ := Block.Rd.bnd_ok h4
      have h5' : rdDig (endTag.toList ++ []) = .ok (e2, m3) := by simpa only [List.append_nil] using h5
      obtain ⟨rfl, _⟩ := rdDig_of_enc_ok endTag e2 [] m3 h5'
      obtain ⟨heq, _⟩ := Block.Rd.ret_ok h6
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨by cases sg; cases hbr; rfl, rfl⟩

/-- Every accepted `packOCR` returns a compact wire that `expandOCR` restores to the exact original native bytes. -/
theorem packOCR_ok_expand {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (D : Columns) (root : Dig) (native compact : List UInt8)
    (h : (packOCR lo tag D root native).run G = .ok compact) :
    packCandidate D native = .ok compact ∧ (expandOCR lo tag D root compact).run G = .ok native := by
  unfold packOCR at h
  cases hpc : packCandidate D native with
  | error e => rw [hpc] at h; cases h
  | ok w =>
      rw [hpc, OC.run_bind] at h; dsimp only [OC.run] at h
      cases hex : (expandOCR lo tag D root w).run G with
      | error e => rw [hex] at h; cases h
      | ok restored =>
          rw [hex] at h; dsimp only at h
          by_cases heq : restored = native
          · rw [ite_eq_left heq] at h
            cases Except.ok.inj h
            exact ⟨rfl, heq ▸ hex⟩
          · rw [ite_eq_right heq] at h; cases h

theorem rdU32_leBytes4 (n : ℕ) (rest : List UInt8) (h : n < 2 ^ 32) :
    rdU32 (leBytes 4 n ++ rest) = .ok (n, rest) := by
  unfold rdU32
  rw [Block.Rd.bnd_of_ok (Block.rdBytes_enc _ _ 4 (leBytes_length 4 n)), leNat_leBytes,
    Nat.mod_eq_of_lt (show n < 256 ^ 4 by exact h)]
  rfl

theorem rdJHeader_enc (total index : ℕ) (bindg start : Dig) (rest : List UInt8) (h : index < total) :
    rdJHeader total index bindg start
      (ZK60.J.Blk.jMagic ++ (bindg.toList ++ (le64 (UInt64.ofNat total) ++
        (le64 (UInt64.ofNat index) ++ (start.toList ++ rest))))) = .ok ((), rest) := by
  unfold rdJHeader
  rw [Block.Rd.bnd_of_ok (Block.Rd.guard_enc _ (Nat.not_le_of_lt h)),
    Block.Rd.bnd_of_ok (Block.rdBytes_enc ZK60.J.Blk.jMagic _ 8 rfl),
    Block.Rd.bnd_of_ok (Block.rdDig_enc bindg _),
    Block.Rd.bnd_of_ok (Block.rdU64_enc (UInt64.ofNat total) _),
    Block.Rd.bnd_of_ok (Block.rdU64_enc (UInt64.ofNat index) _),
    Block.Rd.bnd_of_ok (Block.rdDig_enc start rest)]
  exact Block.Rd.guard_enc rest (by simp)

theorem jDigOf_toList (d : Dig) : jDigOf d.toList = .ok d := by
  rcases d with ⟨l, hl⟩
  exact dite_eq_left_of_eq_true (eq_true hl)

theorem digOf?_toList (d : Dig) : digOf? d.toList = some d := by
  rcases d with ⟨l, hl⟩
  exact dite_eq_left_of_eq_true (eq_true hl)

private theorem jTake_append_vh {n : ℕ} (l r : List UInt8) (h : l.length = n) :
    jTake n (l ++ r) = .ok (l, r) := by
  subst h; simp [jTake]

/-- `expandOCR` only uses `root` in its final equality check, so two accepting expansions of the same wire under
any two roots return the exact same restored bytes. -/
theorem expandOCR_ok_root_indep {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (D : Columns) (r1 r2 : Dig) (wire out1 out2 : List UInt8)
    (h1 : (expandOCR lo tag D r1 wire).run G = .ok out1)
    (h2 : (expandOCR lo tag D r2 wire).run G = .ok out2) : out1 = out2 := by
  unfold expandOCR at h1 h2
  cases hlim : jOutColumnsLimit D.count D.rows D.depth with
  | error e => rw [hlim] at h1; cases h1
  | ok lim =>
      rw [hlim] at h1 h2; dsimp only at h1 h2
      cases hrd : rdMany (rdPosition D) D.count wire with
      | error e => rw [hrd] at h1; cases h1
      | ok pr =>
          obtain ⟨positions, rest⟩ := pr
          rw [hrd, OC.run_bind] at h1 h2
          cases hinit : (ZK60.Lib.SegmentRun.JPrivacy.QLFront.readInitOC lo tag D
              (sortedUnique positions) (∅, ∅, rest)).run G with
          | error e => rw [hinit] at h1; cases h1
          | ok acc1 =>
              obtain ⟨records, tree, rest'⟩ := acc1
              rw [hinit, OC.run_bind] at h1 h2
              cases hlvls : (ZK60.Lib.SegmentRun.JPrivacy.QLFront.readLevelsOC tag (List.range D.depth)
                  (sortedUnique positions, tree, rest')).run G with
              | error e => rw [hlvls] at h1; cases h1
              | ok acc2 =>
                  obtain ⟨_, tree', ending⟩ := acc2
                  rw [hlvls] at h1 h2; dsimp only [OC.run, Bind.bind, Except.bind] at h1 h2
                  cases hnd : node tree' D.depth 0 with
                  | error e => rw [hnd] at h1; cases h1
                  | ok actual =>
                      rw [hnd] at h1 h2; dsimp only at h1 h2
                      by_cases hc1 : (!ending.isEmpty || decide (actual ≠ r1)) = true
                      · rw [ite_eq_left hc1] at h1; cases h1
                      rw [ite_eq_right hc1] at h1
                      by_cases hc2 : (!ending.isEmpty || decide (actual ≠ r2)) = true
                      · rw [ite_eq_left hc2] at h2; cases h2
                      rw [ite_eq_right hc2] at h2
                      exact Except.ok.inj (h1.symm.trans h2)

/-- `qvRestoreT` on a chunk `clear ++ leBytes 4 compact.length ++ compact ++ rest` produced by `packOCR` on honest
columns is unconditionally honest and (if it succeeds under any `rootDec`) restores `clear ++ native` and `rest`. -/
theorem qvRestoreT_honest_and_ok {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (D : Columns) (depth : ℕ) (T : Table) (cL off : ℕ) (log : List (QB L))
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (hD : D.depth = depth) (cs : List Block.Column) (hlen : cs.length = D.count)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows) (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (clearBytes compact rest : List UInt8) (clearLen : ℕ) (hclr : clearBytes.length = clearLen)
    (h32 : compact.length < 2 ^ 32) (rootPack rootDec : Dig)
    (hpack : (packOCR lo tag D rootPack (cs.flatMap encColumn)).run G = .ok compact) :
    Honest G (qvRestoreT clearLen (jOutColumnsLimit D.count D.rows D.depth)
        (expPs cL (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) (cs.map (·.j)) depth)
        (expandOCR lo tag D rootDec) (clearBytes ++ leBytes 4 compact.length ++ compact ++ rest)) log ∧
    ∀ res, (qvRestoreT clearLen (jOutColumnsLimit D.count D.rows D.depth)
        (expPs cL (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) (cs.map (·.j)) depth)
        (expandOCR lo tag D rootDec) (clearBytes ++ leBytes 4 compact.length ++ compact ++ rest)).run G = .ok res →
      res = (clearBytes ++ cs.flatMap encColumn, rest) := by
  obtain ⟨hpc, hexp⟩ := packOCR_ok_expand lo G tag D rootPack (cs.flatMap encColumn) compact hpack
  unfold qvRestoreT
  cases hlim : jOutColumnsLimit D.count D.rows D.depth with
  | error e => exact ⟨trivial, fun res h => by cases h⟩
  | ok lim =>
      dsimp only
      have hcw : compact = tabHcW D (cs.map (·.j)) T ((tableTreeOC lo tag depth T).run G) := by
        have h1 := tableTreeOC_packCandidate_hcW D depth T ((tableTreeOC lo tag depth T).run G) lim hlim hD cs hlen
          hrows hok
        exact (Except.ok.inj (hpc.symm.trans h1))
      have hbs : clearBytes ++ leBytes 4 compact.length ++ compact ++ rest =
          clearBytes ++ (leBytes 4 compact.length ++ (compact ++ rest)) := by simp only [List.append_assoc]
      rw [hbs]
      refine ⟨?_, fun res hres => ?_⟩
      · refine honest_qvBndT G _ _ _ log rfl trivial fun c1 r1 h1 => ?_
        rw [qvLiftT, b1_run_ret, Block.rdBytes_enc clearBytes _ clearLen hclr] at h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        refine honest_qvBndT G _ _ _ log rfl trivial fun n r2 h2 => ?_
        rw [qvLiftT, b1_run_ret, rdU32_leBytes4 compact.length _ h32] at h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
        refine honest_qvBndT G _ _ _ log rfl trivial fun _ r3 h3 => ?_
        rw [qvLiftT, b1_run_ret] at h3
        obtain ⟨_, rfl⟩ := Block.Rd.guard_ok h3
        refine honest_qvBndT G _ _ _ log rfl trivial fun w r4 h4 => ?_
        rw [qvLiftT, b1_run_ret, Block.rdBytes_enc compact rest compact.length rfl] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
        refine honest_bind0 G _ _ log (rlog_reaskOnly G _ _) ?_ trivial
        rw [hcw]
        exact honest_reaskOnly_expandOCR lo G tag depth T cL hc h64 off log hlog D hD (cs.map (·.j))
          (by simp only [List.length_map, hlen])
          (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact (hok x hx).1)
          (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hrows x hx)
          (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hcan x hx) rootDec
      · rw [run_qvBndT, qvLiftT, b1_run_ret, Block.rdBytes_enc clearBytes _ clearLen hclr] at hres; dsimp only at hres
        rw [run_qvBndT, qvLiftT, b1_run_ret, rdU32_leBytes4 compact.length _ h32] at hres; dsimp only at hres
        rw [run_qvBndT, qvLiftT, b1_run_ret] at hres
        by_cases hcap : lim < compact.length
        · rw [Block.Rd.guard, ite_eq_left hcap] at hres; cases hres
        rw [Block.Rd.guard_enc _ hcap] at hres; dsimp only at hres
        rw [run_qvBndT, qvLiftT, b1_run_ret, Block.rdBytes_enc compact rest compact.length rfl] at hres; dsimp only at hres
        rw [run_bind0, run_reaskOnly, b1_run_ret] at hres
        cases hex2 : (expandOCR lo tag D rootDec compact).run G with
        | error e => rw [hex2] at hres; cases hres
        | ok recs =>
            rw [hex2] at hres
            have hreq := expandOCR_ok_root_indep lo G tag D rootPack rootDec compact (cs.flatMap encColumn) recs
              hexp hex2
            rw [← hreq] at hres
            exact (Except.ok.inj hres).symm

private theorem encFp2s_len_vh (v : List Fp2) : (encFp2s v).length = v.length * 16 := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
      show (x.toBytes ++ encFp2s xs).length = (xs.length + 1) * 16
      rw [List.length_append, ih]
      have hx : x.toBytes.length = 16 := by simp [Fp2.toBytes, Fp.toBytes, le64_length]
      omega

private theorem encSlots_len_vh
    (ps : List SlotProof) (ss : List (ℕ × ℕ × ℕ)) (ts : List ℕ)
    (h1 : ps.length = ss.length) (h2 : ss.length = ts.length)
    (hsh : ∀ (i : ℕ) (p : SlotProof) (s : ℕ × ℕ × ℕ) (t : ℕ), ps[i]? = some p → ss[i]? = some s → ts[i]? = some t →
      p.rounds.length = s.1 + s.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.2.2 + 1) ∧ p.terms.length = t) :
    (ps.flatMap encSlot).length = ((ss.zip ts).map Block.slotLen).sum := by
  induction ps generalizing ss ts with
  | nil =>
      cases ss with
      | nil => cases ts with | nil => rfl | cons _ _ => cases h2
      | cons _ _ => cases h1
  | cons p ps ih =>
      cases ss with
      | nil => cases h1
      | cons s ss =>
          cases ts with
          | nil => cases h2
          | cons t ts =>
              have h0 := hsh 0 p s t rfl rfl rfl
              have hr : (p.rounds.flatMap encFp2s).length = (s.1 + s.2.1) * (s.2.2 + 1) * 16 := by
                have haux : ∀ (rs : List (List Fp2)), (∀ r ∈ rs, r.length = s.2.2 + 1) →
                    (rs.flatMap encFp2s).length = rs.length * ((s.2.2 + 1) * 16) := by
                  intro rs; induction rs with
                  | nil => intro _; simp
                  | cons r rs ihr =>
                      intro h; rw [List.flatMap_cons, List.length_append, encFp2s_len_vh, h r List.mem_cons_self,
                        ihr (fun u hu => h u (List.mem_cons_of_mem _ hu)), List.length_cons, Nat.succ_mul]; ring
                rw [haux p.rounds h0.2.1, h0.1, Nat.mul_assoc]
              have hp : (encSlot p).length = Block.slotLen (s, t) := by
                unfold encSlot Block.slotLen
                rw [List.length_append, List.length_append, hr, encFp2s_len_vh, h0.2.2]
                have hs : p.scalar.toBytes.length = 16 := by simp [Fp2.toBytes, Fp.toBytes, le64_length]
                rw [hs]; ring
              rw [List.flatMap_cons, List.length_append, hp, List.zip_cons_cons, List.map_cons, List.sum_cons,
                ih ss ts (Nat.succ.inj h1) (Nat.succ.inj h2)
                  (fun i p' s' t' hp' hs' ht' => hsh (i + 1) p' s' t' hp' hs' ht')]

private theorem encCol_len_vh (rows path : ℕ) (c : Block.Column) (hr : c.col.length = rows) (hp : c.path.length = path) :
    (encColumn c).length = 8 + (8 * rows + 32) + 32 * path := by
  have hc : (c.col.flatMap Fp.toBytes).length = rows * 8 := by
    have haux : ∀ (xs : List Fp), (xs.flatMap Fp.toBytes).length = xs.length * 8 := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Fp.toBytes, le64_length]; omega
    rw [haux, hr]
  have hpth : (c.path.flatMap (·.toList)).length = path * 32 := by
    have haux : ∀ (xs : List Dig), (xs.flatMap (·.toList)).length = xs.length * 32 := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih => rw [List.flatMap_cons, List.length_append, List.Vector.toList_length, ih, List.length_cons]; omega
    rw [haux, hp]
  unfold encColumn
  rw [List.length_append, List.length_append, List.length_append, le64_length, hc, List.Vector.toList_length, hpth]
  omega

private theorem encCols_len_vh (rows path : ℕ) :
    ∀ (cs : List Block.Column), (∀ c ∈ cs, c.col.length = rows ∧ c.path.length = path) →
      (cs.flatMap encColumn).length = cs.length * (8 + (8 * rows + 32) + 32 * path)
  | [], _ => by simp
  | c :: cs, h => by
      have h0 := h c List.mem_cons_self
      rw [List.flatMap_cons, List.length_append, encCol_len_vh rows path c h0.1 h0.2,
        encCols_len_vh rows path cs (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
      ring

private theorem jOutColumnsLimit_val_vh (count rows depth lim : ℕ)
    (h : jOutColumnsLimit count rows depth = .ok lim) :
    lim = count * (8 + (rows * 8 + 32) + 32 * depth) := by
  unfold jOutColumnsLimit at h
  dsimp only at h
  split_ifs at h
  exact (Except.ok.inj h).symm

/-- **Block frame decoder honesty and exact recovery** (zero canonicality premise). -/
theorem decodeBlockT_honest_and_ok {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (binding start endTag : Dig)
    (TM : Table) (cL offM c : ℕ) (bytes : List UInt8) (log : List (QB L))
    (hcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (TM.cols i) (TM.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlogM : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 TM))[x]? = some q → log[offM + x]? = some q)
    (hDM : g.maskPath = 12) (hdom : g.maskDom ≤ 2 ^ 64)
    (hrowsM : ∀ j, (TM.cols j).length = g.mRows) (hcanM : ∀ j, ∀ w ∈ TM.cols j, w.Canon)
    (hokM : ∀ x ∈ f.maskOpen.columns,
      PcsColOk 12 TM ((tableTreeOC lo tag 12 TM).run G) (x.j, x.col, x.salt, x.path))
    (henc : (encodeBlockJT lo tag g rev2 k f binding start endTag cL offM ((tableTreeOC lo tag 12 TM).run G) c).run G =
      .ok bytes) :
    Honest G (decodeBlockT lo tag g rev2 k binding start bytes
        (expPs cL (2 ^ 12) offM ((tableTreeOC lo tag 12 TM).run G) (f.maskOpen.columns.map (·.j)) 12)) log ∧
    ∀ res, (decodeBlockT lo tag g rev2 k binding start bytes
        (expPs cL (2 ^ 12) offM ((tableTreeOC lo tag 12 TM).run G) (f.maskOpen.columns.map (·.j)) 12)).run G = .ok res →
      res = (f, endTag) := by
  unfold encodeBlockJT at henc
  cases hlim : jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rw [hlim] at henc; cases henc
  | ok lim =>
      rw [hlim] at henc; dsimp only at henc
      by_cases hbad : (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true
      · rw [ite_eq_left hbad] at henc; cases henc
      rw [ite_eq_right hbad] at henc
      have hgt : g.slots.length = g.terms.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hbad
        exact Classical.not_not.mp hbad.1
      have hjv : jValidates g blockTowerCap f = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hbad
        exact Bool.eq_true_of_not_eq_false hbad.2
      unfold B1SlotLoop.ebindC at henc
      rw [run_bindC] at henc
      cases hpm : (B1Emit.packMaskT lo tag g f.maskRoot f.maskOpen cL offM ((tableTreeOC lo tag 12 TM).run G) c).run G with
      | error e => rw [hpm] at henc; cases henc
      | ok mask =>
          rw [hpm, b1_run_ret] at henc
          unfold QLEmit.ebPost at henc
          by_cases hbl : lim < (ZK60.J.Blk.jMagic ++ binding.toList ++ le64 (UInt64.ofNat segments) ++
              le64 (UInt64.ofNat (k.val + 1)) ++ start.toList ++ f.aRoot.toList ++ f.hRoot.toList ++ f.maskRoot.toList ++
              f.slots.flatMap encSlot ++ mask ++ leBytes 4 f.tower.length ++ f.tower ++ endTag.toList).length
          · rw [ite_eq_left hbl] at henc; cases henc
          rw [ite_eq_right hbl] at henc
          have hbytes : bytes = ZK60.J.Blk.jMagic ++ binding.toList ++ le64 (UInt64.ofNat segments) ++
              le64 (UInt64.ofNat (k.val + 1)) ++ start.toList ++ f.aRoot.toList ++ f.hRoot.toList ++ f.maskRoot.toList ++
              f.slots.flatMap encSlot ++ mask ++ leBytes 4 f.tower.length ++ f.tower ++ endTag.toList :=
            (Except.ok.inj henc).symm
          -- Unpack packMaskT
          unfold B1Emit.packMaskT at hpm
          cases hre : retainedMaskExtent g with
          | error e => rw [hre] at hpm; cases hpm
          | ok extent =>
              rw [hre] at hpm; dsimp only at hpm
              by_cases hml : (f.maskOpen.columns.flatMap encColumn).length ≠ extent
              · rw [ite_eq_left hml] at hpm; cases hpm
              rw [ite_eq_right hml] at hpm
              unfold B1SlotLoop.ebindC at hpm
              rw [run_bindC, run_reaskOnly] at hpm
              cases hpk : (packOCR lo tag (maskColumns g) f.maskRoot (f.maskOpen.columns.flatMap encColumn)).run G with
              | error e => rw [hpk] at hpm; cases hpm
              | ok compact =>
                  rw [hpk, b1_run_ret] at hpm
                  by_cases h32 : 2 ^ 32 ≤ compact.length
                  · rw [ite_eq_left h32] at hpm; cases hpm
                  rw [ite_eq_right h32] at hpm
                  have hmask : mask = encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox ++
                      leBytes 4 compact.length ++ compact := (Except.ok.inj hpm).symm
                  -- Extract shape properties from jValidates
                  have hjv' := hjv
                  unfold jValidates at hjv'
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hjv'
                  have hsl_len : f.slots.length = (g.slots.zip g.terms).length := by
                    rw [List.length_zip, ← hgt, min_self]; exact hjv'.1.1.1.1.1.1.1
                  have hsl_sh : ∀ (i : ℕ) (p : SlotProof) (s : (ℕ × ℕ × ℕ) × ℕ),
                      f.slots[i]? = some p → (g.slots.zip g.terms)[i]? = some s →
                      p.rounds.length = s.1.1 + s.1.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.1.2.2 + 1) ∧
                      p.terms.length = s.2 := by
                    intro i p s hp hs
                    have hmem : (p, s) ∈ f.slots.zip (g.slots.zip g.terms) := by
                      have hi1 := (List.getElem?_eq_some_iff.mp hp).1
                      have hi2 := (List.getElem?_eq_some_iff.mp hs).1
                      have hget : (f.slots.zip (g.slots.zip g.terms))[i]? = some (p, s) := by
                        rw [List.getElem?_zip_eq_some]; exact ⟨hp, hs⟩
                      exact List.mem_of_getElem? hget
                    have h := hjv'.1.1.1.1.1.1.2 (p, s) hmem
                    exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩
                  have hmq : f.maskOpen.q.length = g.maskVec := hjv'.1.1.1.1.1.2
                  have hmp : f.maskOpen.prox.length = g.maskVec := hjv'.1.1.1.1.2
                  have hmc : f.maskOpen.columns.length = g.maskChecks := hjv'.1.1.1.2
                  have hmcols : ∀ c ∈ f.maskOpen.columns,
                      c.j < g.maskDom ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath := fun c hc => by
                    have h := hjv'.1.1.2 c hc; exact ⟨h.1.1, h.1.2, h.2⟩
                  have htw_ne : f.tower.length ≠ 0 := by
                    have hne := hjv'.1.2
                    cases ht : f.tower with | nil => simp [ht] at hne | cons _ _ => simp
                  have htw_le : f.tower.length ≤ blockTowerCap := hjv'.2
                  have htw_32 : f.tower.length < 2 ^ 32 := lt_of_le_of_lt htw_le (by decide)
                  have hclr_len : (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox).length = 2 * g.maskVec * 16 := by
                    rw [List.length_append, encFp2s_len_vh, encFp2s_len_vh, hmq, hmp]; omega
                  -- Apply qvRestoreT_honest_and_ok to the mask section
                  have hrest_part := qvRestoreT_honest_and_ok lo G tag (maskColumns g) 12 TM cL offM log hcM h64 hlogM
                    hDM f.maskOpen.columns hmc (fun x _ => hrowsM x.j) (fun x _ => hcanM x.j) hokM
                    (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox) compact
                    (leBytes 4 f.tower.length ++ (f.tower ++ endTag.toList)) (2 * g.maskVec * 16) hclr_len
                    (Nat.lt_of_not_ge h32) f.maskRoot f.maskRoot hpk
                  -- Step through decodeBlockT / qvJBodyT
                  have hklt : k.val + 1 < segments := by
                    have hk := k.isLt; unfold segments; omega
                  have hbytes' : bytes = ZK60.J.Blk.jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat segments) ++
                      (le64 (UInt64.ofNat (k.val + 1)) ++ (start.toList ++ (f.aRoot.toList ++ (f.hRoot.toList ++
                        (f.maskRoot.toList ++ (f.slots.flatMap encSlot ++
                          ((encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox) ++ leBytes 4 compact.length ++ compact ++
                            (leBytes 4 f.tower.length ++ (f.tower ++ endTag.toList))))))))))) := by
                    rw [hbytes, hmask]; simp only [List.append_assoc]
                  have hbl' : ¬ lim < bytes.length := by rw [hbytes]; exact hbl
                  unfold decodeBlockT
                  rw [hlim]; dsimp only
                  rw [ite_eq_right hbl', hbytes']
                  refine ⟨?_, fun res hres => ?_⟩
                  · refine honest_bind0 G _ _ log (B1Verify.rlog_qvJBodyT G _ _ _ _ _ _ _ _ _ _) ?_ trivial
                    unfold qvJBodyT
                    refine honest_qvBndT G _ _ _ log rfl trivial fun _ r1 h1 => ?_
                    rw [qvLiftT, b1_run_ret, rdJHeader_enc segments (k.val + 1) binding start _ hklt] at h1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
                    refine honest_qvBndT G _ _ _ log rfl trivial fun a r2 h2 => ?_
                    rw [qvLiftT, b1_run_ret, Block.rdDig_enc f.aRoot _] at h2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
                    refine honest_qvBndT G _ _ _ log rfl trivial fun h r3 h3 => ?_
                    rw [qvLiftT, b1_run_ret, Block.rdDig_enc f.hRoot _] at h3
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h3)
                    refine honest_qvBndT G _ _ _ log rfl trivial fun m r4 h4 => ?_
                    rw [qvLiftT, b1_run_ret, Block.rdDig_enc f.maskRoot _] at h4
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
                    refine honest_qvBndT G _ _ _ log rfl trivial fun sl r5 h5 => ?_
                    rw [qvLiftT, b1_run_ret] at h5
                    obtain ⟨rfl, rfl⟩ := rdSlots_of_enc_ok (g.slots.zip g.terms) f.slots sl _ r5 hsl_len hsl_sh h5
                    refine honest_qvBndT G _ _ _ log
                      (B1Verify.rlog_qvBndT G _ (B1Verify.rlog_qvRestoreT G _ _ _ _) _ (fun _ _ => rfl) _)
                      (honest_qvBndT G _ _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hrest_part.1 fun _ _ _ => trivial)
                      fun _ _ _ => honest_qvBndT G _ _ _ log rfl trivial fun _ _ _ => trivial
                  · rw [run_bind0, b1_run_ret] at hres
                    cases hjb : (qvJBodyT g segments (k.val + 1) binding start (retainedMaskExtent g)
                        (expPs cL (2 ^ 12) offM ((tableTreeOC lo tag 12 TM).run G) (f.maskOpen.columns.map (·.j)) 12)
                        (expandOCR lo tag (maskColumns g)) blockTowerCap _).run G with
                    | error e => rw [hjb] at hres; cases hres
                    | ok xr =>
                        obtain ⟨r, rest⟩ := xr
                        rw [hjb] at hres; dsimp only at hres
                        by_cases hne : rest ≠ []
                        · rw [ite_eq_left hne] at hres; cases hres
                        rw [ite_eq_right hne] at hres
                        by_cases hv : jValidates g blockTowerCap r.1 = true
                        swap
                        · rw [ite_eq_right hv] at hres; cases hres
                        rw [ite_eq_left hv] at hres
                        have hr_eq : res = r := (Except.ok.inj hres).symm
                        rw [hr_eq]
                        unfold qvJBodyT at hjb
                        rw [run_qvBndT, qvLiftT, b1_run_ret, rdJHeader_enc segments (k.val + 1) binding start _ hklt] at hjb; dsimp only at hjb
                        rw [run_qvBndT, qvLiftT, b1_run_ret, Block.rdDig_enc f.aRoot _] at hjb; dsimp only at hjb
                        rw [run_qvBndT, qvLiftT, b1_run_ret, Block.rdDig_enc f.hRoot _] at hjb; dsimp only at hjb
                        rw [run_qvBndT, qvLiftT, b1_run_ret, Block.rdDig_enc f.maskRoot _] at hjb; dsimp only at hjb
                        rw [run_qvBndT, qvLiftT, b1_run_ret] at hjb
                        cases hs1 : rdSlots (g.slots.zip g.terms) (f.slots.flatMap encSlot ++ _) with
                        | error e => rw [hs1] at hjb; cases hjb
                        | ok ps1 =>
                            obtain ⟨sl1, rm1⟩ := ps1
                            rw [hs1] at hjb; dsimp only at hjb
                            obtain ⟨rfl, rfl⟩ := rdSlots_of_enc_ok (g.slots.zip g.terms) f.slots sl1 _ rm1 hsl_len hsl_sh hs1
                            rw [run_qvBndT, run_qvBndT] at hjb
                            cases hq1 : (qvRestoreT (2 * g.maskVec * 16) (retainedMaskExtent g) _ _ _).run G with
                            | error e => rw [hq1] at hjb; cases hjb
                            | ok pm1 =>
                                rw [hq1] at hjb; dsimp only at hjb
                                have hq1_eq := hrest_part.2 pm1 hq1
                                rw [hq1_eq] at hjb
                                rw [qvLiftT, b1_run_ret] at hjb
                                unfold mtPost at hjb
                                cases hrm : rdMask g (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox ++
                                    f.maskOpen.columns.flatMap encColumn) with
                                | error e => rw [hrm] at hjb; cases hjb
                                | ok pm2 =>
                                    rw [hrm] at hjb; dsimp only at hjb
                                    have hrm' : rdMask g (encMask f.maskOpen ++ []) = .ok pm2 := by
                                      simpa only [encMask, List.append_nil, List.append_assoc] using hrm
                                    obtain ⟨hmk, hmr⟩ := rdMask_of_enc_ok g f.maskOpen pm2.1 [] pm2.2 hmq hmp hmc hmcols hdom hrm'
                                    rw [hmk, hmr, Block.Rd.bnd_of_ok (rdU32_leBytes4 f.tower.length _ htw_32),
                                      Block.Rd.bnd_of_ok (Block.Rd.guard_enc _ (by omega)),
                                      Block.Rd.bnd_of_ok (Block.rdBytes_enc f.tower endTag.toList f.tower.length rfl),
                                      Block.Rd.bnd_of_ok (Block.Rd.guard_enc endTag.toList (by simp))] at hjb
                                    dsimp only [Block.Rd.ret] at hjb
                                    rw [run_qvBndT, qvLiftT, b1_run_ret] at hjb
                                    have hend : rdDig (endTag.toList ++ []) = .ok (endTag, []) := Block.rdDig_enc endTag []
                                    rw [List.append_nil] at hend
                                    rw [hend] at hjb; dsimp only at hjb
                                    rw [qvLiftT, b1_run_ret] at hjb
                                    obtain ⟨hpr, _⟩ := Prod.mk.inj (Except.ok.inj hjb)
                                    rw [← hpr]

private theorem groupPackT_ok_split {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (d : Group) (clearBytes : List UInt8) (cs : List Block.Column) (cL : ℕ) (gi : GrpInfo) (c : ℕ)
    (out : List UInt8) (hclr : clearBytes.length = d.clear)
    (h : (groupPackT lo tag d (clearBytes ++ cs.flatMap encColumn) cL gi c).run G = .ok out) :
    ∃ (rootPack : Dig) (compact : List UInt8),
      compact.length < 2 ^ 32 ∧
      (packOCR lo tag d.columns rootPack (cs.flatMap encColumn)).run G = .ok compact ∧
      out = clearBytes ++ leBytes 4 compact.length ++ compact := by
  unfold groupPackT at h
  cases hgp : gpPre d (clearBytes ++ cs.flatMap encColumn) with
  | error e => rw [hgp] at h; cases h
  | ok pf =>
      obtain ⟨p, first⟩ := pf
      have hp : p = (clearBytes, cs.flatMap encColumn) := by
        unfold gpPre at hgp
        simp only [Bind.bind, Except.bind] at hgp
        cases hb : groupBound d with
        | error e => rw [hb] at hgp; cases hgp
        | ok ext =>
            rw [hb, jTake_append_vh clearBytes _ hclr] at hgp; dsimp only at hgp
            by_cases hn : (cs.flatMap encColumn).length ≠ ext
            · rw [ite_eq_left hn] at hgp; cases hgp
            rw [ite_eq_right hn] at hgp
            cases hrd : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth (cs.flatMap encColumn) with
            | error e => rw [hrd] at hgp; cases hgp
            | ok fr =>
                rw [hrd] at hgp
                exact (Prod.mk.inj (Except.ok.inj hgp)).1.symm
      rw [hgp, hp] at h; dsimp only at h
      rw [run_bindC, run_reaskOnly, run_bindC, run_reaskOnly] at h
      unfold B1SlotLoop.ebindC at h
      rw [run_bindC, run_reaskOnly] at h
      set rootPack := (jcFoldPathOC tag ((colLeafOC lo tag first.col first.salt).run G) first.j first.path).run G
      cases hpk : (packOCR lo tag d.columns rootPack (cs.flatMap encColumn)).run G with
      | error e => rw [hpk] at h; cases h
      | ok compact =>
          rw [hpk, b1_run_ret] at h
          by_cases h32 : 2 ^ 32 ≤ compact.length
          · rw [ite_eq_left h32] at h; cases h
          rw [ite_eq_right h32] at h
          exact ⟨rootPack, compact, Nat.lt_of_not_ge h32, hpk, (Except.ok.inj h).symm⟩

private theorem packOutT_ok_split {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : StageGeom) (i : ℕ) (D : Columns) (clearLen : ℕ) (clearBytes : List UInt8) (cs : List Block.Column)
    (cL : ℕ) (gi : GrpInfo) (c : ℕ) (out : List UInt8)
    (hD : outColumns g i = some D)
    (hclear : clearLen = match (generalizing := false) i with
      | 0 => 2 * g.g.maskVec * 16
      | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
      | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16)
    (hclr : clearBytes.length = clearLen)
    (h : (packOutT lo tag g i (clearBytes ++ cs.flatMap encColumn) cL gi c).run G = .ok out) :
    ∃ (rootPack : Dig) (compact : List UInt8),
      compact.length < 2 ^ 32 ∧
      (packOCR lo tag D rootPack (cs.flatMap encColumn)).run G = .ok compact ∧
      out = clearBytes ++ leBytes 4 compact.length ++ compact := by
  unfold packOutT at h
  cases hpo : poPre g i (clearBytes ++ cs.flatMap encColumn) with
  | error e => rw [hpo] at h; cases h
  | ok x =>
      obtain ⟨d, head, native⟩ := x
      have hx : d = D ∧ head = clearBytes ∧ native = cs.flatMap encColumn := by
        unfold poPre at hpo
        rw [hD] at hpo
        simp only [Bind.bind, Except.bind] at hpo
        rcases i with _ | _ | n <;> (
          simp only at hpo hclear
          have hclr' : clearBytes.length = _ := hclr.trans hclear
          cases hlim : jOutColumnsLimit D.count D.rows D.depth with
          | error e => rw [hlim] at hpo; cases hpo
          | ok ext =>
              rw [hlim] at hpo; dsimp only at hpo
              have hnt : nativeTake clearBytes.length (clearBytes ++ cs.flatMap encColumn) = .ok (clearBytes, cs.flatMap encColumn) := by
                unfold nativeTake; rw [Block.rdBytes_enc clearBytes _ _ rfl]
              rw [hclr'] at hnt
              rw [hnt] at hpo; dsimp only at hpo
              by_cases hn : (cs.flatMap encColumn).length ≠ ext
              · rw [ite_eq_left hn] at hpo; cases hpo
              rw [ite_eq_right hn] at hpo
              obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hpo)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              exact ⟨rfl, rfl, rfl⟩)
      obtain ⟨hd_eq, rfl, rfl⟩ := hx
      rw [hpo, hd_eq] at h; dsimp only at h
      unfold B1SlotLoop.ebindC at h
      rw [run_bindC] at h
      cases hnr : (B1Emit.nativeRootT lo tag D (cs.flatMap encColumn) cL gi c).run G with
      | error e => rw [hnr] at h; cases h
      | ok rootPack =>
          rw [hnr, run_bindC, run_reaskOnly] at h
          cases hpk : (packOCR lo tag D rootPack (cs.flatMap encColumn)).run G with
          | error e => rw [hpk] at h; cases h
          | ok compact =>
              rw [hpk, b1_run_ret] at h
              by_cases h32 : 2 ^ 32 ≤ compact.length
              · rw [ite_eq_left h32] at h; cases h
              rw [ite_eq_right h32] at h
              exact ⟨rootPack, compact, Nat.lt_of_not_ge h32, hpk, (Except.ok.inj h).symm⟩

private theorem encMask_clear_len_vh (g : Geom) (c : Core) (h : CoreShape g c) :
    (encFp2s c.maskOpen.q ++ encFp2s c.maskOpen.prox).length = 2 * g.maskVec * 16 := by
  rw [List.length_append, encFp2s_len_vh, encFp2s_len_vh, h.2.2.1, h.2.2.2.1]; omega

private theorem encHiding_clear_len_vh (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk) (h : HidingShape d groups rows o) :
    (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec).length = (groups + 1) * d.vec * 16 := by
  have hgv : (o.groupVecs.flatMap encFp2s).length = groups * (d.vec * 16) := by
    have haux : ∀ (vs : List (List Fp2)), (∀ v ∈ vs, v.length = d.vec) →
        (vs.flatMap encFp2s).length = vs.length * (d.vec * 16) := by
      intro vs; induction vs with
      | nil => intro _; simp
      | cons v vs ih =>
          intro hv; rw [List.flatMap_cons, List.length_append, encFp2s_len_vh, hv v List.mem_cons_self,
            ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)), List.length_cons, Nat.succ_mul]; omega
    rw [haux o.groupVecs h.2.1, h.1]
  rw [List.length_append, hgv, encFp2s_len_vh, h.2.2.1]; ring

/-- **IN-C frame decoder honesty and exact recovery** (zero canonicality premise). -/
theorem decodeInT_honest_and_ok {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : StageGeom) (sg : StageSeg) (jroot binding start endTag incoming : Dig)
    (cL depthAH depthTok offTok c : ℕ) (TM TA TH TT : Table) (close : Block.OpeningZk) (inE : InEmitI)
    (bytes : List UInt8) (log : List (QB L))
    (h64 : 64 ≤ L) (hcls : sg.closes = [close])
    (hposM : inE.posM = sg.core.maskOpen.columns.map (·.j))
    (hposA : inE.posA = sg.core.aOpen.columns.map (·.j))
    (hposH : inE.posH = sg.core.hOpen.columns.map (·.j))
    (hposT : inE.posT = close.columns.map (·.j))
    (hlvM : inE.inCI.lvM = (tableTreeOC lo tag 12 TM).run G)
    (hlvA : inE.inCI.lvA = (tableTreeOC lo tag depthAH TA).run G)
    (hlvH : inE.inCI.lvH = (tableTreeOC lo tag depthAH TH).run G)
    (hDM : g.g.maskPath = 12) (hDAH : g.g.blk.path = depthAH)
    (hDTok : ∀ d k r, g.closes = [(d, k, r)] → d.path = depthTok ∧ d.encCols ≤ 2 ^ 64)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (TM.cols i) (TM.salts i))).length = cL)
    (hcA : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hcH : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (hcT : ∀ i < 2 ^ depthTok, (OC.queries G (colLeafOC lo tag (TT.cols i) (TT.salts i))).length = cL)
    (hlogM : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 TM))[x]? = some q → log[inE.inCI.offM + x]? = some q)
    (hlogA : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TA))[x]? = some q → log[inE.inCI.offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TH))[x]? = some q → log[inE.inCI.offH + x]? = some q)
    (hlogT : ∀ x q, (OC.queries G (tableTreeOC lo tag depthTok TT))[x]? = some q → log[offTok + x]? = some q)
    (hrowsM : ∀ j, (TM.cols j).length = g.g.mRows) (hcanM : ∀ j, ∀ w ∈ TM.cols j, w.Canon)
    (hrowsA : ∀ j, (TA.cols j).length = g.g.aRows) (hcanA : ∀ j, ∀ w ∈ TA.cols j, w.Canon)
    (hrowsH : ∀ j, (TH.cols j).length = g.g.hRows) (hcanH : ∀ j, ∀ w ∈ TH.cols j, w.Canon)
    (hrowsT : ∀ d k r, g.closes = [(d, k, r)] → ∀ j, (TT.cols j).length = r) (hcanT : ∀ j, ∀ w ∈ TT.cols j, w.Canon)
    (hokM : ∀ x ∈ sg.core.maskOpen.columns, PcsColOk 12 TM ((tableTreeOC lo tag 12 TM).run G) (x.j, x.col, x.salt, x.path))
    (hokA : ∀ x ∈ sg.core.aOpen.columns, PcsColOk depthAH TA ((tableTreeOC lo tag depthAH TA).run G) (x.j, x.col, x.salt, x.path))
    (hokH : ∀ x ∈ sg.core.hOpen.columns, PcsColOk depthAH TH ((tableTreeOC lo tag depthAH TH).run G) (x.j, x.col, x.salt, x.path))
    (hokT : ∀ x ∈ close.columns, PcsColOk depthTok TT ((tableTreeOC lo tag depthTok TT).run G) (x.j, x.col, x.salt, x.path))
    (hencIn : (encodeInJT lo tag g sg jroot binding start endTag cL
      (B1Emit.inGrpInfo depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE.inCI sg) c).run G = .ok bytes) :
    Honest G (decodeInT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
        incoming bytes binding start) log ∧
    ∀ res, (decodeInT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
        incoming bytes binding start).run G = some res → res = (sg, jroot, endTag) := by
  unfold encodeInJT at hencIn
  cases hei : eiPre g sg binding start endTag with
  | error e => rw [hei] at hencIn; cases hencIn
  | ok x =>
      obtain ⟨header, body, afterBody⟩ := x
      rw [hei] at hencIn; dsimp only at hencIn
      have hgeom : jInWireGeomOk g = true := by
        unfold eiPre at hei
        by_cases h : (!jInWireGeomOk g) = true
        · rw [ite_eq_left h] at hei; cases hei
        · simpa using h
      have hval : InWire.validateStageWireShape g sg = .ok () := by
        unfold eiPre at hei
        rw [hgeom] at hei; dsimp only at hei
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hei
        cases hv : InWire.validateStageWireShape g sg with
        | error e => rw [hv] at hei; cases hei
        | ok u => cases u; rfl
      obtain ⟨hgt, hCS, hF2, hBR⟩ := validate_shape g sg hval
      have hgeom' : g.total = segments ∧ g.index = 0 ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false ∧
          g.closes.length = 1 := by
        unfold jInWireGeomOk at hgeom; exact of_decide_eq_true hgeom
      have hbNone : sg.bRoot = none := by
        rw [hgeom'.2.2.2.1] at hBR; cases hb : sg.bRoot <;> simp_all
      obtain ⟨⟨dT, kT, rT⟩, hgc⟩ : ∃ x, g.closes = [x] := by
        cases hc : g.closes with
        | nil => simp [hc] at hgeom'
        | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp [hc] at hgeom'
      have hHT : HidingShape dT kT rT close := by rw [hgc, hcls] at hF2; cases hF2 with | cons h _ => exact h
      have hHA : HidingShape g.g.blk g.g.aGroups g.g.aRows sg.core.aOpen := by
        have h := hCS.2.2.2.2.2.2.1 sg.core.aOpen (by simp)
        exact ⟨hCS.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
          ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.1 col hc, (h.2.2.2 col hc).2⟩⟩
      have hHH : HidingShape g.g.blk g.g.hGroups g.g.hRows sg.core.hOpen := by
        have h := hCS.2.2.2.2.2.2.1 sg.core.hOpen (by simp)
        exact ⟨hCS.2.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
          ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.2 col hc, (h.2.2.2 col hc).2⟩⟩
      have hhdr_len : (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
          (le64 (UInt64.ofNat g.index) ++ start.toList)))).length = ZK60.J.Blk.runHeader := by
        rw [hgeom'.2.2.1]; simp [ZK60.J.Blk.jMagic, ZK60.J.Blk.runHeader, le64_length]
      have hsl_len : (sg.core.slots.flatMap encSlot).length = g.g.slotsLen :=
        encSlots_len_vh sg.core.slots g.g.slots g.g.terms hCS.1 hgt hCS.2.1
      have hbody_len : (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++
          sg.core.slots.flatMap encSlot))).length = jInWirePrefix g - ZK60.J.Blk.runHeader := by
        simp only [List.length_append, List.Vector.toList_length, hsl_len, jInWirePrefix]; omega
      have henc_eq : encStage g binding start sg endTag =
          (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ start.toList)))) ++
          ((sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot))) ++
          (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++
            (encHiding close ++ endTag.toList))))) := by
        unfold encStage encCore; rw [hbNone, hcls]
        simp only [encOpt, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      have hparts : header = g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
            (le64 (UInt64.ofNat g.index) ++ start.toList))) ∧
          body = sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot)) ∧
          afterBody = encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++
            (encHiding close ++ endTag.toList))) := by
        unfold eiPre at hei
        rw [hgeom, hval] at hei
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hei
        by_cases hlen : (encStage g binding start sg endTag).length ≠ g.len
        · rw [ite_eq_left hlen] at hei; cases hei
        rw [ite_eq_right hlen, henc_eq, jTake_append_vh _ _ hhdr_len] at hei
        dsimp only at hei
        rw [jTake_append_vh _ _ hbody_len] at hei
        dsimp only [pure, Except.pure] at hei
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hei)
        obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
        exact ⟨h1.symm, h2a.symm, h2b.symm⟩
      obtain ⟨hhead, hbody, hafter⟩ := hparts
      -- Unpack writeGroupsT on [0, 1, 2, 3]
      unfold B1SlotLoop.ebindC at hencIn
      rw [run_bindC, hafter] at hencIn
      cases hwg : (writeGroupsT lo tag g cL
          (B1Emit.inGrpInfo depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE.inCI sg)
          [0, 1, 2, 3] (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++
            (encHiding close ++ endTag.toList)))) c).run G with
      | error e => rw [hwg] at hencIn; cases hencIn
      | ok pk =>
          rw [hwg, b1_run_ret] at hencIn
          -- Step through writeGroupsT 0, 1, 2, 3
          have hwg_split : ∃ (rM rA rH rT' : Dig) (compM compA compH compT : List UInt8),
              compM.length < 2 ^ 32 ∧ compA.length < 2 ^ 32 ∧ compH.length < 2 ^ 32 ∧ compT.length < 2 ^ 32 ∧
              (packOCR lo tag ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ rM (sg.core.maskOpen.columns.flatMap encColumn)).run G = .ok compM ∧
              (packOCR lo tag ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ rA (sg.core.aOpen.columns.flatMap encColumn)).run G = .ok compA ∧
              (packOCR lo tag ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ rH (sg.core.hOpen.columns.flatMap encColumn)).run G = .ok compH ∧
              (packOCR lo tag ⟨dT.checks, rT, dT.path⟩ rT' (close.columns.flatMap encColumn)).run G = .ok compT ∧
              pk.1 = (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox ++ leBytes 4 compM.length ++ compM) ++
                ((sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec ++ leBytes 4 compA.length ++ compA) ++
                ((sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec ++ leBytes 4 compH.length ++ compH) ++
                (close.groupVecs.flatMap encFp2s ++ encFp2s close.proxVec ++ leBytes 4 compT.length ++ compT))) ∧
              pk.2 = endTag.toList := by
            rw [writeGroupsT] at hwg
            cases hw0 : wgPre g 0 _ with
            | error e => rw [hw0] at hwg; cases hwg
            | ok x0 =>
                obtain ⟨d0, p0, a0⟩ := x0
                have h0 : d0 = ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩ ∧
                    p0 = encMask sg.core.maskOpen ∧
                    a0 = encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++ (encHiding close ++ endTag.toList)) := by
                  unfold wgPre at hw0; simp only [groupAt, Bind.bind, Except.bind] at hw0
                  cases hb0 : groupBound ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩ with
                  | error e => rw [hb0] at hw0; cases hw0
                  | ok ext0 =>
                      rw [hb0] at hw0; dsimp only at hw0
                      have hext0 := jOutColumnsLimit_val_vh _ _ _ ext0 hb0
                      have hml : (encMask sg.core.maskOpen).length = 2 * g.g.maskVec * 16 + ext0 := by
                        unfold encMask; rw [← List.append_assoc, List.length_append, encMask_clear_len_vh g.g sg.core hCS,
                          encCols_len_vh g.g.mRows g.g.maskPath sg.core.maskOpen.columns
                            (fun c hc => ⟨(hCS.2.2.2.2.2.1 c hc).2.1, (hCS.2.2.2.2.2.1 c hc).2.2⟩),
                          hCS.2.2.2.2.1, hext0]; dsimp only; ring
                      rw [jTake_append_vh _ _ hml] at hw0
                      obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hw0); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                      exact ⟨rfl, rfl, rfl⟩
                obtain ⟨rfl, rfl, rfl⟩ := h0
                rw [hw0] at hwg; unfold B1SlotLoop.ebindC at hwg; rw [run_bindC] at hwg
                cases hgp0 : (groupPackT lo tag _ (encMask sg.core.maskOpen) cL _ c).run G with
                | error e => rw [hgp0] at hwg; cases hwg
                | ok cM =>
                    have hgp0' := hgp0
                    rw [show encMask sg.core.maskOpen = (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) ++
                        sg.core.maskOpen.columns.flatMap encColumn from by simp only [encMask, List.append_assoc]] at hgp0'
                    obtain ⟨rM, compM, h32M, hpkM, hcM⟩ := groupPackT_ok_split lo G tag _ _ sg.core.maskOpen.columns
                      cL _ c cM (encMask_clear_len_vh g.g sg.core hCS) hgp0'
                    rw [hgp0, run_bindC, writeGroupsT] at hwg
                    cases hw1 : wgPre g 1 _ with
                    | error e => rw [hw1] at hwg; cases hwg
                    | ok x1 =>
                        obtain ⟨d1, p1, a1⟩ := x1
                        have h1 : d1 = ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩ ∧
                            p1 = encHiding sg.core.aOpen ∧ a1 = encHiding sg.core.hOpen ++ (encHiding close ++ endTag.toList) := by
                          unfold wgPre at hw1; simp only [groupAt, Bind.bind, Except.bind] at hw1
                          cases hb1 : groupBound ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩ with
                          | error e => rw [hb1] at hw1; cases hw1
                          | ok ext1 =>
                              rw [hb1] at hw1; dsimp only at hw1
                              have hext1 := jOutColumnsLimit_val_vh _ _ _ ext1 hb1
                              have hal : (encHiding sg.core.aOpen).length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + ext1 := by
                                unfold encHiding; rw [← List.append_assoc, List.length_append, encHiding_clear_len_vh _ _ _ _ hHA,
                                  encCols_len_vh g.g.aRows g.g.blk.path sg.core.aOpen.columns
                                    (fun c hc => ⟨(hHA.2.2.2.2 c hc).2.1, (hHA.2.2.2.2 c hc).2.2⟩),
                                  hHA.2.2.2.1, hext1]; dsimp only; ring
                              rw [jTake_append_vh _ _ hal] at hw1
                              obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hw1); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                              exact ⟨rfl, rfl, rfl⟩
                        obtain ⟨rfl, rfl, rfl⟩ := h1
                        rw [hw1] at hwg; unfold B1SlotLoop.ebindC at hwg; rw [run_bindC] at hwg
                        cases hgp1 : (groupPackT lo tag _ (encHiding sg.core.aOpen) cL _ _).run G with
                        | error e => rw [hgp1] at hwg; cases hwg
                        | ok cA =>
                            have hgp1' := hgp1
                            rw [show encHiding sg.core.aOpen = (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) ++
                                sg.core.aOpen.columns.flatMap encColumn from by simp only [encHiding, List.append_assoc]] at hgp1'
                            obtain ⟨rA, compA, h32A, hpkA, hcA⟩ := groupPackT_ok_split lo G tag _ _ sg.core.aOpen.columns
                              cL _ _ cA (encHiding_clear_len_vh _ _ _ _ hHA) hgp1'
                            rw [hgp1, run_bindC, writeGroupsT] at hwg
                            cases hw2 : wgPre g 2 _ with
                            | error e => rw [hw2] at hwg; cases hwg
                            | ok x2 =>
                                obtain ⟨d2, p2, a2⟩ := x2
                                have h2 : d2 = ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩ ∧
                                    p2 = encHiding sg.core.hOpen ∧ a2 = encHiding close ++ endTag.toList := by
                                  unfold wgPre at hw2; simp only [groupAt, Bind.bind, Except.bind] at hw2
                                  cases hb2 : groupBound ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩ with
                                  | error e => rw [hb2] at hw2; cases hw2
                                  | ok ext2 =>
                                      rw [hb2] at hw2; dsimp only at hw2
                                      have hext2 := jOutColumnsLimit_val_vh _ _ _ ext2 hb2
                                      have hhl : (encHiding sg.core.hOpen).length = (g.g.hGroups + 1) * g.g.blk.vec * 16 + ext2 := by
                                        unfold encHiding; rw [← List.append_assoc, List.length_append, encHiding_clear_len_vh _ _ _ _ hHH,
                                          encCols_len_vh g.g.hRows g.g.blk.path sg.core.hOpen.columns
                                            (fun c hc => ⟨(hHH.2.2.2.2 c hc).2.1, (hHH.2.2.2.2 c hc).2.2⟩),
                                          hHH.2.2.2.1, hext2]; dsimp only; ring
                                      rw [jTake_append_vh _ _ hhl] at hw2
                                      obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hw2); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                                      exact ⟨rfl, rfl, rfl⟩
                                obtain ⟨rfl, rfl, rfl⟩ := h2
                                rw [hw2] at hwg; unfold B1SlotLoop.ebindC at hwg; rw [run_bindC] at hwg
                                cases hgp2 : (groupPackT lo tag _ (encHiding sg.core.hOpen) cL _ _).run G with
                                | error e => rw [hgp2] at hwg; cases hwg
                                | ok cH =>
                                    have hgp2' := hgp2
                                    rw [show encHiding sg.core.hOpen = (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) ++
                                        sg.core.hOpen.columns.flatMap encColumn from by simp only [encHiding, List.append_assoc]] at hgp2'
                                    obtain ⟨rH, compH, h32H, hpkH, hcH⟩ := groupPackT_ok_split lo G tag _ _ sg.core.hOpen.columns
                                      cL _ _ cH (encHiding_clear_len_vh _ _ _ _ hHH) hgp2'
                                    rw [hgp2, run_bindC, writeGroupsT] at hwg
                                    cases hw3 : wgPre g 3 _ with
                                    | error e => rw [hw3] at hwg; cases hwg
                                    | ok x3 =>
                                        obtain ⟨d3, p3, a3⟩ := x3
                                        have h3 : d3 = ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ ∧
                                            p3 = encHiding close ∧ a3 = endTag.toList := by
                                          unfold wgPre at hw3; simp only [groupAt, hgc, Bind.bind, Except.bind] at hw3
                                          cases hb3 : groupBound ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ with
                                          | error e => rw [hb3] at hw3; cases hw3
                                          | ok ext3 =>
                                              rw [hb3] at hw3; dsimp only at hw3
                                              have hext3 := jOutColumnsLimit_val_vh _ _ _ ext3 hb3
                                              have htl : (encHiding close).length = (kT + 1) * dT.vec * 16 + ext3 := by
                                                unfold encHiding; rw [← List.append_assoc, List.length_append, encHiding_clear_len_vh _ _ _ _ hHT,
                                                  encCols_len_vh rT dT.path close.columns
                                                    (fun c hc => ⟨(hHT.2.2.2.2 c hc).2.1, (hHT.2.2.2.2 c hc).2.2⟩),
                                                  hHT.2.2.2.1, hext3]; dsimp only; ring
                                              rw [jTake_append_vh _ _ htl] at hw3
                                              obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hw3); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                                              exact ⟨rfl, rfl, rfl⟩
                                        obtain ⟨rfl, rfl, rfl⟩ := h3
                                        rw [hw3] at hwg; unfold B1SlotLoop.ebindC at hwg; rw [run_bindC] at hwg
                                        cases hgp3 : (groupPackT lo tag _ (encHiding close) cL _ _).run G with
                                        | error e => rw [hgp3] at hwg; cases hwg
                                        | ok cT =>
                                            have hgp3' := hgp3
                                            rw [show encHiding close = (close.groupVecs.flatMap encFp2s ++ encFp2s close.proxVec) ++
                                                close.columns.flatMap encColumn from by simp only [encHiding, List.append_assoc]] at hgp3'
                                            obtain ⟨rT', compT, h32T, hpkT, hcT⟩ := groupPackT_ok_split lo G tag _ _ close.columns
                                              cL _ _ cT (encHiding_clear_len_vh _ _ _ _ hHT) hgp3'
                                            rw [hgp3, run_bindC, writeGroupsT, b1_run_ret] at hwg
                                            simp only [b1_run_ret, List.append_nil] at hwg
                                            cases Except.ok.inj hwg
                                            exact ⟨rM, rA, rH, rT', compM, compA, compH, compT, h32M, h32A, h32H, h32T,
                                              hpkM, hpkA, hpkH, hpkT, by rw [hcM, hcA, hcH, hcT], rfl⟩
          obtain ⟨rM, rA, rH, rT', compM, compA, compH, compT, h32M, h32A, h32H, h32T,
            hpkM, hpkA, hpkH, hpkT, hpk1, hpk2⟩ := hwg_split
          -- Unpack eiPost
          unfold QLEmit.eiPost at hencIn
          rw [hpk2] at hencIn
          have htk32 : jTake 32 endTag.toList = .ok (endTag.toList, []) := by
            have := jTake_append_vh endTag.toList [] endTag.2; rwa [List.append_nil] at this
          simp only [Bind.bind, Except.bind, htk32, List.isEmpty_nil, Bool.not_true, Bool.false_or,
            decide_eq_true_eq] at hencIn
          by_cases hlim : jInWireLimit g < (InWire.inEnvelope header body pk.1 endTag.toList jroot).length
          · rw [ite_eq_left hlim] at hencIn; cases hencIn
          rw [ite_eq_right hlim] at hencIn
          have hbytes : bytes = header ++ jroot.toList ++ body ++ pk.1 ++ endTag.toList :=
            (Except.ok.inj hencIn).symm
          -- Prepare the 4 qvRestoreT honesty + exact-recovery facts
          set cA_bytes := sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec ++ leBytes 4 compA.length ++ compA
          set cH_bytes := sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec ++ leBytes 4 compH.length ++ compH
          set cT_bytes := close.groupVecs.flatMap encFp2s ++ encFp2s close.proxVec ++ leBytes 4 compT.length ++ compT
          have hqM := qvRestoreT_honest_and_ok lo G tag ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ 12 TM cL inE.inCI.offM
            log hcM h64 hlogM hDM sg.core.maskOpen.columns hCS.2.2.2.2.1 (fun x _ => hrowsM x.j) (fun x _ => hcanM x.j) hokM
            (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) compM (cA_bytes ++ cH_bytes ++ cT_bytes ++ endTag.toList)
            (2 * g.g.maskVec * 16) (encMask_clear_len_vh g.g sg.core hCS) h32M rM sg.core.maskRoot hpkM
          have hqA := qvRestoreT_honest_and_ok lo G tag ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ depthAH TA cL inE.inCI.offA
            log hcA h64 hlogA hDAH sg.core.aOpen.columns hHA.2.2.2.1 (fun x _ => hrowsA x.j) (fun x _ => hcanA x.j) hokA
            (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) compA (cH_bytes ++ cT_bytes ++ endTag.toList)
            ((g.g.aGroups + 1) * g.g.blk.vec * 16) (encHiding_clear_len_vh _ _ _ _ hHA) h32A rA sg.core.aRoot hpkA
          have hqH := qvRestoreT_honest_and_ok lo G tag ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ depthAH TH cL inE.inCI.offH
            log hcH h64 hlogH hDAH sg.core.hOpen.columns hHH.2.2.2.1 (fun x _ => hrowsH x.j) (fun x _ => hcanH x.j) hokH
            (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) compH (cT_bytes ++ endTag.toList)
            ((g.g.hGroups + 1) * g.g.blk.vec * 16) (encHiding_clear_len_vh _ _ _ _ hHH) h32H rH sg.core.hRoot hpkH
          have hqT := qvRestoreT_honest_and_ok lo G tag ⟨dT.checks, rT, dT.path⟩ depthTok TT cL offTok
            log hcT h64 hlogT (hDTok dT kT rT hgc).1 close.columns hHT.2.2.2.1 (fun x _ => hrowsT dT kT rT hgc x.j)
            (fun x _ => hcanT x.j) hokT (close.groupVecs.flatMap encFp2s ++ encFp2s close.proxVec) compT endTag.toList
            ((kT + 1) * dT.vec * 16) (encHiding_clear_len_vh _ _ _ _ hHT) h32T rT' incoming hpkT
          have hrdH : rdJHeader (blocks + 2) 0 binding start bytes =
              .ok ((), jroot.toList ++ (body ++ (pk.1 ++ endTag.toList))) := by
            have hb' : bytes = ZK60.J.Blk.jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat (blocks + 2)) ++
                (le64 (UInt64.ofNat 0) ++ (start.toList ++ (jroot.toList ++ (body ++ (pk.1 ++ endTag.toList))))))) := by
              rw [hbytes, hhead, hgeom'.1, hgeom'.2.1, hgeom'.2.2.1]; simp only [segments, List.append_assoc]
            rw [hb']; exact rdJHeader_enc (blocks + 2) 0 binding start _ (by omega)
          have hgr0 : ∀ raw, groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
              0 sg.core.maskRoot.toList raw =
              qvRestoreT (2 * g.g.maskVec * 16) (jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath)
                (expPs cL (2 ^ 12) inE.inCI.offM ((tableTreeOC lo tag 12 TM).run G) (sg.core.maskOpen.columns.map (·.j)) 12)
                (expandOCR lo tag ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ sg.core.maskRoot) raw := fun raw => by
            unfold groupReadT; simp only [groupAt, digOf?_toList, inDecPs, hlvM, hposM]; rfl
          have hgr1 : ∀ raw, groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
              1 sg.core.aRoot.toList raw =
              qvRestoreT ((g.g.aGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path)
                (expPs cL (2 ^ depthAH) inE.inCI.offA ((tableTreeOC lo tag depthAH TA).run G) (sg.core.aOpen.columns.map (·.j)) depthAH)
                (expandOCR lo tag ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ sg.core.aRoot) raw := fun raw => by
            unfold groupReadT; simp only [groupAt, digOf?_toList, inDecPs, hlvA, hposA]; rfl
          have hgr2 : ∀ raw, groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
              2 sg.core.hRoot.toList raw =
              qvRestoreT ((g.g.hGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path)
                (expPs cL (2 ^ depthAH) inE.inCI.offH ((tableTreeOC lo tag depthAH TH).run G) (sg.core.hOpen.columns.map (·.j)) depthAH)
                (expandOCR lo tag ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ sg.core.hRoot) raw := fun raw => by
            unfold groupReadT; simp only [groupAt, digOf?_toList, inDecPs, hlvH, hposH]; rfl
          have hgr3 : ∀ raw, groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE)
              3 incoming.toList raw =
              qvRestoreT ((kT + 1) * dT.vec * 16) (jOutColumnsLimit dT.checks rT dT.path)
                (expPs cL (2 ^ depthTok) offTok ((tableTreeOC lo tag depthTok TT).run G) (close.columns.map (·.j)) depthTok)
                (expandOCR lo tag ⟨dT.checks, rT, dT.path⟩ incoming) raw := fun raw => by
            unfold groupReadT; simp only [groupAt, hgc, digOf?_toList, inDecPs, hposT]; rfl
          have hpk_assoc : pk.1 ++ endTag.toList =
              (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) ++ leBytes 4 compM.length ++ compM ++
                (cA_bytes ++ cH_bytes ++ cT_bytes ++ endTag.toList) := by
            rw [hpk1]; simp only [cA_bytes, cH_bytes, cT_bytes, List.append_assoc]
          have hca_assoc : cA_bytes ++ cH_bytes ++ cT_bytes ++ endTag.toList =
              (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) ++ leBytes 4 compA.length ++ compA ++
                (cH_bytes ++ cT_bytes ++ endTag.toList) := by simp only [cA_bytes, cH_bytes, cT_bytes, List.append_assoc]
          have hch_assoc : cH_bytes ++ cT_bytes ++ endTag.toList =
              (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) ++ leBytes 4 compH.length ++ compH ++
                (cT_bytes ++ endTag.toList) := by simp only [cH_bytes, cT_bytes, List.append_assoc]
          have hct_assoc : cT_bytes ++ endTag.toList =
              (close.groupVecs.flatMap encFp2s ++ encFp2s close.proxVec) ++ leBytes 4 compT.length ++ compT ++
                endTag.toList := by simp only [cT_bytes, List.append_assoc]
          have hdec_opens :
              Honest G (decOpensT (groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE))
                0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList, incoming.toList]
                (pk.1 ++ endTag.toList)) log ∧
              ∀ po, (decOpensT (groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE))
                0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList, incoming.toList]
                (pk.1 ++ endTag.toList)).run G = .ok po →
                po = (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++ encHiding close)),
                  endTag.toList) := by
            refine ⟨?_, fun po hpo => ?_⟩
            · rw [decOpensT, hpk_assoc, hgr0]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqM.1 fun p0 hp0 => ?_
              rw [hqM.2 p0 hp0]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_groupReadT lo G tag g _) _ _ _) ?_
                fun _ _ => trivial
              rw [decOpensT, hca_assoc, hgr1]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqA.1 fun p1 hp1 => ?_
              rw [hqA.2 p1 hp1]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_groupReadT lo G tag g _) _ _ _) ?_
                fun _ _ => trivial
              rw [decOpensT, hch_assoc, hgr2]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqH.1 fun p2 hp2 => ?_
              rw [hqH.2 p2 hp2]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_groupReadT lo G tag g _) _ _ _) ?_
                fun _ _ => trivial
              rw [decOpensT, hct_assoc, hgr3]
              refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqT.1 fun p3 hp3 => ?_
              rw [hqT.2 p3 hp3]
              exact honest_ebind0 G _ _ log rfl trivial fun _ _ => trivial
            · rw [decOpensT, hpk_assoc, hgr0, run_ebind0] at hpo
              cases hp0 : (qvRestoreT (2 * g.g.maskVec * 16) _ _ _ _).run G with
              | error e => rw [hp0] at hpo; cases hpo
              | ok p0 =>
                  rw [hp0, hqM.2 p0 hp0] at hpo; dsimp only at hpo
                  rw [run_ebind0, decOpensT, hca_assoc, hgr1, run_ebind0] at hpo
                  cases hp1 : (qvRestoreT ((g.g.aGroups + 1) * g.g.blk.vec * 16) _ _ _ _).run G with
                  | error e => rw [hp1] at hpo; cases hpo
                  | ok p1 =>
                      rw [hp1, hqA.2 p1 hp1] at hpo; dsimp only at hpo
                      rw [run_ebind0, decOpensT, hch_assoc, hgr2, run_ebind0] at hpo
                      cases hp2 : (qvRestoreT ((g.g.hGroups + 1) * g.g.blk.vec * 16) _ _ _ _).run G with
                      | error e => rw [hp2] at hpo; cases hpo
                      | ok p2 =>
                          rw [hp2, hqH.2 p2 hp2] at hpo; dsimp only at hpo
                          rw [run_ebind0, decOpensT, hct_assoc, hgr3, run_ebind0] at hpo
                          cases hp3 : (qvRestoreT ((kT + 1) * dT.vec * 16) _ _ _ _).run G with
                          | error e => rw [hp3] at hpo; cases hpo
                          | ok p3 =>
                              rw [hp3, hqT.2 p3 hp3] at hpo; dsimp only at hpo
                              rw [run_ebind0, decOpensT, b1_run_ret] at hpo
                              simp only [b1_run_ret, List.append_nil] at hpo
                              rw [← Except.ok.inj hpo]
                              simp only [encMask, encHiding, List.append_assoc]
          have hlim_b : ¬ jInWireLimit g < bytes.length := by rw [hbytes]; exact hlim
          have hgeom_nf : ¬ jInWireGeomOk g = false := by rw [hgeom]; decide
          unfold decodeInT
          rw [ite_eq_right hgeom_nf, ite_eq_right hlim_b]
          refine ⟨?_, fun res hres => ?_⟩
          · refine honest_bind0 G _ _ log ?_ ?_ trivial
            · exact B1Verify.rlog_ebind0 G _ _ rfl fun _ => B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                B1Verify.rlog_ebind0 G _ _ rfl fun _ => B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                B1Verify.rlog_ebind0 G _ _ rfl fun _ => B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                B1Verify.rlog_ebind0 G _ _ (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_groupReadT lo G tag g _) _ _ _) fun _ => rfl
            · refine honest_ebind0 G _ _ log rfl trivial fun hr hhr => ?_
              rw [b1_run_ret, hrdH] at hhr; cases Except.ok.inj hhr
              refine honest_ebind0 G _ _ log rfl trivial fun p0 hp0 => ?_
              rw [b1_run_ret, jTake_append_vh jroot.toList _ jroot.2] at hp0; cases Except.ok.inj hp0
              refine honest_ebind0 G _ _ log rfl trivial fun jr hjr => ?_
              rw [b1_run_ret, jDigOf_toList] at hjr; cases Except.ok.inj hjr
              refine honest_ebind0 G _ _ log rfl trivial fun p1 hp1 => ?_
              rw [b1_run_ret, jTake_append_vh body _ (hbody ▸ hbody_len)] at hp1; cases Except.ok.inj hp1
              refine honest_ebind0 G _ _ log rfl trivial fun pa hpa => ?_
              rw [b1_run_ret, hbody, jTake_append_vh sg.core.aRoot.toList _ sg.core.aRoot.2] at hpa; cases Except.ok.inj hpa
              refine honest_ebind0 G _ _ log rfl trivial fun ph hph => ?_
              rw [b1_run_ret, jTake_append_vh sg.core.hRoot.toList _ sg.core.hRoot.2] at hph; cases Except.ok.inj hph
              refine honest_ebind0 G _ _ log rfl trivial fun pm hpm => ?_
              rw [b1_run_ret, jTake_append_vh sg.core.maskRoot.toList _ sg.core.maskRoot.2] at hpm; cases Except.ok.inj hpm
              exact honest_ebind0 G _ _ log
                (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_groupReadT lo G tag g _) _ _ _) hdec_opens.1 fun _ _ => trivial
          · simp only [run_bind0, run_ebind0, b1_run_ret, hrdH, jTake_append_vh jroot.toList _ jroot.2, jDigOf_toList,
              jTake_append_vh body _ (hbody ▸ hbody_len)] at hres
            simp only [hbody, jTake_append_vh sg.core.aRoot.toList _ sg.core.aRoot.2,
              jTake_append_vh sg.core.hRoot.toList _ sg.core.hRoot.2,
              jTake_append_vh sg.core.maskRoot.toList _ sg.core.maskRoot.2] at hres
            cases hpo : (decOpensT (groupReadT lo tag g (inDecPs cL depthAH depthTok offTok ((tableTreeOC lo tag depthTok TT).run G) inE))
                0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList, incoming.toList]
                (pk.1 ++ endTag.toList)).run G with
            | error e => simp only [hpo, Except.toOption] at hres; cases hres
            | ok po =>
                rw [hpo, hdec_opens.2 po hpo] at hres; dsimp only at hres
                simp only [Bind.bind, Except.bind, htk32, ne_eq, not_true_eq_false, ↓reduceIte] at hres
                have htake : bytes.take ZK60.J.Blk.runHeader = header := by
                  rw [hbytes, List.append_assoc, List.append_assoc, List.append_assoc,
                    List.take_left' (hhead ▸ hhdr_len)]
                have hrec : bytes.take ZK60.J.Blk.runHeader ++
                    (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot)) ++
                    (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++ encHiding close)) ++
                      endTag.toList)) = encStage g binding start sg endTag := by
                  rw [htake, hhead, henc_eq]; simp only [List.append_assoc]
                rw [hrec] at hres
                cases hds : decodeStage g binding start (encStage g binding start sg endTag) with
                | error e => rw [hds] at hres; cases hres
                | ok dr =>
                    obtain ⟨dsg, dend⟩ := dr
                    rw [hds] at hres; dsimp only at hres
                    have hmag : g.magic.length = 8 := by rw [hgeom'.2.2.1]; rfl
                    have hcl : List.Forall₂ (fun c o => HidingShape c.1 c.2.1 c.2.2 o ∧ c.1.encCols ≤ 2 ^ 64) g.closes sg.closes := by
                      rw [hgc, hcls]; exact List.Forall₂.cons ⟨hHT, (hDTok dT kT rT hgc).2⟩ .nil
                    obtain ⟨rfl, rfl⟩ := decodeStage_of_enc_ok g binding start endTag dend sg dsg hmag hgt hdom henc
                      hCS hbNone hgeom'.2.2.2.1 hcl hds
                    exact (Option.some.inj hres).symm

/-- **OUT-C frame decoder honesty and exact recovery** (zero canonicality premise). -/
theorem decodeOutT_honest_and_ok {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : StageGeom) (J : JointGeo) (sg : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig)
    (cL depthAH c : ℕ) (TM TA TH : Table) (outE : OutEmitI) (bytes : List UInt8) (log : List (QB L))
    (h64 : 64 ≤ L) (hval : InWire.validateStageWireShape g sg = .ok ())
    (hposM : outE.posM = sg.core.maskOpen.columns.map (·.j))
    (hposA : outE.posA = sg.core.aOpen.columns.map (·.j))
    (hposH : outE.posH = sg.core.hOpen.columns.map (·.j))
    (hlvM : outE.outCI.lvM = (tableTreeOC lo tag 12 TM).run G)
    (hlvA : outE.outCI.lvA = (tableTreeOC lo tag depthAH TA).run G)
    (hlvH : outE.outCI.lvH = (tableTreeOC lo tag depthAH TH).run G)
    (hDM : g.g.maskPath = 12) (hDAH : g.g.blk.path = depthAH)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (TM.cols i) (TM.salts i))).length = cL)
    (hcA : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hcH : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (hlogM : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 TM))[x]? = some q → log[outE.outCI.offM + x]? = some q)
    (hlogA : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TA))[x]? = some q → log[outE.outCI.offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TH))[x]? = some q → log[outE.outCI.offH + x]? = some q)
    (hrowsM : ∀ j, (TM.cols j).length = g.g.mRows) (hcanM : ∀ j, ∀ w ∈ TM.cols j, w.Canon)
    (hrowsA : ∀ j, (TA.cols j).length = g.g.aRows) (hcanA : ∀ j, ∀ w ∈ TA.cols j, w.Canon)
    (hrowsH : ∀ j, (TH.cols j).length = g.g.hRows) (hcanH : ∀ j, ∀ w ∈ TH.cols j, w.Canon)
    (hokM : ∀ x ∈ sg.core.maskOpen.columns, PcsColOk 12 TM ((tableTreeOC lo tag 12 TM).run G) (x.j, x.col, x.salt, x.path))
    (hokA : ∀ x ∈ sg.core.aOpen.columns, PcsColOk depthAH TA ((tableTreeOC lo tag depthAH TA).run G) (x.j, x.col, x.salt, x.path))
    (hokH : ∀ x ∈ sg.core.hOpen.columns, PcsColOk depthAH TH ((tableTreeOC lo tag depthAH TH).run G) (x.j, x.col, x.salt, x.path))
    (hencOut : (encodeJOutT lo tag g J sg jointBytes binding start endTag cL
      (B1Emit.outGrpInfo depthAH outE.outCI sg) c).run G = .ok bytes) :
    Honest G (decodeOutT lo tag g J (outDecPs cL depthAH outE) bytes binding start) log ∧
    ∀ res, (decodeOutT lo tag g J (outDecPs cL depthAH outE) bytes binding start).run G = some res →
      res.1 = sg ∧ decodeJAttachment J jointBytes = .ok res.2.1 ∧ res.2.2 = endTag := by
  obtain ⟨hgt, hCS, _, hBR⟩ := validate_shape g sg hval
  have hHA : HidingShape g.g.blk g.g.aGroups g.g.aRows sg.core.aOpen := by
    have h := hCS.2.2.2.2.2.2.1 sg.core.aOpen (by simp)
    exact ⟨hCS.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
      ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.1 col hc, (h.2.2.2 col hc).2⟩⟩
  have hHH : HidingShape g.g.blk g.g.hGroups g.g.hRows sg.core.hOpen := by
    have h := hCS.2.2.2.2.2.2.1 sg.core.hOpen (by simp)
    exact ⟨hCS.2.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
      ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.2 col hc, (h.2.2.2 col hc).2⟩⟩
  unfold encodeJOutT at hencOut
  cases hej : ejPre g J sg jointBytes binding start endTag with
  | error e => rw [hej] at hencOut; cases hencOut
  | ok x =>
      obtain ⟨leading, m⟩ := x
      rw [hej] at hencOut; dsimp only at hencOut
      have hpre : jOutWireGeomOk g = true ∧ sg.bRoot = none ∧ sg.closes = [] ∧
          jointBytes.length = jointWireLen J ∧
          g.total = segments ∧ g.index = outIndex ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false ∧ g.closes = [] := by
        unfold ejPre at hej
        by_cases h1 : (!jOutWireGeomOk g) = true
        · rw [ite_eq_left h1] at hej; cases hej
        rw [ite_eq_right h1] at hej
        by_cases h2 : (sg.bRoot.isSome || !sg.closes.isEmpty) = true
        · rw [ite_eq_left h2] at hej; cases hej
        rw [ite_eq_right h2] at hej
        by_cases h3 : jointBytes.length ≠ jointWireLen J
        · rw [ite_eq_left h3] at hej; cases hej
        have hgo : jOutWireGeomOk g = true := by simpa using h1
        have hgo' : (g.total = segments ∧ g.index = outIndex ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false) ∧
            g.closes.isEmpty = true := by
          unfold jOutWireGeomOk at hgo
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo
          exact hgo
        have hbN : sg.bRoot = none := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h2
          cases hb : sg.bRoot <;> simp_all
        have hcN : sg.closes = [] := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h2
          cases hc : sg.closes <;> simp_all
        have hgcN : g.closes = [] := by cases hc : g.closes <;> simp_all
        exact ⟨hgo, hbN, hcN, Classical.not_not.mp h3, hgo'.1.1, hgo'.1.2.1, hgo'.1.2.2.1, hgo'.1.2.2.2, hgcN⟩
      obtain ⟨hgo, hbNone, hclsNil, hjlen, htot, hidx, hmagEq, hgb, hgcNil⟩ := hpre
      have hsl_len : (sg.core.slots.flatMap encSlot).length = g.g.slotsLen :=
        encSlots_len_vh sg.core.slots g.g.slots g.g.terms hCS.1 hgt hCS.2.1
      have hhdr_len : (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
          (le64 (UInt64.ofNat g.index) ++ start.toList)))).length = ZK60.J.Blk.runHeader := by
        rw [hmagEq]; simp [ZK60.J.Blk.jMagic, ZK60.J.Blk.runHeader, le64_length]
      have hbody_len : (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++
          sg.core.slots.flatMap encSlot))).length = jOutWirePrefix g - ZK60.J.Blk.runHeader := by
        simp only [List.length_append, List.Vector.toList_length, hsl_len, jOutWirePrefix]; omega
      have hlead_len : ((g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
          (le64 (UInt64.ofNat g.index) ++ start.toList)))) ++
          (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++
            sg.core.slots.flatMap encSlot)))).length = jOutWirePrefix g := by
        rw [List.length_append, hhdr_len, hbody_len]; unfold jOutWirePrefix; omega
      have henc_eq : encStage g binding start sg endTag =
          ((g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ start.toList)))) ++
           (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot)))) ++
          (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++ endTag.toList))) := by
        unfold encStage encCore; rw [hbNone, hclsNil]
        simp only [encOpt, List.flatMap_nil, List.nil_append, List.append_assoc]
      have hmlen : (encMask sg.core.maskOpen).length = g.g.maskLen := by
        unfold encMask Geom.maskLen
        rw [← List.append_assoc, List.length_append, encMask_clear_len_vh g.g sg.core hCS,
          encCols_len_vh g.g.mRows g.g.maskPath sg.core.maskOpen.columns
            (fun c hc => ⟨(hCS.2.2.2.2.2.1 c hc).2.1, (hCS.2.2.2.2.2.1 c hc).2.2⟩), hCS.2.2.2.2.1]; ring
      have halen : (encHiding sg.core.aOpen).length = g.g.blk.openingLen g.g.aGroups g.g.aRows := by
        unfold encHiding Dim.openingLen
        rw [← List.append_assoc, List.length_append, encHiding_clear_len_vh _ _ _ _ hHA,
          encCols_len_vh g.g.aRows g.g.blk.path sg.core.aOpen.columns
            (fun c hc => ⟨(hHA.2.2.2.2 c hc).2.1, (hHA.2.2.2.2 c hc).2.2⟩), hHA.2.2.2.1]; ring
      have hhlen : (encHiding sg.core.hOpen).length = g.g.blk.openingLen g.g.hGroups g.g.hRows := by
        unfold encHiding Dim.openingLen
        rw [← List.append_assoc, List.length_append, encHiding_clear_len_vh _ _ _ _ hHH,
          encCols_len_vh g.g.hRows g.g.blk.path sg.core.hOpen.columns
            (fun c hc => ⟨(hHH.2.2.2.2 c hc).2.1, (hHH.2.2.2.2 c hc).2.2⟩), hHH.2.2.2.1]; ring
      have hsplit : leading.1 = (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
            (le64 (UInt64.ofNat g.index) ++ start.toList)))) ++
            (sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot))) ∧
          m.1 = encMask sg.core.maskOpen ∧
          m.2 = encHiding sg.core.aOpen ++ (encHiding sg.core.hOpen ++ endTag.toList) := by
        unfold ejPre at hej
        rw [hgo, hbNone, hclsNil] at hej
        simp only [Bool.not_true, Bool.false_eq_true, Option.isSome_none, List.isEmpty_nil, Bool.or_self,
          ↓reduceIte, hjlen, ne_eq, not_true_eq_false] at hej
        by_cases hlen : (encStage g binding start sg endTag).length ≠ g.len
        · rw [ite_eq_left hlen] at hej; cases hej
        rw [ite_eq_right hlen, henc_eq] at hej
        simp only [Bind.bind, Except.bind, pure, Except.pure, jTake_append_vh _ _ hlead_len, jTake_append_vh _ _ hmlen] at hej
        obtain ⟨hl, hm⟩ := Prod.mk.inj (Except.ok.inj hej)
        rw [← hl, ← hm]
        exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hlead, hm1, hm2⟩ := hsplit
      unfold B1SlotLoop.ebindC at hencOut
      rw [run_bindC, hm1] at hencOut
      cases hcm : (packOutT lo tag g 0 (encMask sg.core.maskOpen) cL _ c).run G with
      | error e => rw [hcm] at hencOut; cases hencOut
      | ok cm =>
          have hcm' := hcm
          rw [show encMask sg.core.maskOpen = (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) ++
              sg.core.maskOpen.columns.flatMap encColumn from by simp only [encMask, List.append_assoc]] at hcm'
          obtain ⟨rM, compM, h32M, hpkM, hcm_eq⟩ := packOutT_ok_split lo G tag g 0
            ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ (2 * g.g.maskVec * 16) _ sg.core.maskOpen.columns
            cL _ c cm rfl rfl (encMask_clear_len_vh g.g sg.core hCS) hcm'
          rw [hcm, hm2, jTake_append_vh _ _ halen] at hencOut; dsimp only at hencOut
          rw [run_bindC] at hencOut
          cases hca : (packOutT lo tag g 1 (encHiding sg.core.aOpen) cL _ _).run G with
          | error e => rw [hca] at hencOut; cases hencOut
          | ok ca =>
              have hca' := hca
              rw [show encHiding sg.core.aOpen = (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) ++
                  sg.core.aOpen.columns.flatMap encColumn from by simp only [encHiding, List.append_assoc]] at hca'
              obtain ⟨rA, compA, h32A, hpkA, hca_eq⟩ := packOutT_ok_split lo G tag g 1
                ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ ((g.g.aGroups + 1) * g.g.blk.vec * 16) _ sg.core.aOpen.columns
                cL _ _ ca rfl rfl (encHiding_clear_len_vh _ _ _ _ hHA) hca'
              rw [hca, jTake_append_vh _ _ hhlen] at hencOut; dsimp only at hencOut
              rw [run_bindC] at hencOut
              cases hch : (packOutT lo tag g 2 (encHiding sg.core.hOpen) cL _ _).run G with
              | error e => rw [hch] at hencOut; cases hencOut
              | ok ch =>
                  have hch' := hch
                  rw [show encHiding sg.core.hOpen = (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) ++
                      sg.core.hOpen.columns.flatMap encColumn from by simp only [encHiding, List.append_assoc]] at hch'
                  obtain ⟨rH, compH, h32H, hpkH, hch_eq⟩ := packOutT_ok_split lo G tag g 2
                    ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ ((g.g.hGroups + 1) * g.g.blk.vec * 16) _ sg.core.hOpen.columns
                    cL _ _ ch rfl rfl (encHiding_clear_len_vh _ _ _ _ hHH) hch'
                  rw [hch, b1_run_ret] at hencOut
                  unfold QLEmitOut.ejPost at hencOut
                  have htk32 : jTake 32 endTag.toList = .ok (endTag.toList, []) := by
                    have := jTake_append_vh endTag.toList [] endTag.2; rwa [List.append_nil] at this
                  simp only [Bind.bind, Except.bind, htk32, List.isEmpty_nil, Bool.not_true, Bool.false_or,
                    decide_eq_true_eq] at hencOut
                  by_cases hlim : jOutWireLimit g J < (leading.1 ++ cm ++ ca ++ ch ++ jointBytes ++ endTag.toList).length
                  · rw [ite_eq_left hlim] at hencOut; cases hencOut
                  rw [ite_eq_right hlim] at hencOut
                  have hbytes : bytes = leading.1 ++ cm ++ ca ++ ch ++ jointBytes ++ endTag.toList :=
                    (Except.ok.inj hencOut).symm
                  -- Prepare the 3 qvRestoreT honesty + exact-recovery facts
                  have hqM := qvRestoreT_honest_and_ok lo G tag ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ 12 TM cL outE.outCI.offM
                    log hcM h64 hlogM hDM sg.core.maskOpen.columns hCS.2.2.2.2.1 (fun x _ => hrowsM x.j) (fun x _ => hcanM x.j) hokM
                    (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) compM (ca ++ ch ++ jointBytes ++ endTag.toList)
                    (2 * g.g.maskVec * 16) (encMask_clear_len_vh g.g sg.core hCS) h32M rM sg.core.maskRoot hpkM
                  have hqA := qvRestoreT_honest_and_ok lo G tag ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ depthAH TA cL outE.outCI.offA
                    log hcA h64 hlogA hDAH sg.core.aOpen.columns hHA.2.2.2.1 (fun x _ => hrowsA x.j) (fun x _ => hcanA x.j) hokA
                    (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) compA (ch ++ jointBytes ++ endTag.toList)
                    ((g.g.aGroups + 1) * g.g.blk.vec * 16) (encHiding_clear_len_vh _ _ _ _ hHA) h32A rA sg.core.aRoot hpkA
                  have hqH := qvRestoreT_honest_and_ok lo G tag ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ depthAH TH cL outE.outCI.offH
                    log hcH h64 hlogH hDAH sg.core.hOpen.columns hHH.2.2.2.1 (fun x _ => hrowsH x.j) (fun x _ => hcanH x.j) hokH
                    (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) compH (jointBytes ++ endTag.toList)
                    ((g.g.hGroups + 1) * g.g.blk.vec * 16) (encHiding_clear_len_vh _ _ _ _ hHH) h32H rH sg.core.hRoot hpkH
                  set body := sg.core.aRoot.toList ++ (sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot))
                  have hrdH : rdJHeader (blocks + 2) outIndex binding start bytes =
                      .ok ((), body ++ (cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))))) := by
                    have hb' : bytes = ZK60.J.Blk.jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat (blocks + 2)) ++
                        (le64 (UInt64.ofNat outIndex) ++ (start.toList ++
                          (body ++ (cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))))))))) := by
                      rw [hbytes, hlead, htot, hidx, hmagEq]; simp only [segments, body, List.append_assoc]
                    rw [hb']; exact rdJHeader_enc (blocks + 2) outIndex binding start _ (by decide)
                  have hor0 : ∀ raw, outReadT lo tag g (outDecPs cL depthAH outE) 0 sg.core.maskRoot.toList raw =
                      qvRestoreT (2 * g.g.maskVec * 16) (jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath)
                        (expPs cL (2 ^ 12) outE.outCI.offM ((tableTreeOC lo tag 12 TM).run G) (sg.core.maskOpen.columns.map (·.j)) 12)
                        (expandOCR lo tag ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ sg.core.maskRoot) raw := fun raw => by
                    unfold outReadT; simp only [outDecPs, hlvM, hposM]
                    congr 1; funext w; unfold ZK60.Lib.SegmentRun.JPrivacy.QLVDec.expandOutOCR
                    simp only [outColumns, digOf?_toList]
                  have hor1 : ∀ raw, outReadT lo tag g (outDecPs cL depthAH outE) 1 sg.core.aRoot.toList raw =
                      qvRestoreT ((g.g.aGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path)
                        (expPs cL (2 ^ depthAH) outE.outCI.offA ((tableTreeOC lo tag depthAH TA).run G) (sg.core.aOpen.columns.map (·.j)) depthAH)
                        (expandOCR lo tag ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ sg.core.aRoot) raw := fun raw => by
                    unfold outReadT; simp only [outDecPs, hlvA, hposA]
                    congr 1; funext w; unfold ZK60.Lib.SegmentRun.JPrivacy.QLVDec.expandOutOCR
                    simp only [outColumns, digOf?_toList]
                  have hor2 : ∀ raw, outReadT lo tag g (outDecPs cL depthAH outE) 2 sg.core.hRoot.toList raw =
                      qvRestoreT ((g.g.hGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path)
                        (expPs cL (2 ^ depthAH) outE.outCI.offH ((tableTreeOC lo tag depthAH TH).run G) (sg.core.hOpen.columns.map (·.j)) depthAH)
                        (expandOCR lo tag ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ sg.core.hRoot) raw := fun raw => by
                    unfold outReadT; simp only [outDecPs, hlvH, hposH]
                    congr 1; funext w; unfold ZK60.Lib.SegmentRun.JPrivacy.QLVDec.expandOutOCR
                    simp only [outColumns, digOf?_toList]
                  have hcm_a : cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))) =
                      (encFp2s sg.core.maskOpen.q ++ encFp2s sg.core.maskOpen.prox) ++ leBytes 4 compM.length ++ compM ++
                        (ca ++ ch ++ jointBytes ++ endTag.toList) := by rw [hcm_eq]; simp only [List.append_assoc]
                  have hca_a : ca ++ ch ++ jointBytes ++ endTag.toList =
                      (sg.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.aOpen.proxVec) ++ leBytes 4 compA.length ++ compA ++
                        (ch ++ jointBytes ++ endTag.toList) := by rw [hca_eq]; simp only [List.append_assoc]
                  have hch_a : ch ++ jointBytes ++ endTag.toList =
                      (sg.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s sg.core.hOpen.proxVec) ++ leBytes 4 compH.length ++ compH ++
                        (jointBytes ++ endTag.toList) := by rw [hch_eq]; simp only [List.append_assoc]
                  have hdec_opens :
                      Honest G (decOpensT (outReadT lo tag g (outDecPs cL depthAH outE))
                        0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList]
                        (cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))))) log ∧
                      ∀ po, (decOpensT (outReadT lo tag g (outDecPs cL depthAH outE))
                        0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList]
                        (cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))))).run G = .ok po →
                        po = (encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ encHiding sg.core.hOpen),
                          jointBytes ++ endTag.toList) := by
                    refine ⟨?_, fun po hpo => ?_⟩
                    · rw [decOpensT, hcm_a, hor0]
                      refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqM.1 fun p0 hp0 => ?_
                      rw [hqM.2 p0 hp0]
                      refine honest_ebind0 G _ _ log (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_outReadT lo G tag g _) _ _ _) ?_
                        fun _ _ => trivial
                      rw [decOpensT, hca_a, hor1]
                      refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqA.1 fun p1 hp1 => ?_
                      rw [hqA.2 p1 hp1]
                      refine honest_ebind0 G _ _ log (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_outReadT lo G tag g _) _ _ _) ?_
                        fun _ _ => trivial
                      rw [decOpensT, hch_a, hor2]
                      refine honest_ebind0 G _ _ log (B1Verify.rlog_qvRestoreT G _ _ _ _ _) hqH.1 fun p2 hp2 => ?_
                      rw [hqH.2 p2 hp2]
                      exact honest_ebind0 G _ _ log rfl trivial fun _ _ => trivial
                    · rw [decOpensT, hcm_a, hor0, run_ebind0] at hpo
                      cases hp0 : (qvRestoreT (2 * g.g.maskVec * 16) _ _ _ _).run G with
                      | error e => rw [hp0] at hpo; cases hpo
                      | ok p0 =>
                          rw [hp0, hqM.2 p0 hp0] at hpo; dsimp only at hpo
                          rw [run_ebind0, decOpensT, hca_a, hor1, run_ebind0] at hpo
                          cases hp1 : (qvRestoreT ((g.g.aGroups + 1) * g.g.blk.vec * 16) _ _ _ _).run G with
                          | error e => rw [hp1] at hpo; cases hpo
                          | ok p1 =>
                              rw [hp1, hqA.2 p1 hp1] at hpo; dsimp only at hpo
                              rw [run_ebind0, decOpensT, hch_a, hor2, run_ebind0] at hpo
                              cases hp2 : (qvRestoreT ((g.g.hGroups + 1) * g.g.blk.vec * 16) _ _ _ _).run G with
                              | error e => rw [hp2] at hpo; cases hpo
                              | ok p2 =>
                                  rw [hp2, hqH.2 p2 hp2] at hpo; dsimp only at hpo
                                  rw [run_ebind0, decOpensT, b1_run_ret] at hpo
                                  simp only [b1_run_ret, List.append_nil] at hpo
                                  rw [← Except.ok.inj hpo]
                                  simp only [encMask, encHiding, List.append_assoc]
                  have hlim_b : ¬ jOutWireLimit g J < bytes.length := by rw [hbytes]; exact hlim
                  have hgo_nf : ¬ jOutWireGeomOk g = false := by rw [hgo]; decide
                  unfold decodeOutT
                  rw [ite_eq_right hgo_nf, ite_eq_right hlim_b]
                  refine ⟨?_, fun res hres => ?_⟩
                  · refine honest_bind0 G _ _ log ?_ ?_ trivial
                    · exact B1Verify.rlog_ebind0 G _ _ rfl fun _ => B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                        B1Verify.rlog_ebind0 G _ _ rfl fun _ => B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                        B1Verify.rlog_ebind0 G _ _ rfl fun _ =>
                        B1Verify.rlog_ebind0 G _ _ (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_outReadT lo G tag g _) _ _ _) fun _ => rfl
                    · refine honest_ebind0 G _ _ log rfl trivial fun hr hhr => ?_
                      rw [b1_run_ret, hrdH] at hhr; cases Except.ok.inj hhr
                      refine honest_ebind0 G _ _ log rfl trivial fun pb hpb => ?_
                      rw [b1_run_ret, jTake_append_vh body _ hbody_len] at hpb; cases Except.ok.inj hpb
                      refine honest_ebind0 G _ _ log rfl trivial fun pa hpa => ?_
                      rw [b1_run_ret, jTake_append_vh sg.core.aRoot.toList _ sg.core.aRoot.2] at hpa; cases Except.ok.inj hpa
                      refine honest_ebind0 G _ _ log rfl trivial fun ph hph => ?_
                      rw [b1_run_ret, jTake_append_vh sg.core.hRoot.toList _ sg.core.hRoot.2] at hph; cases Except.ok.inj hph
                      refine honest_ebind0 G _ _ log rfl trivial fun pm hpm => ?_
                      rw [b1_run_ret, jTake_append_vh sg.core.maskRoot.toList _ sg.core.maskRoot.2] at hpm; cases Except.ok.inj hpm
                      exact honest_ebind0 G _ _ log
                        (B1Verify.rlog_decOpensT G _ (B1Verify.rlog_outReadT lo G tag g _) _ _ _) hdec_opens.1 fun _ _ => trivial
                  · simp only [run_bind0, run_ebind0, b1_run_ret, hrdH, jTake_append_vh body _ hbody_len] at hres
                    have htkA : jTake 32 body =
                        .ok (sg.core.aRoot.toList,
                          sg.core.hRoot.toList ++ (sg.core.maskRoot.toList ++ sg.core.slots.flatMap encSlot)) :=
                      jTake_append_vh _ _ sg.core.aRoot.2
                    simp only [htkA, jTake_append_vh sg.core.hRoot.toList _ sg.core.hRoot.2,
                      jTake_append_vh sg.core.maskRoot.toList _ sg.core.maskRoot.2] at hres
                    cases hpo : (decOpensT (outReadT lo tag g (outDecPs cL depthAH outE))
                        0 [sg.core.maskRoot.toList, sg.core.aRoot.toList, sg.core.hRoot.toList]
                        (cm ++ (ca ++ (ch ++ (jointBytes ++ endTag.toList))))).run G with
                    | error e => simp only [hpo, Except.toOption] at hres; cases hres
                    | ok po =>
                        rw [hpo, hdec_opens.2 po hpo] at hres; dsimp only at hres
                        simp only [Bind.bind, Except.bind, jTake_append_vh jointBytes _ hjlen] at hres
                        cases hda : decodeJAttachment J jointBytes with
                        | error e => rw [hda] at hres; cases hres
                        | ok proof =>
                            rw [hda] at hres
                            simp only [htk32, ne_eq, not_true_eq_false, ↓reduceIte] at hres
                            have htake : bytes.take ZK60.J.Blk.runHeader =
                                g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
                                  (le64 (UInt64.ofNat g.index) ++ start.toList))) := by
                              rw [hbytes, hlead, List.append_assoc, List.append_assoc, List.append_assoc,
                                List.append_assoc, List.append_assoc, List.take_left' hhdr_len]
                            have hrec : bytes.take ZK60.J.Blk.runHeader ++
                                (body ++ ((encMask sg.core.maskOpen ++ (encHiding sg.core.aOpen ++ encHiding sg.core.hOpen)) ++
                                  endTag.toList)) = encStage g binding start sg endTag := by
                              rw [htake, henc_eq]; simp only [body, List.append_assoc]
                            rw [hrec] at hres
                            cases hds : decodeStage g binding start (encStage g binding start sg endTag) with
                            | error e => rw [hds] at hres; cases hres
                            | ok dr =>
                                obtain ⟨dsg, dend⟩ := dr
                                rw [hds] at hres; dsimp only at hres
                                have hmag : g.magic.length = 8 := by rw [hmagEq]; rfl
                                have hcl : List.Forall₂ (fun c o => HidingShape c.1 c.2.1 c.2.2 o ∧ c.1.encCols ≤ 2 ^ 64)
                                    g.closes sg.closes := by rw [hgcNil, hclsNil]; exact .nil
                                obtain ⟨rfl, rfl⟩ := decodeStage_of_enc_ok g binding start endTag dend sg dsg hmag hgt
                                  hdom henc hCS hbNone hgb hcl hds
                                cases Option.some.inj hres
                                exact ⟨rfl, rfl, rfl⟩

end WireDec

/-! ## 3. Stage verifier replay extraction (`openMAHT`, `incStageT`, `blockStageT`, `outcStageT`, `produceJointTowerT`) -/

section StageVerify

variable {L : ℕ}

/-- Step through an honest successful `bindC`, abstracting the result, fresh-log slice, next count, and extended log
as opaque free variables so `whnf` never zeta-reduces deep `let` chains. -/
theorem nav_bindC_abs {Q D α β : Type} [Inhabited Q] (H : Q → D) {t : TOC Q D α} {c : ℕ} {k : α → ℕ → TOC Q D β}
    {L : List Q} {y : β} (hc : L.length = c) (Hh : Honest H (bindC t c k) L) (Hr : (bindC t c k).run H = y) :
    ∃ (a : α) (rl : List Q) (c' : ℕ) (L' : List Q),
      t.run H = a ∧ rlog H t = rl ∧ c' = c + rl.length ∧ L' = L ++ rl ∧ L'.length = c' ∧
      Honest H t L ∧ Honest H (k a c') L' ∧ (k a c').run H = y ∧
      rlog H (bindC t c k) = rl ++ rlog H (k a c') :=
  ⟨t.run H, rlog H t, c + (rlog H t).length, L ++ rlog H t, rfl, rfl, rfl, rfl,
    by rw [List.length_append, hc], ((honest_bindC H t c k L).mp Hh).1,
    ((honest_bindC H t c k L).mp Hh).2, by rwa [run_bindC] at Hr, rlog_bindC H t c k⟩

/-- Any `ofOC a` logged at `log0` (length `off`) with `log0 ++ rlog G (ofOC a) <+: log` and `queries.length ≤ n`
is honestly re-asked by `reaskOnly ((List.range n).map (off + ·)) a` at `log`. -/
theorem honest_reaskOnly_of_ofOC {α : Type} (G : QB L → Dig) (a : OC (QB L) Dig α) (n off : ℕ)
    (log0 log : List (QB L)) (hc : log0.length = off) (hpfx : log0 ++ rlog G (ofOC a) <+: log)
    (hle : (OC.queries G a).length ≤ n) :
    Honest G (reaskOnly ((List.range n).map (off + ·)) a) log := by
  refine honest_reaskOnly_block G a off n log hle fun i hi => ?_
  have h1 : (log0 ++ rlog G (ofOC a))[off + i]? = (OC.queries G a)[i]? := by
    rw [rlog_ofOC, b1_getElem?_off log0 _ _ i hc]
  rw [List.getElem?_eq_getElem hi] at h1 ⊢
  exact b1_get_pfx hpfx h1

/-- Transfer `Honest G (reaskL ps a) l0` to `Honest G (reaskOnly ps a) log` when `l0 <+: log` and `queries ≤ ps`. -/
theorem honest_reaskOnly_of_reaskL_le {α : Type} (G : QB L → Dig) :
    ∀ (ps : List ℕ) (a : OC (QB L) Dig α) (l0 log : List (QB L)),
      l0 <+: log → Honest G (reaskL ps a) l0 → (OC.queries G a).length ≤ ps.length →
      Honest G (reaskOnly ps a) log
  | _, .ret _, _, _, _, _, _ => trivial
  | [], .ask q k, _, _, _, _, hlen => by simp [OC.queries_ask] at hlen
  | p :: ps, .ask q k, l0, log, hpfx, ⟨hp, hq, hrest⟩, hlen => by
      refine ⟨lt_of_lt_of_le hp hpfx.length_le, ?_,
        honest_reaskOnly_of_reaskL_le G ps (k (G q)) l0 log hpfx hrest (by
          rw [OC.queries_ask, List.length_cons, List.length_cons] at hlen; omega)⟩
      obtain ⟨u, rfl⟩ := hpfx
      simp only [List.headD_cons]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD, hq]

/-- `reaskOnly ps (A.bind fun x => .ret (f x))` is honest whenever `reaskOnly ps A` is honest. -/
theorem honest_reaskOnly_bind_ret {α β : Type} (G : QB L → Dig) (f : α → β) :
    ∀ (ps : List ℕ) (A : OC (QB L) Dig α) (log : List (QB L)),
      Honest G (reaskOnly ps A) log → Honest G (reaskOnly ps (A.bind fun x => .ret (f x))) log
  | _, .ret _, _, _ => trivial
  | ps, .ask q k, log, ⟨hp, hq, hrest⟩ =>
      ⟨hp, hq, honest_reaskOnly_bind_ret G f ps.tail (k (G q)) log hrest⟩

/-- `jOpsOC` respects op-list concatenation on both `.run` and `OC.queries`. -/
theorem jOpsOC_append_run (G : QB L → Dig) :
    ∀ (t : Tr) (ops1 ops2 : List Op),
      (jOpsOC (L := L) t (ops1 ++ ops2)).run G = (jOpsOC (L := L) ((jOpsOC (L := L) t ops1).run G) ops2).run G
  | _, [], _ => rfl
  | t, .absorb l x :: ops1, ops2 => by
      rw [List.cons_append, jOpsOC, jOpsOC]
      by_cases h : (absorbMsg t.state l x).length ≤ L
      · simp only [h, ↓reduceDIte, OC.run]
        exact jOpsOC_append_run G _ ops1 ops2
      · simp only [h, ↓reduceDIte]
        exact jOpsOC_append_run G _ ops1 ops2
  | t, .squeeze :: ops1, ops2 => by
      rw [List.cons_append, jOpsOC, jOpsOC]
      by_cases h : (squeezeMsg t.state t.counter).length ≤ L
      · simp only [h, ↓reduceDIte, OC.run]
        exact jOpsOC_append_run G _ ops1 ops2
      · simp only [h, ↓reduceDIte]
        exact jOpsOC_append_run G _ ops1 ops2

theorem jOpsOC_append_queries (G : QB L → Dig) :
    ∀ (t : Tr) (ops1 ops2 : List Op),
      OC.queries G (jOpsOC (L := L) t (ops1 ++ ops2)) =
        OC.queries G (jOpsOC (L := L) t ops1) ++ OC.queries G (jOpsOC (L := L) ((jOpsOC (L := L) t ops1).run G) ops2)
  | _, [], _ => rfl
  | t, .absorb l x :: ops1, ops2 => by
      rw [List.cons_append, jOpsOC, jOpsOC]
      by_cases h : (absorbMsg t.state l x).length ≤ L
      · simp only [h, ↓reduceDIte, OC.queries_ask, OC.run, List.cons_append]
        exact congrArg _ (jOpsOC_append_queries G _ ops1 ops2)
      · simp only [h, ↓reduceDIte]
        exact jOpsOC_append_queries G _ ops1 ops2
  | t, .squeeze :: ops1, ops2 => by
      rw [List.cons_append, jOpsOC, jOpsOC]
      by_cases h : (squeezeMsg t.state t.counter).length ≤ L
      · simp only [h, ↓reduceDIte, OC.queries_ask, OC.run, List.cons_append]
        exact congrArg _ (jOpsOC_append_queries G _ ops1 ops2)
      · simp only [h, ↓reduceDIte]
        exact jOpsOC_append_queries G _ ops1 ops2

theorem jOpsOC_queries_le (G : QB L → Dig) (t : Tr) (ops : List Op) :
    (OC.queries G (jOpsOC (L := L) t ops)).length ≤ ops.length :=
  OC.length_queries_le G _ _ (jOpsOC_bounded t ops ops.length (le_refl _))

theorem jOpsOC_queries_len_of_fit (G : QB L → Dig) :
    ∀ (t : Tr) (ops : List Op),
      (∀ op ∈ ops, match op with
        | .absorb l x => 48 + l.length + x.length ≤ L
        | .squeeze => 47 ≤ L) →
      (OC.queries G (jOpsOC (L := L) t ops)).length = ops.length
  | _, [], _ => rfl
  | t, .absorb l x :: ops, hfit => by
      have h0 : (absorbMsg t.state l x).length ≤ L := by
        have hf := hfit (.absorb l x) List.mem_cons_self
        dsimp only at hf
        simp only [absorbMsg, List.length_append, List.Vector.toList_length, le64_length]
        omega
      rw [jOpsOC]
      simp only [h0, ↓reduceDIte, OC.queries_ask, List.length_cons]
      exact congrArg Nat.succ (jOpsOC_queries_len_of_fit G _ ops (fun op hop => hfit op (List.mem_cons_of_mem _ hop)))
  | t, .squeeze :: ops, hfit => by
      have h0 : (squeezeMsg t.state t.counter).length ≤ L := by
        have hf := hfit .squeeze List.mem_cons_self
        dsimp only at hf
        simp only [squeezeMsg, squeezeTag, List.length_append, List.Vector.toList_length, le64_length, List.length_cons,
          List.length_nil]
        omega
      rw [jOpsOC]
      simp only [h0, ↓reduceDIte, OC.queries_ask, List.length_cons]
      exact congrArg Nat.succ (jOpsOC_queries_len_of_fit G _ ops (fun op hop => hfit op (List.mem_cons_of_mem _ hop)))

theorem srcOps_labA_queries_len (G : QB L → Dig) (hL : 256 ≤ L) (t : Tr) (root : Dig) (s : ZK60.J.Blk.SrcShape) :
    (OC.queries G (jOpsOC (L := L) t (ZK60.J.Blk.srcOps labA root s))).length = 6 := by
  have h := jOpsOC_queries_len_of_fit G t (ZK60.J.Blk.srcOps labA root s) ?_
  · simpa [ZK60.J.Blk.srcOps] using h
  · intro op hop
    simp only [ZK60.J.Blk.srcOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    have h1 : labA.length ≤ 32 := by decide
    have h2 : labRows.length ≤ 32 := by decide
    have h3 : labLogCols.length ≤ 32 := by decide
    have h4 : ZK60.J.Blk.labDataRows.length ≤ 32 := by decide
    have h5 : ZK60.J.Blk.labCodeLog.length ≤ 32 := by decide
    have h6 : ZK60.J.Blk.labPads.length ≤ 32 := by decide
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.Vector.toList_length, le64_length] <;>
      omega

theorem jcSqOC_queries_len (G : QB L → Dig) (h64 : 64 ≤ L) (t : Tr) :
    (OC.queries G (jcSqOC (L := L) t)).length = 1 := by
  have hfit : (squeezeMsg t.state t.counter).length ≤ L := by
    simp only [squeezeMsg, squeezeTag, List.length_append, List.Vector.toList_length, le64_length, List.length_cons,
      List.length_nil]
    omega
  unfold jcSqOC
  simp only [hfit, ↓reduceDIte, OC.queries_ask, queries_ret, List.length_cons, List.length_nil]

theorem chalOC_reaskOnly (G : QB L → Dig) (h64 : 64 ≤ L) (t : Tr)
    (c1 c2 c3 : ℕ) (log1 log2 log3 fullLog : List (QB L))
    (h1 : log1.length = c1) (h2 : log2 = log1 ++ rlog G (ofOC (jcSqOC t))) (hc2 : log2.length = c2)
    (h3 : log3 = log2 ++ rlog G (ofOC (jcSqOC ((jcSqOC t).run G).2))) (hc3 : log3.length = c3)
    (hpfx : log3 ++ rlog G (ofOC (jcSqOC ((jcSqOC ((jcSqOC t).run G).2).run G).2)) <+: fullLog) :
    Honest G (reaskOnly [c1, c2, c3] (QLVComp.chalOC t)) fullLog := by
  have hlen1 := jcSqOC_queries_len G h64 t
  have hlen2 := jcSqOC_queries_len G h64 ((jcSqOC t).run G).2
  have hlen3 := jcSqOC_queries_len G h64 ((jcSqOC ((jcSqOC t).run G).2).run G).2
  have hq : OC.queries G (QLVComp.chalOC t) =
      OC.queries G (jcSqOC t) ++ (OC.queries G (jcSqOC ((jcSqOC t).run G).2) ++
        OC.queries G (jcSqOC ((jcSqOC ((jcSqOC t).run G).2).run G).2)) := by
    unfold QLVComp.chalOC
    simp only [OC.queries_bind, queries_ret, List.append_nil]
  refine honest_reaskOnly G [c1, c2, c3] (QLVComp.chalOC t) fullLog ?_ (by rw [hq]; simp only [List.length_append, hlen1, hlen2, hlen3, List.length_cons, List.length_nil]; omega)
  intro i hi hiq
  rw [hq] at hiq ⊢
  simp only [List.length_cons, List.length_nil] at hi
  have hp1 : log2 <+: fullLog := (h3 ▸ List.prefix_append _ _).trans ((List.prefix_append _ _).trans hpfx)
  have hp2 : log3 <+: fullLog := (List.prefix_append _ _).trans hpfx
  match i with
  | 0 =>
      have hg : log2[c1 + 0]? = (OC.queries G (jcSqOC t))[0]? := by rw [h2, rlog_ofOC, b1_getElem?_off _ _ _ 0 h1]
      rw [Nat.add_zero, List.getElem?_eq_getElem (show 0 < (OC.queries G (jcSqOC t)).length by omega)] at hg
      have hg' := b1_get_pfx hp1 hg
      have hlt := (List.getElem?_eq_some_iff.mp hg').1
      refine ⟨hlt, ?_⟩
      simp only [List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, hg', Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  | 1 =>
      have hg : log3[c2 + 0]? = (OC.queries G (jcSqOC ((jcSqOC t).run G).2))[0]? := by
        rw [h3, rlog_ofOC, b1_getElem?_off _ _ _ 0 hc2]
      rw [Nat.add_zero, List.getElem?_eq_getElem (show 0 < (OC.queries G (jcSqOC ((jcSqOC t).run G).2)).length by omega)] at hg
      have hg' := b1_get_pfx hp2 hg
      have hlt := (List.getElem?_eq_some_iff.mp hg').1
      refine ⟨hlt, ?_⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, hg', Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
        List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  | 2 =>
      have hg : (log3 ++ rlog G (ofOC (jcSqOC ((jcSqOC ((jcSqOC t).run G).2).run G).2)))[c3 + 0]? =
          (OC.queries G (jcSqOC ((jcSqOC ((jcSqOC t).run G).2).run G).2))[0]? := by
        rw [rlog_ofOC, b1_getElem?_off _ _ _ 0 hc3]
      rw [Nat.add_zero, List.getElem?_eq_getElem (show 0 < (OC.queries G (jcSqOC ((jcSqOC ((jcSqOC t).run G).2).run G).2)).length by omega)] at hg
      have hg' := b1_get_pfx hpfx hg
      have hlt := (List.getElem?_eq_some_iff.mp hg').1
      refine ⟨hlt, ?_⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, hg', Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1,
        List.getElem?_append_right (by omega), hlen2,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  | n + 3 => omega

theorem pathsDepth_of_len (name : String) (d : ℕ) :
    ∀ (i : ℕ) (cols : List Block.Column),
      (∀ c ∈ cols, c.path.length = d) → pathsDepth name d i cols = .ok ()
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hc : c.path.length = d := h c List.mem_cons_self
      unfold pathsDepth
      simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
      exact pathsDepth_of_len name d (i + 1) cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Query-length bound for `maskVerifyOC` against `maskList`. -/
theorem maskVerifyOC_queries_le {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (T : Table)
    (root : Dig) (S : ℕ) (fs : List Exec.MaskFunctional) (mo : Block.MaskOpening) (t : Tr)
    (cL off cM1 cM2 : ℕ) (lv : List (Array Dig))
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hPQ : cM2 - cM1 = (mvPQ G S (toMO mo) t).length)
    (hcols : ∀ x ∈ (toMO mo).columns, x.1 < 2 ^ 12 ∧ x.2.1 = T.cols x.1 ∧ x.2.2.1 = T.salts x.1) :
    (OC.queries G (maskVerifyOC lo tag (rootFp 9) (rootFp 12) root S fs (toMO mo) t)).length ≤
      (maskList cL off lv cM1 cM2 mo).length := by
  have hpre := (maskVerifyOC_queries_prefix lo G tag (rootFp 9) (rootFp 12) root S fs (toMO mo) t).length_le
  have hmv : (mvQ lo G tag (rootFp 9) (rootFp 12) root S fs (toMO mo) t).length ≤
      (mvPQ G S (toMO mo) t).length + (mColsPs cL off lv (toMO mo).columns).length := by
    unfold mvQ mvPQ
    simp only [List.length_append, Nat.add_assoc]
    split
    · simp only [List.length_nil]; omega
    · gcongr
      exact mColsOC_queries_le lo G tag T (rootFp 9) (rootFp 12) root S _ (toMO mo).q (toMO mo).prox _ cL hc h64 off lv
        (toMO mo).columns _ hcols
  unfold maskList
  rw [List.length_append, List.length_map, List.length_range, hPQ]
  omega

/-- Query-length bound for `pcsVerifyOC` against `pcsList`. -/
theorem pcsVerifyOC_queries_le {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (depth : ℕ)
    (T : Table) (prm : Exec.PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig)
    (rows cmLogCols : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr)
    (cL off cChk cFinal : ℕ) (lv : List (Array Dig))
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hPQ : cFinal - cChk = (pvPQ G prm rows (cl.map toZClaim) (toOZ o) t).length)
    (hcols : ∀ x ∈ (toOZ o).columns, PcsColOk depth T lv x) :
    (OC.queries G (pcsVerifyOC lo tag prm pt ev root rows cmLogCols (cl.map toZClaim) (toOZ o) t)).length ≤
      (pcsList cL depth off lv cChk cFinal o).length := by
  have hpre := (pcsVerifyOC_queries_prefix lo G tag prm pt ev root rows cmLogCols (cl.map toZClaim) (toOZ o) t).length_le
  have hpv : (pvQ lo G tag prm pt ev root rows (cl.map toZClaim) (toOZ o) t).length ≤
      (pvPQ G prm rows (cl.map toZClaim) (toOZ o) t).length + (pcsColsPs cL depth off lv (toOZ o).columns).length := by
    unfold pvQ pvPQ
    simp only [List.length_append, Nat.add_assoc]
    split
    · simp only [List.length_nil]; omega
    · gcongr
      exact colsCheckOC_queries_le lo G tag depth T root rows _ _ cL hc h64 off lv (toOZ o).columns _ hcols
  unfold pcsList
  rw [List.length_append, List.length_map, List.length_range, hPQ]
  omega

/-! ### Census `pushAll` agreement across `proveLoopT` -/

theorem pushAll_append (c : Census) (st : Stage) (xs ys : List (Lane × TermClaim)) :
    pushAll c st (xs ++ ys) = (pushAll c st xs).bind (fun c1 => pushAll c1 st ys) := by
  unfold pushAll
  rw [List.foldlM_append]
  rfl

theorem jSlotClaims_none_rs (P : BlockParams) (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4) (rs' : List (Lane × TermClaim)),
      ZK60.J.Blk.jSlotClaims P none rho es terms ts k cl rs = .ok (cl', rs') → rs' = rs
  | [], _, _, _, _, _, h => (Prod.mk.inj (Except.ok.inj h)).2.symm
  | t :: ts, k, cl, rs, cl', rs', h => by
      cases t with
      | priv p => exact jSlotClaims_none_rs P rho es terms ts (k + 1) _ rs cl' rs' h
      | _ => exact jSlotClaims_none_rs P rho es terms ts k cl rs cl' rs' h

theorem jStSlotProveT_none_emitted (G : QB L → Dig) (P : BlockParams) (D : HonestClassify.SlotData P)
    (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (c : ℕ)
    (r : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr) (i : SlotI)
    (h : (B1Slot.jStSlotProveT P D none s hist acc t c).run G = .ok (r, i)) :
    r.2.2.2.1 = [] := by
  have h1 : (Except.map Prod.fst ((B1Slot.jStSlotProveT P D none s hist acc t c).run G)) =
      (fgt (Except.map Prod.fst) (B1Slot.jStSlotProveT P D none s hist acc t c)).run G := by
    rw [fgt, OC.run_bind, toOC_run, OC.run]
  rw [h, B1Slot.fgt_jStSlotProveT, QLSlot.jStSlotProveOC_run] at h1
  dsimp only [Except.map] at h1
  have h2 := h1.symm
  unfold jStSlotProve at h2
  split at h2
  · cases h2
  · split at h2
    · cases h2
    · split at h2
      · cases h2
      · split at h2
        · cases h2
        · rename_i cl new hsc
          cases Except.ok.inj h2
          exact jSlotClaims_none_rs P _ _ _ _ 0 _ [] cl new hsc

theorem proveLoopT_census_pushAll (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → HonestClassify.SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (c0 : Census) :
    ∀ (m s : ℕ) (st : OwnedSchedule.SlotCursor) (c : ℕ)
      (slots : List SlotProof) (st' : OwnedSchedule.SlotCursor) (is : List SlotI),
      pushAll c0 stage st.emitted = some st.census →
      (B1SlotLoop.proveLoopT P elog sel D prepared stage beta gamma alpha m s st c).run G = .ok ((slots, st'), is) →
      pushAll c0 stage st'.emitted = some st'.census
  | 0, _, st, _, slots, st', is, hpush, hok => by
      rw [B1SlotLoop.proveLoopT, b1_run_ret] at hok
      obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hok)
      obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      exact hpush
  | m + 1, s, st, c, slots, st', is, hpush, hok => by
      rw [B1SlotLoop.proveLoopT] at hok
      unfold B1SlotLoop.ebindC at hok
      rw [run_bindC] at hok
      cases hadv : (B1SlotLoop.advanceT P elog sel D prepared stage beta gamma alpha s st c).run G with
      | error e => rw [hadv, b1_run_ret] at hok; cases hok
      | ok pn =>
          rw [hadv, run_bindC] at hok
          cases htl : (B1SlotLoop.proveLoopT P elog sel D prepared stage beta gamma alpha m (s + 1) pn.1.2 _).run G with
          | error e => rw [htl, b1_run_ret] at hok; cases hok
          | ok tl =>
              rw [htl, b1_run_ret] at hok
              obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hok)
              obtain ⟨_, rfl⟩ := Prod.mk.inj h1
              have hpush1 : pushAll c0 stage pn.1.2.emitted = some pn.1.2.census := by
                unfold B1SlotLoop.advanceT at hadv
                cases hsel : sel s with
                | none =>
                    rw [hsel, run_bindC, b1_run_ret] at hadv
                    cases hp : (B1Slot.jStSlotProveT _ _ none _ _ _ _ _).run G with
                    | error e => rw [hp] at hadv; cases hadv
                    | ok ri =>
                        rw [hp] at hadv
                        have hnil := jStSlotProveT_none_emitted G _ _ _ _ _ _ _ ri.1 ri.2 hp
                        unfold B1SlotLoop.liftI at hadv
                        dsimp only [Except.map] at hadv
                        cases Except.ok.inj hadv
                        dsimp only
                        show pushAll c0 stage (st.emitted ++ ri.1.2.2.2.1) = some st.census
                        rw [hnil, List.append_nil]
                        exact hpush
                | some lane =>
                    rw [hsel, run_bindC, b1_run_ret] at hadv
                    cases ho : (B1SlotLoop.ownedSlotT _ _ _ stage lane s _ _ _ _ _ _).run G with
                    | error e => rw [ho] at hadv; cases hadv
                    | ok oi =>
                        rw [ho] at hadv
                        unfold B1SlotLoop.liftI at hadv
                        dsimp only [Except.map] at hadv
                        cases Except.ok.inj hadv
                        unfold B1SlotLoop.ownedSlotT at ho
                        cases htk : st.pairs.take stage lane with
                        | none => rw [htk, b1_run_ret] at ho; cases ho
                        | some pnext =>
                            rw [htk, run_bindC, b1_run_ret] at ho
                            cases hp : (B1Slot.jStSlotProveT _ _ (some lane) _ _ _ _ _).run G with
                            | error e => rw [hp] at ho; cases ho
                            | ok ri =>
                                rw [hp] at ho
                                unfold B1SlotLoop.liftI B1SlotLoop.ownPost at ho
                                dsimp only [Bind.bind, Except.bind] at ho
                                cases hchk : OwnedSlot.checkSelected _ _ _ _ _ _ ri.1 with
                                | error e => rw [hchk] at ho; cases ho
                                | ok checked =>
                                    rw [hchk] at ho; dsimp only at ho
                                    cases hpa : pushAll st.census stage ri.1.2.2.2.1 with
                                    | none => rw [hpa] at ho; cases ho
                                    | some c1 =>
                                        rw [hpa] at ho
                                        obtain ⟨ho1, _⟩ := Prod.mk.inj (Except.ok.inj ho)
                                        rw [← ho1]
                                        show pushAll c0 stage (st.emitted ++ ri.1.2.2.2.1) = some c1
                                        rw [pushAll_append, hpush]
                                        exact hpa
              exact proveLoopT_census_pushAll G P elog sel D prepared stage beta gamma alpha c0 m (s + 1) pn.1.2 _ _
                tl.1.2 _ hpush1 htl

/-! ### Joint tower prover end extraction (`produceJointTowerT_end`) -/

private theorem nav_obindC_abs {Q D α β : Type} [Inhabited Q] (H : Q → D) {t : TOC Q D (Option α)} {c : ℕ}
    {k : α → ℕ → TOC Q D (Option β)} {L : List Q} {y : β} (hc : L.length = c)
    (Hh : Honest H (obindC t c k) L) (Hr : (obindC t c k).run H = some y) :
    ∃ (a : α) (rl : List Q) (c' : ℕ) (L' : List Q),
      t.run H = some a ∧ rl = rlog H t ∧ c' = c + rl.length ∧ L' = L ++ rl ∧ L'.length = c' ∧
      Honest H t L ∧ Honest H (k a c') L' ∧ (k a c').run H = some y ∧
      rlog H (obindC t c k) = rl ++ rlog H (k a c') := by
  unfold obindC at Hh Hr ⊢
  obtain ⟨o, rl, c', L', ho, hrl, hc', hL', hlen', hHt, hHk, hrk, hrlb⟩ := nav_bindC_abs H hc Hh Hr
  cases o with
  | none => dsimp only [oKC] at hrk; rw [b1_run_ret] at hrk; cases hrk
  | some a => exact ⟨a, rl, c', L', ho, hrl.symm, hc', hL', hlen', hHt, hHk, hrk, hrlb⟩

private theorem nav_obindC_ret {Q D α β : Type} [Inhabited Q] (H : Q → D) {o : Option α} {c : ℕ}
    {k : α → ℕ → TOC Q D (Option β)} {L : List Q} {y : β}
    (Hh : Honest H (obindC (ret o) c k) L) (Hr : (obindC (ret o) c k).run H = some y) :
    ∃ a : α, o = some a ∧ Honest H (k a c) L ∧ (k a c).run H = some y ∧
      rlog H (obindC (ret o) c k) = rlog H (k a c) := by
  unfold obindC at Hh Hr ⊢
  rw [run_bindC, b1_run_ret] at Hr
  rw [rlog_bindC, b1_rlog_ret, List.nil_append, List.length_nil, Nat.add_zero, b1_run_ret]
  rw [honest_bindC, b1_rlog_ret, List.append_nil, List.length_nil, Nat.add_zero, b1_run_ret] at Hh
  cases o with
  | none => dsimp only [oKC] at Hr; rw [b1_run_ret] at Hr; cases Hr
  | some a => exact ⟨a, rfl, Hh.2, Hr, rfl⟩

/-- **Twin of `B1BlockEnd.produceBlockTowerT_end`**: when `produceJointTowerT` succeeds under `honest_produceJointTowerT`'s
premises and `decodeJoint` recovers `(pf.first, pf.tail)`, `jointAttT` is honest at any `fullLog` extending the post-prover
log and returns `some out.1.2`. -/
theorem produceJointTowerT_end {lr : LeafRule} (lo : LeafOC lr L) (Gr : QB L → Dig) (tags : Role → MTag) (C : JointCfg)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : ProverTower.TowerCoins) (offS cL N c : ℕ)
    (log fullLog : List (QB L)) (hc : log.length = c)
    (hdS : source.oracle.tree =
      (treeOC lo (tags C.geo.src.role) C.geo.src source.oracle.rows source.oracle.salts).run Gr)
    (hrS : source.oracle.rows.length = C.geo.src.lanes)
    (hlogS : ∀ x q, (OC.queries Gr (treeOC lo (tags C.geo.src.role) C.geo.src source.oracle.rows
      source.oracle.salts))[x]? = some q → log[offS + x]? = some q)
    (hLC : B1Suffix.LeafCnt lo Gr cL N) (hNS : C.geo.src.lanes ≤ N) (hN2 : C.geo.later.w2.lanes ≤ N)
    (hN3 : C.geo.later.w3.lanes ≤ N) (hN4 : C.geo.later.w4.lanes ≤ N)
    (hNM : (C.geo.later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hd : C.geo.src.codeLog ≤ 64 ∧ C.geo.later.w2.codeLog ≤ 64 ∧ C.geo.later.w3.codeLog ≤ 64 ∧
      C.geo.later.w4.codeLog ≤ 64)
    (out : (List UInt8 × Tr) × JInfo)
    (hrun : (produceJointTowerT lo tags C source claims outer coins offS cL c).run Gr = some out)
    (hpfx : log ++ rlog Gr (produceJointTowerT lo tags C source claims outer coins offS cL c) <+: fullLog)
    (pf : DecodedOutAttachment) (hdec : decodeJoint C.geo out.1.1 = some (pf.first, pf.tail)) :
    Honest Gr (jointAttT lo tags C outer source.oracle.root claims pf out.2) fullLog ∧
    (jointAttT lo tags C outer source.oracle.root claims pf out.2).run Gr = some out.1.2 := by
  have Hh := honest_produceJointTowerT lo Gr tags C source claims outer coins offS cL N c log hc hdS hrS hlogS
    hLC hNS hN2 hN3 hN4 hNM h64 hd
  unfold produceJointTowerT at Hh hrun hpfx
  split_ifs at Hh hrun hpfx with g1
  swap
  · cases hrun
  obtain ⟨r, rl1, c1, log1, _, _, _, hlog1, hlen1, _, Hh, hrun, hr1⟩ := nav_obindC_abs Gr hc Hh hrun
  obtain ⟨tt, _, Hh, hrun, hr2⟩ := nav_obindC_ret Gr Hh hrun
  obtain ⟨coeff, _, Hh, hrun, hr3⟩ := nav_obindC_ret Gr Hh hrun
  obtain ⟨fs, rl4, c4, log4, _, _, _, hlog4, hlen4, _, Hh, hrun, hr4⟩ := nav_obindC_abs Gr hlen1 Hh hrun
  obtain ⟨w2, rl5, c5, log5, _, _, _, hlog5, hlen5, _, Hh, hrun, hr5⟩ := nav_obindC_abs Gr hlen4 Hh hrun
  obtain ⟨t, rl6, c6, log6, _, _, _, hlog6, hlen6, _, Hh, hrun, hr6⟩ := nav_bindC_abs Gr hlen5 Hh hrun
  obtain ⟨pr, rl7, c7, log7, _, _, _, hlog7, hlen7, _, Hh, hrun, hr7⟩ := nav_obindC_abs Gr hlen6 Hh hrun
  obtain ⟨columns, _, Hh, hrun, hr8⟩ := nav_obindC_ret Gr Hh hrun
  unfold jointTailT at Hh hrun
  obtain ⟨b2, rl9, c9, log9, _, _, _, hlog9, hlen9, _, Hh, hrun, hr9⟩ := nav_obindC_abs Gr hlen7 Hh hrun
  obtain ⟨sfx, rl10, c10, log10, _, _, _, hlog10, hlen10, _, Hh, hrun, hr10⟩ := nav_obindC_abs Gr hlen9 Hh hrun
  obtain ⟨endTr, rl11, c11, log11, hRunJV, hrl11, _, hlog11, _, HT, _, hrun, hr11⟩ := nav_obindC_abs Gr hlen10 Hh hrun
  rw [b1_run_ret] at hrun
  obtain ⟨ho1, ho2⟩ := Prod.mk.inj (Option.some.inj hrun)
  obtain ⟨ho11, ho12⟩ := Prod.mk.inj ho1
  have hpre : log10 ++ rl11 <+: fullLog := by
    rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8] at hpfx
    unfold jointTailT at hpfx
    rw [hr9, hr10, hr11, b1_rlog_ret, List.append_nil] at hpfx
    rw [hlog10, hlog9, hlog7, hlog6, hlog5, hlog4, hlog1]
    simpa only [List.append_assoc] using hpfx
  rw [hrl11] at hpre
  rw [ho11] at HT hRunJV hpre
  unfold B1TOCJoint.jointVerifyXT at HT hRunJV hpre
  rw [hdec] at HT hRunJV hpre
  rw [← ho12, ← ho2]
  refine ⟨?_, ?_⟩
  · unfold jointAttT jointAttInnerT
    dsimp only
    rw [← hlen10]
    exact honest_againOf Gr _ log10 fullLog HT hpre
  · unfold jointAttT jointAttInnerT
    dsimp only
    rw [← toOC_run, B1BlockEnd.toOC_againOf, toOC_run]
    exact hRunJV

/-! ### Stage replay theorems (`pcsStoredT_pvPQ_len`, `openMAHT`, `incStageT`, `blockStageT`, `outcStageT`) -/

/-- Exact `pvPQ` query-length identity for a successful `pcsStoredT` right after `rhosOC` of length `cEnd - cChk`. -/
theorem pcsStoredT_pvPQ_len (G : QB L → Dig) (lv : List (Array Dig)) (g : OpeningBackends.CommitShape) (T : Table)
    (logN lr' q rows : ℕ) (root : Dig) (cl : List Block.ZClaim) (t : Tr) (cChk cEnd cFinal : ℕ) (o : Block.OpeningZk)
    (hlogN : g.logN = logN) (hdepth : g.depth = logN + lr') (hq : g.checks = q) (hrows : T.rows.length = rows)
    (hcLe : cChk ≤ cEnd)
    (hEnd : cEnd - cChk = (OC.queries G (QLOpen.rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)).length)
    (hok : (B1OpenMAH.pcsStoredT lv g T root cl t cChk cEnd cEnd).run G = .ok o)
    (hFin : cFinal = cEnd + (rlog G (B1OpenMAH.pcsStoredT lv g T root cl t cChk cEnd cEnd)).length) :
    cFinal - cChk = (pvPQ G ⟨logN, 2 ^ lr', q, q⟩ rows (cl.map toZClaim) (toOZ o) t).length := by
  unfold B1OpenMAH.pcsStoredT at hok hFin
  split_ifs at hok hFin with hg1 hg2
  · cases hok
  · cases hok
  rw [run_bindC, b1_run_ret] at hok
  cases Except.ok.inj hok
  have hprm : (⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ : Exec.PcsPrm) = ⟨logN, 2 ^ lr', q, q⟩ := by
    rw [hlogN, hdepth, hq, Nat.add_sub_cancel_left]
  rw [hprm] at hFin ⊢
  rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hFin
  have hrl0 : rlog G (reaskL ((List.range (cEnd - cChk)).map (cChk + ·))
      (QLOpen.rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)) = [] := by
    refine rlog_reaskL_of_le G _ _ ?_
    rw [List.length_map, List.length_range, hEnd]
  have hpv : pvPQ G ⟨logN, 2 ^ lr', q, q⟩ rows (cl.map toZClaim)
      (toOZ (ofOZ ((B1OpenMAH.pcsProveT lv ⟨logN, 2 ^ lr', q, q⟩ T (cl.map toZClaim) t cChk cEnd cEnd).run G).1)) t =
      OC.queries G (QLOpen.rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t) ++
        rlog G (B1OpenMAH.pcsProveT lv ⟨logN, 2 ^ lr', q, q⟩ T (cl.map toZClaim) t cChk cEnd cEnd) := by
    unfold pvPQ B1OpenMAH.pcsProveT HonestOpen.pGroups
    dsimp only
    rw [hrows, toOZ_ofOZ]
    simp only [rlog_bindC, hrl0, rlog_ofOC, b1_rlog_ret, run_reaskL, run_ofOC, run_bindC, b1_run_ret,
      List.nil_append, List.append_nil, Exec.PcsPrm.n, Exec.PcsPrm.nn]
  rw [hpv, List.length_append, ← hEnd, hFin]
  omega

theorem openMAHT_ok_verify {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig)
    (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : OpeningBackends.CommitShape)
    (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : OwnedSchedule.SlotCursor)
    (cL offM offA offH c : ℕ) (log0 fullLog : List (QB L))
    (hc : log0.length = c) (hSv : Sv = ns)
    (hlogNA : gA.logN = logN) (hdepthA : gA.depth = logN + lr') (hqA : gA.checks = q)
    (hrowsA : TA.rows.length = rowsA) (hoAr : oA.rows = rowsA)
    (hlogNH : gH.logN = logN) (hdepthH : gH.depth = logN + lr') (hqH : gH.checks = q)
    (hrowsH : TH.rows.length = rowsH) (hoHr : oH.rows = rowsH)
    (hlvM : lvM = (tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run G)
    (hlvA : lvA = (tableTreeOC lo tag gA.depth TA).run G)
    (hlvH : lvH = (tableTreeOC lo tag gH.depth TH).run G)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries G (colLeafOC lo tag ((mTab ns (cosetPt (rootFp 12)) Tm).cols i)
        ((mTab ns (cosetPt (rootFp 12)) Tm).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ gA.depth, (OC.queries G (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hHLC : ∀ i < 2 ^ gH.depth, (OC.queries G (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (h64 : 64 ≤ L)
    (hHon : Honest G (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c) log0)
    (opened : OwnedEndpoints.Opened) (mahI : OpenMAHI)
    (hok : (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c).run G = .ok (opened, mahI))
    (hpfx : log0 ++ rlog G (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c) <+: fullLog) :
    (st.acc.fs ++ st.acc.hostFs).length = nF ∧
    (outStage = true → st.acc.claims.out = []) ∧
    Honest G (reaskOnly (maskList cL offM lvM mahI.cM1 mahI.cM2 opened.maskProof)
      (maskFieldOC lo tag Sv mroot (st.acc.fs ++ st.acc.hostFs) opened.maskProof st.tr)) fullLog ∧
    (maskFieldOC lo tag Sv mroot (st.acc.fs ++ st.acc.hostFs) opened.maskProof st.tr).run G = .ok opened.afterM ∧
    Honest G (reaskOnly ((List.range (mahI.cA3 - mahI.cA1)).map (mahI.cA1 + ·))
      (checkOpeningOC oA logN st.acc.claims.a opened.afterM)) fullLog ∧
    (checkOpeningOC oA logN st.acc.claims.a opened.afterM).run G = .ok () ∧
    Honest G (reaskOnly (pcsList cL gA.depth offA lvA mahI.cA1 mahI.cA3 opened.aProof)
      (pcsAtOC lo tag logN lr' q aroot rowsA st.acc.claims.a opened.aProof opened.afterM)) fullLog ∧
    (pcsAtOC lo tag logN lr' q aroot rowsA st.acc.claims.a opened.aProof opened.afterM).run G = .ok opened.afterA ∧
    Honest G (reaskOnly ((List.range (mahI.cH3 - mahI.cH1)).map (mahI.cH1 + ·))
      (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) opened.afterA)) fullLog ∧
    (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) opened.afterA).run G = .ok () ∧
    Honest G (reaskOnly (pcsList cL gH.depth offH lvH mahI.cH1 mahI.cH3 opened.hProof)
      (pcsAtOC lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) opened.hProof opened.afterA)) fullLog ∧
    (pcsAtOC lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) opened.hProof opened.afterA).run G =
      .ok opened.afterH := by
  subst hSv
  unfold openMAHT at hHon hok hpfx
  by_cases hnf : (st.acc.fs ++ st.acc.hostFs).length ≠ nF
  · rw [ite_eq_left hnf, b1_run_ret] at hok; cases hok
  rw [ite_eq_right hnf] at hHon hok hpfx
  obtain ⟨mp, rl1, cM2, logM2, hmp, hrl1, hcM2, hlogM2, hlenM2, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  obtain ⟨fm, rl2, cM3, logM3, hfm, hrl2, hcM3, hlogM3, hlenM3, hHonM_wrap, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlenM2 hHon1 hok1
  cases fm with
  | error e => rw [b1_run_ret] at hok2; cases hok2
  | ok afterM =>
      dsimp only at hHon2 hok2 hr2
      have hHonM : Honest G (reaskL (maskList cL offM lvM c cM2 (ofMO mp.1))
          (maskVerifyOC lo tag (rootFp 9) (rootFp 12) mroot Sv ((st.acc.fs ++ st.acc.hostFs).map toMF)
            (toMO (ofMO mp.1)) st.tr)) logM2 := ((honest_bindC G _ cM2 _ logM2).mp hHonM_wrap).1
      have hfmRun : (maskFieldOC lo tag Sv mroot (st.acc.fs ++ st.acc.hostFs) (ofMO mp.1) st.tr).run G = .ok afterM := by
        rw [run_bindC, run_reaskL, b1_run_ret] at hfm
        unfold maskFieldOC; rw [OC.run_bind]; exact hfm
      by_cases hout : (outStage && !st.acc.claims.out.isEmpty) = true
      · rw [ite_eq_left hout, b1_run_ret] at hok2; cases hok2
      rw [ite_eq_right hout] at hHon2 hok2 hr2
      obtain ⟨ckA, rl3, cA2, logA2, hckA, hrl3, hcA2, hlogA2, hlenA2, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlenM3 hHon2 hok2
      cases ckA with
      | error e => rw [b1_run_ret] at hok3; cases hok3
      | ok uA =>
          dsimp only at hHon3 hok3 hr3; rw [run_ofOC] at hckA
          obtain ⟨fa, rl4, cA3, logA3, hfa, hrl4, hcA3, hlogA3, hlenA3, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlenA2 hHon3 hok3
          cases fa with
          | error e => rw [b1_run_ret] at hok4; cases hok4
          | ok a =>
              dsimp only at hHon4 hok4 hr4
              obtain ⟨fA, rl5, cA4, logA4, hfA, hrl5, hcA4, hlogA4, hlenA4, hHonA_wrap, hHon5, hok5, hr5⟩ :=
                nav_bindC_abs G hlenA3 hHon4 hok4
              cases fA with
              | error e => rw [b1_run_ret] at hok5; cases hok5
              | ok afterA =>
                  dsimp only at hHon5 hok5 hr5
                  have hHonA : Honest G (reaskL (pcsList cL gA.depth offA lvA cM3 cA3 a)
                      (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
                        (colEncLag (rootFp logN) (2 ^ logN) q) aroot rowsA logN (st.acc.claims.a.map toZClaim) (toOZ a) afterM)) logA3 :=
                    ((honest_bindC G _ cA3 _ logA3).mp hHonA_wrap).1
                  have hfARun : (pcsAtOC lo tag logN lr' q aroot rowsA st.acc.claims.a a afterM).run G = .ok afterA := by
                    rw [← toOC_run, B1OpenMAH.toOC_pcsAtT] at hfA; exact hfA
                  obtain ⟨ckH, rl6, cH2, logH2, hckH, hrl6, hcH2, hlogH2, hlenH2, _, hHon6, hok6, hr6⟩ :=
                    nav_bindC_abs G hlenA4 hHon5 hok5
                  cases ckH with
                  | error e => rw [b1_run_ret] at hok6; cases hok6
                  | ok uH =>
                      dsimp only at hHon6 hok6 hr6; rw [run_ofOC] at hckH
                      obtain ⟨fh, rl7, cH3, logH3, hfh, hrl7, hcH3, hlogH3, hlenH3, _, hHon7, hok7, hr7⟩ :=
                        nav_bindC_abs G hlenH2 hHon6 hok6
                      cases fh with
                      | error e => rw [b1_run_ret] at hok7; cases hok7
                      | ok h =>
                          dsimp only at hHon7 hok7 hr7
                          obtain ⟨fH, rl8, _, logH4, hfH, hrl8, _, hlogH4, _, hHonH_wrap, _, hok8, hr8⟩ :=
                            nav_bindC_abs G hlenH3 hHon7 hok7
                          cases fH with
                          | error e => rw [b1_run_ret] at hok8; cases hok8
                          | ok afterH =>
                              rw [b1_run_ret] at hok8
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok8)
                              have hHonH : Honest G (reaskL (pcsList cL gH.depth offH lvH cA4 cH3 h)
                                  (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
                                    (colEncLag (rootFp logN) (2 ^ logN) q) hroot rowsH logN
                                    ((st.acc.claims.h ++ [logup]).map toZClaim) (toOZ h) afterA)) logH3 :=
                                ((honest_bindC G _ cH3 _ logH3).mp hHonH_wrap).1
                              have hfHRun : (pcsAtOC lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) h afterA).run G =
                                  .ok afterH := by
                                rw [← toOC_run, B1OpenMAH.toOC_pcsAtT] at hfH; exact hfH
                              -- Instant prefix chain over opaque rl1..rl8
                              have hpH4 : logH4 <+: fullLog := by
                                rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, b1_rlog_ret, List.append_nil] at hpfx
                                rw [hlogH4, hlogH3, hlogH2, hlogA4, hlogA3, hlogA2, hlogM3, hlogM2]
                                simpa only [List.append_assoc] using hpfx
                              have hpH3 : logH3 <+: fullLog := (hlogH4 ▸ List.prefix_append _ _).trans hpH4
                              have hpH2 : logH2 <+: fullLog := (hlogH3 ▸ List.prefix_append _ _).trans hpH3
                              have hpA4 : logA4 <+: fullLog := (hlogH2 ▸ List.prefix_append _ _).trans hpH2
                              have hpA3 : logA3 <+: fullLog := (hlogA4 ▸ List.prefix_append _ _).trans hpA4
                              have hpA2 : logA2 <+: fullLog := (hlogA3 ▸ List.prefix_append _ _).trans hpA3
                              have hpM3 : logM3 <+: fullLog := (hlogA2 ▸ List.prefix_append _ _).trans hpA2
                              have hpM2 : logM2 <+: fullLog := (hlogM3 ▸ List.prefix_append _ _).trans hpM3
                              -- Query-length bounds for M, A, H
                              have hMle : (OC.queries G (maskVerifyOC lo tag (rootFp 9) (rootFp 12) mroot Sv
                                  ((st.acc.fs ++ st.acc.hostFs).map toMF) (toMO (ofMO mp.1)) st.tr)).length ≤
                                  (maskList cL offM lvM c cM2 (ofMO mp.1)).length := by
                                refine maskVerifyOC_queries_le lo G tag (mTab Sv (cosetPt (rootFp 12)) Tm) mroot Sv
                                  ((st.acc.fs ++ st.acc.hostFs).map toMF) (ofMO mp.1) st.tr cL offM c cM2 lvM hMaskLC h64 ?_ ?_
                                · rw [toMO_ofMO, hcM2, Nat.add_sub_cancel_left, ← hrl1, rlog_ofOC, ← hmp, run_ofOC,
                                    B1EpReask.maskProveOC_queries]
                                · intro x hx; rw [toMO_ofMO, ← hmp, run_ofOC] at hx
                                  have hco := B1EpReask.maskProveOC_cols_ok lo U hbij G tag Tm Sv
                                    ((st.acc.fs ++ st.acc.hostFs).map toMF) st.tr x (by rwa [hlvM] at hx)
                                  exact ⟨hco.1, hco.2.1, hco.2.2.1⟩
                              have hckAq := B1OpenMAH.checkOpeningOC_ok_queries G oA logN st.acc.claims.a afterM hckA
                              rw [hoAr] at hckAq
                              have hAle : (OC.queries G (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
                                  (colEncLag (rootFp logN) (2 ^ logN) q) aroot rowsA logN (st.acc.claims.a.map toZClaim)
                                  (toOZ a) afterM)).length ≤ (pcsList cL gA.depth offA lvA cM3 cA3 a).length :=
                                pcsVerifyOC_queries_le lo G tag gA.depth TA ⟨logN, 2 ^ lr', q, q⟩ _ _ aroot rowsA logN
                                  st.acc.claims.a a afterM cL offA cM3 cA3 lvA hALC h64
                                  (pcsStoredT_pvPQ_len G lvA gA TA logN lr' q rowsA aroot st.acc.claims.a afterM cM3 cA2 cA3 a
                                    hlogNA hdepthA hqA hrowsA (by omega)
                                    (by rw [hcA2, Nat.add_sub_cancel_left, ← hrl3, rlog_ofOC, hckAq]) hfa (by rw [hcA3, ← hrl4]))
                                  (fun x hx => by
                                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                                    rw [hlvA]
                                    exact B1DriveH.pcsStoredT_ok_cols lo G tag gA TA aroot st.acc.claims.a afterM
                                      cM3 cA2 cA2 a (by rw [← hlvA]; exact hfa) y hy)
                              have hckHq := B1OpenMAH.checkOpeningOC_ok_queries G oH logN (st.acc.claims.h ++ [logup]) afterA hckH
                              rw [hoHr] at hckHq
                              have hHle : (OC.queries G (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
                                  (colEncLag (rootFp logN) (2 ^ logN) q) hroot rowsH logN ((st.acc.claims.h ++ [logup]).map toZClaim)
                                  (toOZ h) afterA)).length ≤ (pcsList cL gH.depth offH lvH cA4 cH3 h).length :=
                                pcsVerifyOC_queries_le lo G tag gH.depth TH ⟨logN, 2 ^ lr', q, q⟩ _ _ hroot rowsH logN
                                  (st.acc.claims.h ++ [logup]) h afterA cL offH cA4 cH3 lvH hHLC h64
                                  (pcsStoredT_pvPQ_len G lvH gH TH logN lr' q rowsH hroot (st.acc.claims.h ++ [logup]) afterA
                                    cA4 cH2 cH3 h hlogNH hdepthH hqH hrowsH (by omega)
                                    (by rw [hcH2, Nat.add_sub_cancel_left, ← hrl6, rlog_ofOC, hckHq]) hfh (by rw [hcH3, ← hrl7]))
                                  (fun x hx => by
                                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                                    rw [hlvH]
                                    exact B1DriveH.pcsStoredT_ok_cols lo G tag gH TH hroot (st.acc.claims.h ++ [logup])
                                      afterA cA4 cH2 cH2 h (by rw [← hlvH]; exact hfh) y hy)
                              refine ⟨Classical.not_not.mp hnf, fun hOS => ?_, ?_, hfmRun, ?_, hckA, ?_, hfARun, ?_, hckH, ?_, hfHRun⟩
                              · rw [hOS, Bool.true_and, Bool.not_eq_true'] at hout
                                exact List.isEmpty_iff.mp (by simpa using hout)
                              · unfold maskFieldOC
                                exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                  (honest_reaskOnly_of_reaskL_le G _ _ logM2 fullLog hpM2 hHonM hMle)
                              · exact honest_reaskOnly_of_ofOC G _ _ cM3 logM3 fullLog hlenM3 (by rw [hrl3, ← hlogA2]; exact hpA2)
                                  (by dsimp only; rw [← rlog_ofOC, hrl3]; omega)
                              · unfold pcsAtOC
                                exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                  (honest_reaskOnly_of_reaskL_le G _ _ logA3 fullLog hpA3 hHonA hAle)
                              · exact honest_reaskOnly_of_ofOC G _ _ cA4 logA4 fullLog hlenA4 (by rw [hrl6, ← hlogH2]; exact hpH2)
                                  (by dsimp only; rw [← rlog_ofOC, hrl6]; omega)
                              · unfold pcsAtOC
                                exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                  (honest_reaskOnly_of_reaskL_le G _ _ logH3 fullLog hpH3 hHonH hHle)

/-- **IN-C stage replay**: an honest successful `incStageT` gives honesty + exact result of `incVerifyT` and `pushAll`. -/
theorem incStageT_ok_verify {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig)
    (C : NativeConfig) (s : NativeSample) (lr' q elr eq : ℕ) (before : WireRun.RunState Committed)
    (cL offTok c : ℕ) (log0 fullLog : List (QB L))
    (hc : log0.length = c) (hSv : 4 = C.input.lay.ns)
    (hlogN : (incShape C).logN = C.input.lay.logN) (hdepth : (incShape C).depth = C.input.lay.logN + lr')
    (hq : (incShape C).checks = q)
    (hrowsA : s.input.a.rows.length = C.input.lay.aRows)
    (hrowsH : ∀ ch, (s.input.h ch).rows.length = C.input.lay.hRows)
    (htlogN : (tokShape C).logN = C.input.pub.epLogN) (htdepth : (tokShape C).depth = C.input.pub.epLogN + elr)
    (htq : (tokShape C).checks = eq)
    (htrows1 : C.input.geo.epDataRows + epMaskRows = C.input.geo.epRows)
    (htrows2 : s.token.rows.length = C.input.geo.epRows)
    (hblkP : C.input.blk.path = (incShape C).depth) (hedP : C.input.ed.path = (tokShape C).depth)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries G (colLeafOC lo C.stageTag ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).cols i)
        ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ (incShape C).depth,
      (OC.queries G (colLeafOC lo C.stageTag (s.input.a.cols i) (s.input.a.salts i))).length = cL)
    (hHLC : ∀ ch, ∀ i < 2 ^ (incShape C).depth,
      (OC.queries G (colLeafOC lo C.stageTag ((s.input.h ch).cols i) ((s.input.h ch).salts i))).length = cL)
    (hTLC : ∀ i < 2 ^ (tokShape C).depth,
      (OC.queries G (colLeafOC lo C.stageTag (s.token.cols i) (s.token.salts i))).length = cL)
    (h64 : 64 ≤ L)
    (hlogTok : ∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag (tokShape C).depth s.token))[x]? = some qv →
      log0[offTok + x]? = some qv)
    (seg : StageSeg) (pairs : LivePairs) (census : Census) (afterTok : Tr) (inCI : InCI)
    (hok : (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
      lr' q elr eq before cL offTok c).run G = .ok ((seg, pairs, census, afterTok), inCI))
    (hpfx : log0 ++ rlog G (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
      lr' q elr eq before cL offTok c) <+: fullLog) :
    seg.bRoot = none ∧
    Honest G (incVerifyT lo C.input C.stageTag lr' q elr eq cL (incShape C).depth (tokShape C).depth offTok
      ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G) inCI C.tokenRoot seg before.transcript) fullLog ∧
    ∃ emitted,
      (incVerifyT lo C.input C.stageTag lr' q elr eq cL (incShape C).depth (tokShape C).depth offTok
        ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G) inCI C.tokenRoot seg before.transcript).run G =
        .ok ((emitted, []), afterTok) ∧
      pushAll before.joint.census .inC emitted = some census := by
  have hHon := B1InCStage.honest_incStageT lo U hbij G C s lr' q elr eq before cL offTok c log0 hc hSv hlogN hdepth hq
    hrowsA hrowsH htlogN htdepth htq htrows1 htrows2 hMaskLC hALC hHLC hTLC h64 hlogTok
  have hMeta := incStageT_ok_meta lo U hbij G C s lr' q elr eq before cL offTok c log0 hc
    ((seg, pairs, census, afterTok), inCI) hok
  generalize hlvTok_eq : (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G = lvTok at hHon hok hpfx hMeta ⊢
  unfold incStageT at hHon hok hpfx
  generalize hmTree_eq : tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m) = mTree at hHon hok hpfx
  obtain ⟨lvA, rlA, cA, logA, hlvA, _, hcA, hlogA, hlenA, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  obtain ⟨lvM, rlM, cM, logM, hlvM, _, hcM, hlogM, hlenM, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlenA hHon1 hok1
  obtain ⟨t1, rl1, c1, log1, ht1, hrl1, hc1, hlog1, hlen1, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlenM hHon2 hok2
  obtain ⟨p, rl2, c2, log2, hp, hrl2, hc2, hlog2, hlen2, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen1 hHon3 hok3
  by_cases hb : incAlphaBad (incCtx C.input.pub p.1) = true
  · rw [ite_eq_left hb, b1_run_ret] at hok4; cases hok4
  rw [ite_eq_right hb] at hHon4 hok4 hr4
  obtain ⟨lvH, rlH, cH, logH, hlvH, _, hcH, hlogH, hlenH, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen2 hHon4 hok4
  obtain ⟨tH, rl3, c3, log3, htH, hrl3, hc3, hlog3, hlen3, _, hHon6, hok6, hr6⟩ := nav_bindC_abs G hlenH hHon5 hok5
  unfold B1SlotLoop.ebindC at hHon6 hok6 hr6
  obtain ⟨r3, rl4, c4, log4, hsr, _, hc4, hlog4, hlen4, _, hHon7, hok7, hr7⟩ := nav_bindC_abs G hlen3 hHon6 hok6
  cases r3 with
  | error e => rw [b1_run_ret] at hok7; cases hok7
  | ok sr =>
      dsimp only at hHon7 hok7 hr7
      obtain ⟨fnat, rl5, c5, log5, hnat, _, hc5, hlog5, hlen5, hHonSl, hHon8, hok8, hr8⟩ := nav_bindC_abs G hlen4 hHon7 hok7
      cases fnat with
      | error e => rw [b1_run_ret] at hok8; cases hok8
      | ok native =>
          dsimp only at hHon8 hok8 hr8
          cases hrd : OwnedEndpoints.readSlots sr.1.2 native with
          | error e => rw [hrd, b1_run_ret] at hok8; cases hok8
          | ok r =>
              rw [hrd] at hHon8 hok8 hr8; dsimp only at hHon8 hok8 hr8
              obtain ⟨fop, rl6, c6, log6, hfop, hrl6, hc6, hlog6, hlen6, hHonMAH, hHon9, hok9, hr9⟩ :=
                nav_bindC_abs G hlen5 hHon8 hok8
              cases fop with
              | error e => rw [b1_run_ret] at hok9; cases hok9
              | ok opPair =>
                  obtain ⟨opened, mahI⟩ := opPair
                  dsimp only at hHon9 hok9 hr9
                  obtain ⟨fck, rl7, c7, log7, hfck, hrl7, hc7, hlog7, hlen7, _, hHon10, hok10, hr10⟩ :=
                    nav_bindC_abs G hlen6 hHon9 hok9
                  cases fck with
                  | error e => rw [b1_run_ret] at hok10; cases hok10
                  | ok uTok =>
                      dsimp only at hHon10 hok10 hr10; rw [run_ofOC] at hfck
                      obtain ⟨fcl, rl8, c8, log8, hfcl, hrl8, hc8, hlog8, hlen8, _, hHon11, hok11, hr11⟩ :=
                        nav_bindC_abs G hlen7 hHon10 hok10
                      cases fcl with
                      | error e => rw [b1_run_ret] at hok11; cases hok11
                      | ok close =>
                          dsimp only at hHon11 hok11 hr11
                          obtain ⟨fat, rl9, _, log9, hfat, _, _, hlog9, _, hHonTok_wrap, _, hok12, hr12⟩ :=
                            nav_bindC_abs G hlen8 hHon11 hok11
                          cases fat with
                          | error e => rw [b1_run_ret] at hok12; cases hok12
                          | ok afterT =>
                              rw [b1_run_ret] at hok12
                              by_cases hout : (!r.acc.claims.out.isEmpty) = true
                              · rw [ite_eq_left hout] at hok12; cases hok12
                              rw [ite_eq_right hout] at hok12
                              have houtNil : r.acc.claims.out = [] := List.isEmpty_iff.mp (by simpa using hout)
                              obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok12)
                              obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
                              obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
                              -- Instant prefix chain over opaque rlA..rl9
                              have hp9 : log9 <+: fullLog := by
                                rw [hr1, hr2, hr3, hr4, hr5] at hpfx
                                dsimp only [B1SlotLoop.ebindC] at hpfx
                                rw [hr6, hr7, hr8, hr9, hr10, hr11, hr12, b1_rlog_ret, List.append_nil] at hpfx
                                rw [hlog9, hlog8, hlog7, hlog6, hlog5, hlog4, hlog3, hlogH, hlog2, hlog1, hlogM, hlogA]
                                simpa only [List.append_assoc] using hpfx
                              have hp8 : log8 <+: fullLog := (hlog9 ▸ List.prefix_append _ _).trans hp9
                              have hp7 : log7 <+: fullLog := (hlog8 ▸ List.prefix_append _ _).trans hp8
                              have hp6 : log6 <+: fullLog := (hlog7 ▸ List.prefix_append _ _).trans hp7
                              have hp5 : log5 <+: fullLog := (hlog6 ▸ List.prefix_append _ _).trans hp6
                              have hp4 : log4 <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
                              have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
                              have hpH : logH <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
                              have hp2 : log2 <+: fullLog := (hlogH ▸ List.prefix_append _ _).trans hpH
                              have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
                              -- OpenMAH replay
                              obtain ⟨hnF, _, hMH, hMRun, hCkAH, hCkARun, hPA_H, hPARun, hCkHH, hCkHRun, hPH_H, hPHRun⟩ :=
                                openMAHT_ok_verify lo U hbij G C.stageTag 4 C.input.lay.ns s.input.m lvM (incShape C) (incShape C)
                                  s.input.a (s.input.h p.1) lvA lvH (QLInC.geoA C.input) (QLInC.geoH C.input) C.input.lay.logN lr' q
                                  C.input.lay.aRows C.input.lay.hRows ((readRoot lvA).getD zeroDig) ((readRoot lvH).getD zeroDig)
                                  ((readRoot lvM).getD zeroDig) C.input.lay.nFunctionals false C.input.lay.logupSumClaim r cL cA c c2 c5
                                  log5 fullLog hlen5 hSv hlogN hdepth hq hrowsA rfl hlogN hdepth hq (hrowsH p.1) rfl
                                  (by rw [← hlvM, run_ofOC, hmTree_eq]) (by rw [← hlvA, run_ofOC]) (by rw [← hlvH, run_ofOC])
                                  hMaskLC hALC (hHLC p.1) h64 hHonMAH opened mahI hfop (by rw [hrl6, ← hlog6]; exact hp6)
                              -- Slot loop replay + pushAll
                              have hSlRe := honest_mono_noFresh G _ log4 fullLog
                                (B1Verify.rlog_vStLoopReaskT G (C.input.bp (incCtx C.input.pub p.1))
                                  (incElog C.input.pub C.input.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero
                                  [] 0 sr.1.1 {} [] tH sr.2)
                                (stage_loop_replay_honest_of_accept G (C.input.bp (incCtx C.input.pub p.1))
                                  (incElog C.input.pub C.input.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero
                                  [] 0 sr.1.1 {} [] tH sr.2 c4 log4 native hHonSl hnat) hp4
                              have hSlRun : (vStLoopReaskT (C.input.bp (incCtx C.input.pub p.1))
                                  (incElog C.input.pub C.input.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero
                                  [] 0 sr.1.1 {} [] tH sr.2).run G = .ok native := by
                                rw [← toOC_run, B1Verify.toOC_vStLoopReaskT, ← toOC_vStLoopT _ _ _ _ _ _ _ _ _ _ _ _ _ c4, toOC_run]
                                exact hnat
                              have hcust := OwnedEndpoints.readSlots_custody sr.1.2 r native hrd
                              have hrAcc : r.acc = native.2.1 := by
                                unfold OwnedEndpoints.readSlots at hrd; split at hrd <;> cases hrd; rfl
                              have hrTr : r.tr = native.2.2.2 := hcust.2.2.2
                              have hPush : pushAll before.joint.census .inC native.2.2.1 = some r.census := by
                                rw [run_bindC, b1_run_ret] at hsr
                                obtain ⟨⟨slots0, st'⟩, hpl, hok_sr⟩ := B1SlotLoop.liftI_ok _
                                  (fun _ _ h => by cases h) _ sr hsr
                                have hst : st' = sr.1.2 := (Prod.mk.inj (Except.ok.inj hok_sr)).2
                                subst hst
                                rw [← hcust.1, hcust.2.2.1]
                                exact proveLoopT_census_pushAll G _ _ _ _ _ .inC Fp2.zero Fp2.zero Fp2.zero before.joint.census
                                  C.input.lay.ns 0 _ c3 slots0 sr.1.2 sr.2 rfl hpl
                              -- Token PCS replay
                              have hHonTok : Honest G (reaskL (pcsList cL (tokShape C).depth offTok lvTok c6 c8 close)
                                  (pcsVerifyOC lo C.stageTag ⟨C.input.pub.epLogN, 2 ^ elr, eq, eq⟩
                                    (cosetPt (rootFp (C.input.pub.epLogN + elr)))
                                    (colEncLag (rootFp C.input.pub.epLogN) (2 ^ C.input.pub.epLogN) eq)
                                    C.tokenRoot C.input.geo.epRows C.input.pub.epLogN (r.acc.claims.inp.map toZClaim)
                                    (toOZ close) opened.afterH)) log8 := ((honest_bindC G _ c8 _ log8).mp hHonTok_wrap).1
                              have hTokRun : (pcsAtOC lo C.stageTag C.input.pub.epLogN elr eq C.tokenRoot C.input.geo.epRows
                                  r.acc.claims.inp close opened.afterH).run G = .ok afterT := by
                                rw [← toOC_run, B1OpenMAH.toOC_pcsAtT] at hfat; exact hfat
                              have hckTq := B1InCStage.checkTokenEpOC_ok_queries G r.acc.claims.inp C.input.geo.epDataRows
                                C.input.pub.epN C.input.geo.epRows C.input.pub.epLogN opened.afterH htrows1 hfck
                              have hTokLe : (OC.queries G (pcsVerifyOC lo C.stageTag ⟨C.input.pub.epLogN, 2 ^ elr, eq, eq⟩
                                  (cosetPt (rootFp (C.input.pub.epLogN + elr)))
                                  (colEncLag (rootFp C.input.pub.epLogN) (2 ^ C.input.pub.epLogN) eq)
                                  C.tokenRoot C.input.geo.epRows C.input.pub.epLogN (r.acc.claims.inp.map toZClaim)
                                  (toOZ close) opened.afterH)).length ≤
                                  (pcsList cL (tokShape C).depth offTok lvTok c6 c8 close).length :=
                                pcsVerifyOC_queries_le lo G C.stageTag (tokShape C).depth s.token
                                  ⟨C.input.pub.epLogN, 2 ^ elr, eq, eq⟩ _ _ C.tokenRoot C.input.geo.epRows C.input.pub.epLogN
                                  r.acc.claims.inp close opened.afterH cL offTok c6 c8 lvTok hTLC h64
                                  (pcsStoredT_pvPQ_len G lvTok (tokShape C) s.token C.input.pub.epLogN elr eq C.input.geo.epRows
                                    C.tokenRoot r.acc.claims.inp opened.afterH c6 c7 c8 close htlogN htdepth htq htrows2
                                    (by omega) (by rw [hc7, Nat.add_sub_cancel_left, ← hrl7, rlog_ofOC, hckTq]) hfcl
                                    (by rw [hc8, ← hrl8]))
                                  (fun x hx => by
                                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                                    rw [← hlvTok_eq]
                                    exact B1DriveH.pcsStoredT_ok_cols lo G C.stageTag (tokShape C) s.token
                                      C.tokenRoot r.acc.claims.inp opened.afterH c6 c7 c7 close (by rw [hlvTok_eq]; exact hfcl) y hy)
                              have hTokH : Honest G (reaskOnly (pcsList cL (tokShape C).depth offTok lvTok c6 c8 close)
                                  (pcsAtOC lo C.stageTag C.input.pub.epLogN elr eq C.tokenRoot C.input.geo.epRows
                                    r.acc.claims.inp close opened.afterH)) fullLog := by
                                unfold pcsAtOC
                                exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                  (honest_reaskOnly_of_reaskL_le G _ _ log8 fullLog hp8 hHonTok hTokLe)
                              -- Path depth checks from hMeta
                              obtain ⟨_, close', hcl', _, _, _, _, _, _, hokM, hokA, hokH, hokT⟩ := hMeta
                              have hclEq : close = close' := (List.cons.inj hcl').1
                              subst hclEq
                              have hpdA : pathsDepth "stage IN-C A" C.input.blk.path 0 opened.aProof.columns = .ok () :=
                                pathsDepth_of_len _ _ 0 _ fun x hx => (hokA x hx).2.2.2.1.trans hblkP.symm
                              have hpdH : pathsDepth "stage IN-C H" C.input.blk.path 0 opened.hProof.columns = .ok () :=
                                pathsDepth_of_len _ _ 0 _ fun x hx => (hokH x hx).2.2.2.1.trans hblkP.symm
                              have hpdM : pathsDepth "M" Block.W16R2.maskPath 0 opened.maskProof.columns = .ok () :=
                                pathsDepth_of_len _ _ 0 _ fun x hx => (hokM x hx).2.2.2.1
                              have hpdT : pathsDepth "input token endpoint" C.input.ed.path 0 close.columns = .ok () :=
                                pathsDepth_of_len _ _ 0 _ fun x hx => (hokT x hx).2.2.2.1.trans hedP.symm
                              have hHeadH := honest_reaskOnly_of_ofOC G
                                (jOpsOC before.transcript (incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig)))
                                6 cM logM fullLog hlenM (by rw [hrl1, ← hlog1]; exact hp1) (jOpsOC_queries_le G _ _)
                              have hDrH := honest_reaskOnly_of_ofOC G (jcChVecOC t1 (incHeadDraws C.input.pub))
                                (incHeadDraws C.input.pub) c1 log1 fullLog hlen1 (by rw [hrl2, ← hlog2]; exact hp2)
                                (OC.length_queries_le G _ _ (jcChVecOC_bounded t1 _))
                              have hRH_H := honest_reaskOnly_of_ofOC G
                                (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.input.lay.hRows C.input.lay.logN))
                                3 cH logH fullLog hlenH (by rw [hrl3, ← hlog3]; exact hp3) (jOpsOC_queries_le G _ _)
                              have hCkTokH := honest_reaskOnly_of_ofOC G
                                (checkTokenEpOC r.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN opened.afterH)
                                (c8 - c6) c6 log6 fullLog hlen6 (by rw [hrl7, ← hlog7]; exact hp7)
                                (by rw [← rlog_ofOC, hrl7]; omega)
                              have ht1_eq : (reaskOnly ((List.range 6).map (cM + ·))
                                  (jOpsOC before.transcript (incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig)))).run G = t1 := by
                                rw [run_reaskOnly, ← run_ofOC, ht1]
                              have hp_eq : (reaskOnly ((List.range (incHeadDraws C.input.pub)).map (c1 + ·))
                                  (jcChVecOC t1 (incHeadDraws C.input.pub))).run G = p := by
                                rw [run_reaskOnly, ← run_ofOC, hp]
                              have htH_eq : (reaskOnly ((List.range 3).map (cH + ·))
                                  (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.input.lay.hRows C.input.lay.logN))).run G = tH := by
                                rw [run_reaskOnly, ← run_ofOC, htH]
                              refine ⟨rfl, ?_, native.2.2.1, ?_, hPush⟩
                              · unfold incVerifyT
                                simp only [OwnedEndpoints.Opened.core, List.length_cons, List.length_nil, ne_eq, not_true_eq_false,
                                  refuseIf, ↓reduceIte, hpdA, hpdH, hpdM, hpdT, List.headD_cons, Option.isSome_none, Bool.false_eq_true]
                                refine honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                                  honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                                  honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                                  honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                                  honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                                  honest_ebind0 G _ _ fullLog rfl trivial fun _ _ => ?_
                                refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hHeadH ?_
                                rw [ht1_eq]
                                refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hDrH ?_
                                rw [hp_eq]
                                refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hRH_H ?_
                                rw [htH_eq]
                                refine honest_ebind0 G _ _ fullLog (B1Verify.rlog_vStLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _ _) hSlRe fun r' hr' => ?_
                                rw [hSlRun] at hr'; cases Except.ok.inj hr'
                                rw [← hrAcc, ← hrTr]
                                simp only [hnF, not_true_eq_false, ↓reduceIte]
                                refine honest_ebind0 G _ _ fullLog rfl trivial fun _ _ => ?_
                                refine honest_ebind0 G _ _ fullLog (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl))
                                  (honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hMH trivial) fun t5 ht5 => ?_
                                rw [run_bind0, run_reaskOnly, hMRun, b1_run_ret] at ht5; cases Except.ok.inj ht5
                                refine honest_ebind0 G _ _ fullLog (rlog_reaskOnly G _ _) hCkAH fun _ _ => ?_
                                refine honest_ebind0 G _ _ fullLog (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl))
                                  (honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hPA_H trivial) fun t6 ht6 => ?_
                                rw [run_bind0, run_reaskOnly, hPARun, b1_run_ret] at ht6; cases Except.ok.inj ht6
                                refine honest_ebind0 G _ _ fullLog (rlog_reaskOnly G _ _) hCkHH fun _ _ => ?_
                                refine honest_ebind0 G _ _ fullLog (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl))
                                  (honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hPH_H trivial) fun t7 ht7 => ?_
                                rw [run_bind0, run_reaskOnly, hPHRun, b1_run_ret] at ht7; cases Except.ok.inj ht7
                                refine honest_ebind0 G _ _ fullLog (rlog_reaskOnly G _ _) hCkTokH fun _ _ => ?_
                                exact honest_ebind0 G _ _ fullLog (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl))
                                  (honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hTokH trivial) fun _ _ => trivial
                              · unfold incVerifyT
                                simp only [OwnedEndpoints.Opened.core, List.length_cons, List.length_nil, ne_eq, not_true_eq_false,
                                  refuseIf, ↓reduceIte, hpdA, hpdH, hpdM, hpdT, List.headD_cons, Option.isSome_none, Bool.false_eq_true,
                                  run_ebind0, b1_run_ret, run_bind0, ht1_eq, hp_eq, htH_eq, hSlRun, ← hrAcc, ← hrTr,
                                  hnF, run_reaskOnly, hMRun, hCkARun, hPARun, hCkHRun, hPHRun, hfck, hTokRun, withPre, houtNil]

/-- **Block stage replay**: an honest successful `blockStageT` gives honesty + exact result of every verifier block step
(`absorbA`, `absorbM`, `challenges`, `absorbH`, `slots`, `maskVerify`, `tower`) and `pushAll`. -/
theorem blockStageT_ok_verify {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (cL N c : ℕ) (log0 fullLog : List (QB L))
    (hc : log0.length = c)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries G (colLeafOC lo C.stageTag ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).cols i)
        ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).salts i))).length = cL)
    (hLC : B1Suffix.LeafCnt lo G cL N) (hNA : (QLBlock.bG C).a.lanes ≤ N) (hNH : (QLBlock.bG C).h.lanes ≤ N)
    (hN2 : (QLBlock.bG C).w2.lanes ≤ N) (hN3 : (jCfgV2 C.blockKey C.nttLog).later.w3.lanes ≤ N)
    (hN4 : (jCfgV2 C.blockKey C.nttLog).later.w4.lanes ≤ N)
    (hNM : ((jCfgV2 C.blockKey C.nttLog).later.w4.withRole .baseMask).lanes ≤ N) (h256 : 256 ≤ L)
    (hd : (jCfgV2 C.blockKey C.nttLog).later.w2.codeLog ≤ 64 ∧
      (jCfgV2 C.blockKey C.nttLog).later.w3.codeLog ≤ 64 ∧
      (jCfgV2 C.blockKey C.nttLog).later.w4.codeLog ≤ 64)
    (jf : JFrame) (pairs : LivePairs) (census : Census) (ending : Tr) (blkI : BlkI)
    (hok : (blockStageT lo U hbij C bad s k before cL c).run G = .ok ((jf, pairs, census, ending), blkI))
    (hpfx : log0 ++ rlog G (blockStageT lo U hbij C bad s k before cL c) <+: fullLog) :
    ∃ (tA t1 t4 tH trSlots afterMask : Tr) (bga : Fp2 × Fp2 × Fp2)
      (recs : List SlotRec) (acc : Acc) (emitted : List (Lane × TermClaim))
      (hs : List Block.ZClaim) (bal : Block.ZClaim) (sc : ZK60.B6b.TowerExec.BlockSrc),
      Honest G (reaskOnly ((List.range 6).map (blkI.offRootA + ·)) (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 before.transcript)) fullLog ∧
      (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 before.transcript).run G = some tA ∧
      Honest G (reaskOnly [blkI.offRootA + 6] (QLVComp.absMOC jf.maskRoot tA)) fullLog ∧
      (QLVComp.absMOC jf.maskRoot tA).run G = t1 ∧
      Honest G (reaskOnly [blkI.offSq1, blkI.offSq2, blkI.offSq3] (QLVComp.chalOC t1)) fullLog ∧
      (QLVComp.chalOC t1).run G = (t4, bga) ∧
      Honest G (reaskOnly ((List.range 6).map (blkI.offRootH + ·)) (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4)) fullLog ∧
      (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4).run G = some tH ∧
      Honest G (vLoopReaskT (C.middle k) k.val bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH blkI.slotIs) fullLog ∧
      (vLoopReaskT (C.middle k) k.val bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH blkI.slotIs).run G = .ok (recs, acc, emitted, trSlots) ∧
      pushAll before.joint.census (.block k.val) emitted = some census ∧
      (acc.fs ++ acc.hostFs).length = (C.middle k).nFunctionals ∧
      Honest G (reaskOnly (maskList cL blkI.offM blkI.lvM blkI.offMaskP blkI.endMaskP jf.maskOpen)
        (maskFieldOC lo C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs) jf.maskOpen trSlots)) fullLog ∧
      (maskFieldOC lo C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs) jf.maskOpen trSlots).run G = .ok afterMask ∧
      ZK60.J.Blk.splitLast (acc.claims.h ++ [(C.middle k).logupSumClaim]) = some (hs, bal) ∧
      ZK60.J.Blk.balanceOk bal = true ∧
      BlockSources.mapShieldClaims acc.claims.a hs bal = some sc ∧
      Honest G (againOf (verifyOfInfo lo C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
        jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower blkI.bInfo)
        blkI.bInfo.2.2) fullLog ∧
      (againOf (verifyOfInfo lo C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
        jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower blkI.bInfo)
        blkI.bInfo.2.2).run G = some ending ∧
      acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true := by
  have h64 : 64 ≤ L := by omega
  have hHon := B1BlkStage.honest_blockStageT lo U hbij G C bad s k before cL N c log0 hc hMaskLC hLC
    hNA hNH hN2 hN3 hN4 hNM h64 hd
  unfold blockStageT at hHon hok hpfx
  cases hpre : (C.middle k).preChecks with
  | error e => rw [hpre, b1_run_ret] at hok; cases hok
  | ok u =>
      rw [hpre] at hHon hok hpfx; dsimp only at hHon hok hpfx
      generalize hmTree_eq : tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) = mTree at hHon hok hpfx
      obtain ⟨ca, rlA, cA, logA, _, _, hcA, hlogA, hlenA, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
      obtain ⟨lvM, rlM, cM, logM, hlvM, _, hcM, hlogM, hlenM, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlenA hHon1 hok1
      obtain ⟨t1, rl1, c1, log1, ht1, hrl1, hc1, hlog1, hlen1, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlenM hHon2 hok2
      obtain ⟨b, rl2, c2, log2, hb_run, hrl2, hc2, hlog2, hlen2, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen1 hHon3 hok3
      obtain ⟨g, rl3, c3, log3, hg_run, hrl3, hc3, hlog3, hlen3, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen2 hHon4 hok4
      obtain ⟨a, rl4, c4, log4, ha_run, hrl4, hc4, hlog4, hlen4, _, hHon6, hok6, hr6⟩ := nav_bindC_abs G hlen3 hHon5 hok5
      by_cases hbad : bad k (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1) = true
      · rw [ite_eq_left hbad, b1_run_ret] at hok6; cases hok6
      rw [ite_eq_right hbad] at hHon6 hok6 hr6
      obtain ⟨ch, rlH, cH, logH, _, _, hcH, hlogH, hlenH, _, hHon7, hok7, hr7⟩ := nav_bindC_abs G hlen4 hHon6 hok6
      obtain ⟨tH, rl5, c5, log5, htH, hrl5, hc5, hlog5, hlen5, _, hHon8, hok8, hr8⟩ := nav_bindC_abs G hlenH hHon7 hok7
      unfold B1SlotLoop.ebindC at hHon8 hok8 hr8
      obtain ⟨r5, rl6, c6, log6, hss, _, hc6, hlog6, hlen6, _, hHon9, hok9, hr9⟩ := nav_bindC_abs G hlen5 hHon8 hok8
      cases r5 with
      | error e => rw [b1_run_ret] at hok9; cases hok9
      | ok ss =>
          dsimp only at hHon9 hok9 hr9
          obtain ⟨nx, rl7, c7, log7, hnx, _, hc7, hlog7, hlen7, hHonSl, hHon10, hok10, hr10⟩ := nav_bindC_abs G hlen6 hHon9 hok9
          cases nx with
          | error e => rw [b1_run_ret] at hok10; cases hok10
          | ok r =>
              dsimp only at hHon10 hok10 hr10
              cases hrd : OwnedEndpoints.readSlots ss.1.2 r with
              | error e => rw [hrd, b1_run_ret] at hok10; cases hok10
              | ok state =>
                  rw [hrd] at hHon10 hok10 hr10; dsimp only at hHon10 hok10 hr10
                  by_cases hnf : (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals
                  · rw [ite_eq_left hnf, b1_run_ret] at hok10; cases hok10
                  rw [ite_eq_right hnf] at hHon10 hok10 hr10
                  obtain ⟨mp, rl8, c8, log8, hmp, hrl8, hc8, hlog8, hlen8, _, hHon11, hok11, hr11⟩ :=
                    nav_bindC_abs G hlen7 hHon10 hok10
                  cases hpd : pathsDepth "M" (C.middle k).maskPath 0 (ofMO mp.1).columns with
                  | error e => rw [hpd, b1_run_ret] at hok11; cases hok11
                  | ok uM =>
                      rw [hpd] at hHon11 hok11 hr11; dsimp only at hHon11 hok11 hr11
                      obtain ⟨fm, rl9, c9, log9, hfm, _, hc9, hlog9, hlen9, hHonM_wrap, hHon12, hok12, hr12⟩ :=
                        nav_bindC_abs G hlen8 hHon11 hok11
                      cases fm with
                      | error e => rw [b1_run_ret] at hok12; cases hok12
                      | ok afterMask =>
                          dsimp only at hHon12 hok12 hr12
                          cases hsv : OwnedBlock.openingInput BlockSources.mapShieldClaims state.acc.claims.a
                              (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
                          | error e => rw [hsv, b1_run_ret] at hok12; cases hok12
                          | ok sv =>
                              rw [hsv] at hHon12 hok12 hr12; dsimp only at hHon12 hok12 hr12
                              obtain ⟨o, rl10, c10, log10, _, _, hc10, hlog10, hlen10, _, hHon13, hok13, hr13⟩ :=
                                nav_bindC_abs G hlen9 hHon12 hok12
                              cases o with
                              | mk r10 biOpt =>
                                  cases r10 with
                                  | error e => rw [b1_run_ret] at hok13; cases hok13
                                  | ok towerBytes =>
                                      dsimp only at hHon13 hok13 hr13
                                      obtain ⟨e, rl11, _, log11, htw, _, _, hlog11, _, hHonTw, _, hok14, hr14⟩ :=
                                        nav_bindC_abs G hlen10 hHon13 hok13
                                      cases e with
                                      | none => rw [b1_run_ret] at hok14; cases hok14
                                      | some endTr =>
                                          rw [b1_run_ret] at hok14
                                          dsimp only at hok14
                                          by_cases hbd : (!state.acc.claims.inp.isEmpty || !state.acc.claims.out.isEmpty) = true
                                          · rw [ite_eq_left hbd] at hok14; cases hok14
                                          rw [ite_eq_right hbd] at hok14
                                          have hio : state.acc.claims.inp.isEmpty = true ∧ state.acc.claims.out.isEmpty = true := by
                                            cases hi1 : state.acc.claims.inp.isEmpty <;> cases hi2 : state.acc.claims.out.isEmpty <;>
                                              simp only [hi1, hi2, Bool.not_false, Bool.not_true, Bool.true_or, Bool.or_true,
                                                Bool.false_or] at hbd
                                            · exact (hbd trivial).elim
                                            · exact (hbd trivial).elim
                                            · exact (hbd trivial).elim
                                            · exact ⟨rfl, rfl⟩
                                          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok14)
                                          obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
                                          obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
                                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
                                          -- Instant prefix chain over opaque rlA..rl11
                                          have hp11 : log11 <+: fullLog := by
                                            rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hpfx
                                            dsimp only [B1SlotLoop.ebindC] at hpfx
                                            rw [hr8, hr9, hr10, hr11] at hpfx
                                            rw [hsv] at hpfx; dsimp only at hpfx
                                            rw [hr12, hr13, hr14, b1_rlog_ret, List.append_nil] at hpfx
                                            rw [hlog11, hlog10, hlog9, hlog8, hlog7, hlog6, hlog5, hlogH, hlog4, hlog3,
                                              hlog2, hlog1, hlogM, hlogA]
                                            simpa only [List.append_assoc] using hpfx
                                          have hp10 : log10 <+: fullLog := (hlog11 ▸ List.prefix_append _ _).trans hp11
                                          have hp9 : log9 <+: fullLog := (hlog10 ▸ List.prefix_append _ _).trans hp10
                                          have hp8 : log8 <+: fullLog := (hlog9 ▸ List.prefix_append _ _).trans hp9
                                          have hp7 : log7 <+: fullLog := (hlog8 ▸ List.prefix_append _ _).trans hp8
                                          have hp6 : log6 <+: fullLog := (hlog7 ▸ List.prefix_append _ _).trans hp7
                                          have hp5 : log5 <+: fullLog := (hlog6 ▸ List.prefix_append _ _).trans hp6
                                          have hpH : logH <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
                                          have hp4 : log4 <+: fullLog := (hlogH ▸ List.prefix_append _ _).trans hpH
                                          have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
                                          have hp2 : log2 <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
                                          have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
                                          -- Unpack openingInput
                                          have hsl_bal : ∃ hs bal sc,
                                              ZK60.J.Blk.splitLast (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) = some (hs, bal) ∧
                                              ZK60.J.Blk.balanceOk bal = true ∧
                                              BlockSources.mapShieldClaims state.acc.claims.a hs bal = some sc := by
                                            unfold OwnedBlock.openingInput at hsv
                                            cases hsl : ZK60.J.Blk.splitLast (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
                                            | none => rw [hsl] at hsv; cases hsv
                                            | some p =>
                                                rw [hsl] at hsv; dsimp only [Bind.bind, Except.bind] at hsv
                                                cases hbal : ZK60.J.Blk.balanceOk p.2 with
                                                | false => simp [hbal] at hsv
                                                | true =>
                                                    simp only [hbal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsv
                                                    cases hsc : BlockSources.mapShieldClaims state.acc.claims.a p.1 p.2 with
                                                    | none => rw [hsc] at hsv; cases hsv
                                                    | some sc => exact ⟨p.1, p.2, sc, rfl, hbal, hsc⟩
                                          obtain ⟨hs, bal, sc, hsl, hbal, hsc⟩ := hsl_bal
                                          -- Split jRootOpsA = srcOps labA ar jSrcAV2 ++ [.absorb labM mr.toList]
                                          set ar := (ca.map fun r => r.oracle.root).getD C.blockKey
                                          set mr := (readRoot lvM).getD zeroDig
                                          set hr := (ch.map fun r => r.oracle.root).getD C.blockKey
                                          set tA := (jOpsOC before.transcript (ZK60.J.Blk.srcOps labA ar jSrcAV2)).run G
                                          have hqA_len := srcOps_labA_queries_len G h256 before.transcript ar jSrcAV2
                                          have hqAM : rl1 = OC.queries G (jOpsOC before.transcript (ZK60.J.Blk.srcOps labA ar jSrcAV2)) ++
                                              OC.queries G (QLVComp.absMOC mr tA) := by
                                            rw [← hrl1, rlog_ofOC]
                                            exact jOpsOC_append_queries G before.transcript (ZK60.J.Blk.srcOps labA ar jSrcAV2) [.absorb labM mr.toList]
                                          have ht1_split : (QLVComp.absMOC mr tA).run G = t1 := by
                                            rw [← ht1, run_ofOC]
                                            exact (jOpsOC_append_run G before.transcript (ZK60.J.Blk.srcOps labA ar jSrcAV2) [.absorb labM mr.toList]).symm
                                          have hAbsA_H : Honest G (reaskOnly ((List.range 6).map (cM + ·))
                                              (QLVComp.absSrcOC labA ar jSrcAV2 before.transcript)) fullLog := by
                                            unfold QLVComp.absSrcOC
                                            refine honest_reaskOnly_bind_ret G _ _ _ fullLog ?_
                                            refine honest_reaskOnly_block G _ cM 6 fullLog (by omega) fun i hi => ?_
                                            have hg : log1[cM + i]? = (OC.queries G (jOpsOC before.transcript (ZK60.J.Blk.srcOps labA ar jSrcAV2)))[i]? := by
                                              rw [hlog1, b1_getElem?_off _ _ _ i hlenM, hqAM, List.getElem?_append_left hi]
                                            rw [List.getElem?_eq_getElem hi] at hg ⊢
                                            exact b1_get_pfx hp1 hg
                                          have hAbsM_H : Honest G (reaskOnly [cM + 6] (QLVComp.absMOC mr tA)) fullLog := by
                                            have hlist : ([cM + 6] : List ℕ) = (List.range 1).map ((cM + 6) + ·) := rfl
                                            rw [hlist]
                                            refine honest_reaskOnly_block G _ (cM + 6) 1 fullLog (jOpsOC_queries_le G _ _) fun i hi => ?_
                                            have hg : log1[(cM + 6) + i]? = (OC.queries G (QLVComp.absMOC mr tA))[i]? := by
                                              rw [hlog1, Nat.add_assoc, b1_getElem?_off _ _ _ (6 + i) hlenM, hqAM,
                                                List.getElem?_append_right (by omega), hqA_len, Nat.add_sub_cancel_left]
                                            rw [List.getElem?_eq_getElem hi] at hg ⊢
                                            exact b1_get_pfx hp1 hg
                                          rw [run_ofOC] at hb_run hg_run ha_run
                                          have hChal_H : Honest G (reaskOnly [c1, c2, c3] (QLVComp.chalOC t1)) fullLog :=
                                            chalOC_reaskOnly G h64 t1 c1 c2 c3 log1 log2 log3 fullLog hlen1
                                              (by rw [hlog2, hrl2]) hlen2 (by rw [hlog3, hb_run, hrl3]) hlen3
                                              (by rw [hb_run, hg_run, hrl4, ← hlog4]; exact hp4)
                                          have hChal_run : (QLVComp.chalOC t1).run G = (a.2, (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)) := by
                                            unfold QLVComp.chalOC; simp only [OC.run_bind, OC.run, hb_run, hg_run, ha_run]
                                          have hAbsH_H : Honest G (reaskOnly ((List.range 6).map (cH + ·))
                                              (QLVComp.absSrcOC labH hr jSrcHV2 a.2)) fullLog := by
                                            unfold QLVComp.absSrcOC
                                            exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                              (honest_reaskOnly_of_ofOC G _ 6 cH logH fullLog hlenH
                                                (by rw [hlog5] at hp5; rwa [← hrl5] at hp5) (jOpsOC_queries_le G _ _))
                                          have htH_run : (QLVComp.absSrcOC labH hr jSrcHV2 a.2).run G = some tH := by
                                            unfold QLVComp.absSrcOC; rw [OC.run_bind]; exact congrArg some (by rw [← run_ofOC]; exact htH)
                                          -- Slot replay + pushAll
                                          have hSlRe := honest_mono_noFresh G _ log6 fullLog
                                            (B1Verify.rlog_vLoopReaskT G (C.middle k) k.val
                                              (challengeFp2Of b.1) (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0 ss.1.1 {} [] tH ss.2)
                                            (loop_replay_honest_of_accept G (C.middle k) k.val
                                              (challengeFp2Of b.1) (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0 ss.1.1 {} [] tH ss.2
                                              c6 log6 r hHonSl hnx) hp6
                                          have hSlRun : (vLoopReaskT (C.middle k) k.val (challengeFp2Of b.1) (challengeFp2Of g.1)
                                              (challengeFp2Of a.1) [] 0 ss.1.1 {} [] tH ss.2).run G = .ok r := by
                                            rw [← toOC_run, B1Verify.toOC_vLoopReaskT, ← toOC_vLoopT _ _ _ _ _ _ _ _ _ _ _ _ c6, toOC_run]
                                            exact hnx
                                          have hcust := OwnedEndpoints.readSlots_custody ss.1.2 state r hrd
                                          have hrAcc : state.acc = r.2.1 := by
                                            unfold OwnedEndpoints.readSlots at hrd; split at hrd <;> cases hrd; rfl
                                          have hrTr : state.tr = r.2.2.2 := hcust.2.2.2
                                          have hPush : pushAll before.joint.census (.block k.val) r.2.2.1 = some state.census := by
                                            rw [run_bindC, b1_run_ret] at hss
                                            obtain ⟨⟨slots0, st'⟩, hpl, hok_ss⟩ := B1SlotLoop.liftI_ok _
                                              (fun _ _ h => by cases h) _ ss hss
                                            have hst : st' = ss.1.2 := (Prod.mk.inj (Except.ok.inj hok_ss)).2
                                            subst hst
                                            rw [← hcust.1, hcust.2.2.1]
                                            exact proveLoopT_census_pushAll G _ _ _ _ _ (.block k.val) _ _ _
                                              before.joint.census (C.middle k).geom.slots.length 0 _ c5 slots0 ss.1.2 ss.2 rfl hpl
                                          -- Mask replay
                                          have hHonM : Honest G (reaskL (maskList cL cA lvM c7 c8 (ofMO mp.1))
                                              (maskVerifyOC lo C.stageTag (rootFp 9) (rootFp 12) mr 23
                                                ((state.acc.fs ++ state.acc.hostFs).map toMF) (toMO (ofMO mp.1)) state.tr)) log8 :=
                                            ((honest_bindC G _ c8 _ log8).mp hHonM_wrap).1
                                          have hfmRun : (maskFieldOC lo C.stageTag 23 mr (state.acc.fs ++ state.acc.hostFs) (ofMO mp.1) state.tr).run G =
                                              .ok afterMask := by
                                            rw [run_bindC, run_reaskL, b1_run_ret] at hfm
                                            unfold maskFieldOC; rw [OC.run_bind]; exact hfm
                                          have hMle : (OC.queries G (maskVerifyOC lo C.stageTag (rootFp 9) (rootFp 12) mr 23
                                              ((state.acc.fs ++ state.acc.hostFs).map toMF) (toMO (ofMO mp.1)) state.tr)).length ≤
                                              (maskList cL cA lvM c7 c8 (ofMO mp.1)).length := by
                                            refine maskVerifyOC_queries_le lo G C.stageTag (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)
                                              mr 23 ((state.acc.fs ++ state.acc.hostFs).map toMF) (ofMO mp.1) state.tr cL cA c7 c8 lvM hMaskLC h64 ?_ ?_
                                            · rw [toMO_ofMO, hc8, Nat.add_sub_cancel_left, ← hrl8, rlog_ofOC, ← hmp, run_ofOC,
                                                B1EpReask.maskProveOC_queries]
                                            · intro x hx; rw [toMO_ofMO, ← hmp, run_ofOC] at hx
                                              have hco := B1EpReask.maskProveOC_cols_ok lo U hbij G C.stageTag (s.middle k).mask 23
                                                ((state.acc.fs ++ state.acc.hostFs).map toMF) state.tr x
                                                (by rwa [← hlvM, run_ofOC, ← hmTree_eq] at hx)
                                              exact ⟨hco.1, hco.2.1, hco.2.2.1⟩
                                          have hMask_H : Honest G (reaskOnly (maskList cL cA lvM c7 c8 (ofMO mp.1))
                                              (maskFieldOC lo C.stageTag 23 mr (state.acc.fs ++ state.acc.hostFs) (ofMO mp.1) state.tr)) fullLog := by
                                            unfold maskFieldOC
                                            exact honest_reaskOnly_bind_ret G _ _ _ fullLog
                                              (honest_reaskOnly_of_reaskL_le G _ _ log8 fullLog hp8 hHonM hMle)
                                          -- Tower replay (towerStepT already ran againOf with rlog = []!)
                                          have hTw_eq : B1BlockEnd.towerStepT lo C ar hr state.acc.claims.a
                                              (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) towerBytes afterMask (biOpt.getD default) =
                                              againOf (verifyOfInfo lo C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
                                                ar hr (state.acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
                                                towerBytes (biOpt.getD default)) (biOpt.getD default).2.2 := by
                                            unfold B1BlockEnd.towerStepT
                                            rw [hsl]; dsimp only; rw [ite_eq_left hbal, hsc]
                                          have hTw_H : Honest G (againOf (verifyOfInfo lo C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
                                              ar hr (state.acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
                                              towerBytes (biOpt.getD default)) (biOpt.getD default).2.2) fullLog := by
                                            rw [← hTw_eq]
                                            exact honest_mono_noFresh G _ log10 fullLog (B1BlockEnd.rlog_towerStepT lo G _ _ _ _ _ _ _ _) hHonTw hp10
                                          have hTw_run : (againOf (verifyOfInfo lo C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
                                              ar hr (state.acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
                                              towerBytes (biOpt.getD default)) (biOpt.getD default).2.2).run G = some endTr := by
                                            rw [← hTw_eq]; exact htw
                                          refine ⟨tA, t1, a.2, tH, state.tr, afterMask,
                                            (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1),
                                            r.1, state.acc, r.2.2.1, hs, bal, sc,
                                            hAbsA_H, by unfold QLVComp.absSrcOC; rw [OC.run_bind]; rfl,
                                            hAbsM_H, ht1_split, hChal_H, hChal_run,
                                            hAbsH_H, htH_run,
                                            hSlRe, by rw [hrAcc, hrTr]; exact hSlRun, hPush,
                                            Classical.not_not.mp hnf, hMask_H, hfmRun, hsl, hbal, hsc,
                                            hTw_H, hTw_run, hio.1, hio.2⟩

/-- **OUT-C stage replay**: an honest successful `outcStageT` gives honesty + exact result of `outcVerifyT` and `pushAll`. -/
theorem outcStageT_ok_verify {lr : LeafRule} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig)
    (C : NativeConfig) (s : NativeSample) (lr' q : ℕ) (before : WireRun.RunState Committed)
    (cL c : ℕ) (log0 fullLog : List (QB L))
    (hc : log0.length = c) (hSv : 8 = C.output.lay.ns)
    (hlogN : (outShape C).logN = C.output.lay.logN) (hdepth : (outShape C).depth = C.output.lay.logN + lr')
    (hq : (outShape C).checks = q)
    (hrowsA : s.output.a.rows.length = C.output.lay.aRows)
    (hrowsH : ∀ ch, (s.output.h ch).rows.length = C.output.lay.hRows)
    (hblkP : C.output.blk.path = (outShape C).depth)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries G (colLeafOC lo C.stageTag ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).cols i)
        ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ (outShape C).depth,
      (OC.queries G (colLeafOC lo C.stageTag (s.output.a.cols i) (s.output.a.salts i))).length = cL)
    (hHLC : ∀ ch, ∀ i < 2 ^ (outShape C).depth,
      (OC.queries G (colLeafOC lo C.stageTag ((s.output.h ch).cols i) ((s.output.h ch).salts i))).length = cL)
    (h64 : 64 ≤ L)
    (seg : StageSeg) (pairs : LivePairs) (census : Census) (afterH : Tr) (outCI : OutCI)
    (hok : (outcStageT lo U hbij C s lr' q before cL c).run G = .ok ((seg, pairs, census, afterH), outCI))
    (hpfx : log0 ++ rlog G (outcStageT lo U hbij C s lr' q before cL c) <+: fullLog) :
    Honest G (outcVerifyT lo C.output C.stageTag lr' q cL (outShape C).depth outCI seg before.transcript) fullLog ∧
    ∃ emitted,
      (outcVerifyT lo C.output C.stageTag lr' q cL (outShape C).depth outCI seg before.transcript).run G =
        .ok ((emitted, []), afterH) ∧
      pushAll before.joint.census .outC emitted = some census := by
  have hHon := B1OutCStage.honest_outcStageT lo U hbij G C s lr' q before cL c log0 hc hSv hlogN hdepth hq
    hrowsA hrowsH hMaskLC hALC hHLC h64
  have hMeta := outcStageT_ok_meta lo U hbij G C s lr' q before cL c log0 hc ((seg, pairs, census, afterH), outCI) hok
  unfold outcStageT at hHon hok hpfx
  generalize hmTree_eq : tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m) = mTree at hHon hok hpfx
  obtain ⟨lvA, rlA, cA, logA, hlvA, _, hcA, hlogA, hlenA, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  obtain ⟨lvM, rlM, cM, logM, hlvM, _, hcM, hlogM, hlenM, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlenA hHon1 hok1
  obtain ⟨t1, rl1, c1, log1, ht1, hrl1, hc1, hlog1, hlen1, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlenM hHon2 hok2
  obtain ⟨p, rl2, c2, log2, hp, hrl2, hc2, hlog2, hlen2, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen1 hHon3 hok3
  by_cases hb : outcAlphaBad p.1 = true
  · rw [ite_eq_left hb, b1_run_ret] at hok4; cases hok4
  rw [ite_eq_right hb] at hHon4 hok4 hr4
  obtain ⟨lvH, rlH, cH, logH, hlvH, _, hcH, hlogH, hlenH, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen2 hHon4 hok4
  obtain ⟨tH, rl3, c3, log3, htH, hrl3, hc3, hlog3, hlen3, _, hHon6, hok6, hr6⟩ := nav_bindC_abs G hlenH hHon5 hok5
  unfold B1SlotLoop.ebindC at hHon6 hok6 hr6
  obtain ⟨r3, rl4, c4, log4, hsr, _, hc4, hlog4, hlen4, _, hHon7, hok7, hr7⟩ := nav_bindC_abs G hlen3 hHon6 hok6
  cases r3 with
  | error e => rw [b1_run_ret] at hok7; cases hok7
  | ok sr =>
      dsimp only at hHon7 hok7 hr7
      obtain ⟨fnat, rl5, c5, log5, hnat, _, hc5, hlog5, hlen5, hHonSl, hHon8, hok8, hr8⟩ := nav_bindC_abs G hlen4 hHon7 hok7
      cases fnat with
      | error e => rw [b1_run_ret] at hok8; cases hok8
      | ok native =>
          dsimp only at hHon8 hok8 hr8
          cases hrd : OwnedEndpoints.readSlots sr.1.2 native with
          | error e => rw [hrd, b1_run_ret] at hok8; cases hok8
          | ok r =>
              rw [hrd] at hHon8 hok8 hr8; dsimp only at hHon8 hok8 hr8
              obtain ⟨fop, rl6, _, log6, hfop, hrl6, _, hlog6, _, hHonMAH, _, hok9, hr9⟩ := nav_bindC_abs G hlen5 hHon8 hok8
              cases fop with
              | error e => rw [b1_run_ret] at hok9; cases hok9
              | ok opPair =>
                  obtain ⟨opened, mahI⟩ := opPair
                  rw [b1_run_ret] at hok9
                  by_cases hinp : (!r.acc.claims.inp.isEmpty) = true
                  · rw [ite_eq_left hinp] at hok9; cases hok9
                  rw [ite_eq_right hinp] at hok9
                  have hinpNil : r.acc.claims.inp = [] := List.isEmpty_iff.mp (by simpa using hinp)
                  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok9)
                  obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
                  obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
                  -- Instant prefix chain over opaque rlA..rl6
                  have hp6 : log6 <+: fullLog := by
                    rw [hr1, hr2, hr3, hr4, hr5] at hpfx
                    dsimp only [B1SlotLoop.ebindC] at hpfx
                    rw [hr6, hr7, hr8, hr9, b1_rlog_ret, List.append_nil] at hpfx
                    rw [hlog6, hlog5, hlog4, hlog3, hlogH, hlog2, hlog1, hlogM, hlogA]
                    simpa only [List.append_assoc] using hpfx
                  have hp5 : log5 <+: fullLog := (hlog6 ▸ List.prefix_append _ _).trans hp6
                  have hp4 : log4 <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
                  have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
                  have hpH : logH <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
                  have hp2 : log2 <+: fullLog := (hlogH ▸ List.prefix_append _ _).trans hpH
                  have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
                  -- OpenMAH replay
                  have hgeoA : QLVStage.ogeoA C.output = QLOutC.geoA C.output := rfl
                  have hgeoH : QLVStage.ogeoH C.output = QLOutC.geoH C.output := rfl
                  obtain ⟨hnF, houtNil, hMH, hMRun, hCkAH, hCkARun, hPA_H, hPARun, hCkHH, hCkHRun, hPH_H, hPHRun⟩ :=
                    openMAHT_ok_verify lo U hbij G C.stageTag 8 C.output.lay.ns s.output.m lvM (outShape C) (outShape C)
                      s.output.a (s.output.h p.1) lvA lvH (QLVStage.ogeoA C.output) (QLVStage.ogeoH C.output) C.output.lay.logN lr' q
                      C.output.lay.aRows C.output.lay.hRows ((readRoot lvA).getD zeroDig) ((readRoot lvH).getD zeroDig)
                      ((readRoot lvM).getD zeroDig) C.output.lay.nFunctionals true C.output.lay.logupSumClaim r cL cA c c2 c5
                      log5 fullLog hlen5 hSv hlogN hdepth hq hrowsA rfl hlogN hdepth hq (hrowsH p.1) rfl
                      (by rw [← hlvM, run_ofOC, hmTree_eq]) (by rw [← hlvA, run_ofOC]) (by rw [← hlvH, run_ofOC])
                      hMaskLC hALC (hHLC p.1) h64 (by rw [hgeoA, hgeoH]; exact hHonMAH) opened mahI
                      (by rw [hgeoA, hgeoH]; exact hfop) (by rw [hgeoA, hgeoH, hrl6, ← hlog6]; exact hp6)
                  have hOutNil : r.acc.claims.out = [] := houtNil rfl
                  -- Slot replay + pushAll
                  have hSlRe := honest_mono_noFresh G _ log4 fullLog
                    (B1Verify.rlog_vStLoopReaskT G C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                      (OutcV.bga p.1).1 (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2 [] 0 sr.1.1 {} [] tH sr.2)
                    (stage_loop_replay_honest_of_accept G C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                      (OutcV.bga p.1).1 (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2 [] 0 sr.1.1 {} [] tH sr.2 c4 log4 native hHonSl hnat) hp4
                  have hSlRun : (vStLoopReaskT C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                      (OutcV.bga p.1).1 (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2 [] 0 sr.1.1 {} [] tH sr.2).run G = .ok native := by
                    rw [← toOC_run, B1Verify.toOC_vStLoopReaskT, ← toOC_vStLoopT _ _ _ _ _ _ _ _ _ _ _ _ _ c4, toOC_run]
                    exact hnat
                  have hcust := OwnedEndpoints.readSlots_custody sr.1.2 r native hrd
                  have hrAcc : r.acc = native.2.1 := by
                    unfold OwnedEndpoints.readSlots at hrd; split at hrd <;> cases hrd; rfl
                  have hrTr : r.tr = native.2.2.2 := hcust.2.2.2
                  have hPush : pushAll before.joint.census .outC native.2.2.1 = some r.census := by
                    rw [run_bindC, b1_run_ret] at hsr
                    obtain ⟨⟨slots0, st'⟩, hpl, hok_sr⟩ := B1SlotLoop.liftI_ok _
                      (fun _ _ h => by cases h) _ sr hsr
                    have hst : st' = sr.1.2 := (Prod.mk.inj (Except.ok.inj hok_sr)).2
                    subst hst
                    rw [← hcust.1, hcust.2.2.1]
                    exact proveLoopT_census_pushAll G _ _ _ _ _ .outC _ _ _ before.joint.census
                      C.output.lay.ns 0 _ c3 slots0 sr.1.2 sr.2 rfl hpl
                  -- Path depth checks from hMeta
                  obtain ⟨_, _, _, _, _, _, _, _, hokM, hokA, hokH⟩ := hMeta
                  have hpdA : pathsDepth "stage OUT-C A" C.output.blk.path 0 opened.aProof.columns = .ok () :=
                    pathsDepth_of_len _ _ 0 _ fun x hx => (hokA x hx).2.2.2.1.trans hblkP.symm
                  have hpdH : pathsDepth "stage OUT-C H" C.output.blk.path 0 opened.hProof.columns = .ok () :=
                    pathsDepth_of_len _ _ 0 _ fun x hx => (hokH x hx).2.2.2.1.trans hblkP.symm
                  have hpdM : pathsDepth "M" Block.W16R2.maskPath 0 opened.maskProof.columns = .ok () :=
                    pathsDepth_of_len _ _ 0 _ fun x hx => (hokM x hx).2.2.2.1
                  have hHeadH := honest_reaskOnly_of_ofOC G
                    (jOpsOC before.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig)))
                    6 cM logM fullLog hlenM (by rw [hrl1, ← hlog1]; exact hp1) (jOpsOC_queries_le G _ _)
                  have hDrH := honest_reaskOnly_of_ofOC G (jcChVecOC t1 2) 2 c1 log1 fullLog hlen1
                    (by rw [hrl2, ← hlog2]; exact hp2) (OC.length_queries_le G _ _ (jcChVecOC_bounded t1 2))
                  have hRH_H := honest_reaskOnly_of_ofOC G
                    (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.output.bp.hRows C.output.bp.logCols))
                    3 cH logH fullLog hlenH (by rw [hrl3, ← hlog3]; exact hp3) (jOpsOC_queries_le G _ _)
                  have ht1_eq : (reaskOnly ((List.range 6).map (cM + ·))
                      (jOpsOC before.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig)))).run G = t1 := by
                    rw [run_reaskOnly, ← run_ofOC, ht1]
                  have hp_eq : (reaskOnly ((List.range 2).map (c1 + ·)) (jcChVecOC t1 2)).run G = p := by
                    rw [run_reaskOnly, ← run_ofOC, hp]
                  have htH_eq : (reaskOnly ((List.range 3).map (cH + ·))
                      (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.output.bp.hRows C.output.bp.logCols))).run G = tH := by
                    rw [run_reaskOnly, ← run_ofOC, htH]
                  clear hHon hok hpfx hHon1 hok1 hr1 hHon2 hok2 hr2 hHon3 hok3 hr3 hHon4 hok4 hr4 hHon5 hok5 hr5 hHon6 hok6 hr6 hHon7 hok7 hr7 hHon8 hok8 hr8 hok9 hr9
                  refine ⟨?_, native.2.2.1, ?_, hPush⟩
                  · unfold outcVerifyT
                    simp only [OwnedEndpoints.Opened.core, List.length_nil, ne_eq, not_true_eq_false, Option.isSome_none,
                      Bool.false_eq_true, or_self, refuseIf, ↓reduceIte, hpdA, hpdH, hpdM]
                    refine honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                      honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                      honest_ebind0 G _ _ fullLog rfl trivial fun _ _ =>
                      honest_ebind0 G _ _ fullLog rfl trivial fun _ _ => ?_
                    refine honest_ebind0 G _ _ fullLog
                      (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
                        B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
                        B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
                        B1Verify.rlog_bind0 G _ _ (B1Verify.rlog_vStLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => rfl)
                      ?_ fun r' hr' => ?_
                    · refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hHeadH ?_
                      rw [ht1_eq]
                      refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hDrH ?_
                      rw [hp_eq]
                      refine honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hRH_H ?_
                      rw [htH_eq]
                      exact honest_bind0 G _ _ fullLog (B1Verify.rlog_vStLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _ _) hSlRe trivial
                    · rw [run_bind0, ht1_eq, run_bind0, hp_eq, run_bind0, htH_eq, run_bind0, hSlRun, b1_run_ret] at hr'
                      cases Except.ok.inj hr'
                      rw [← hrAcc, ← hrTr]
                      simp only [hnF, not_true_eq_false, ↓reduceIte]
                      refine honest_ebind0 G _ _ fullLog rfl trivial fun _ _ => ?_
                      refine honest_ebind0 G _ _ fullLog (B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl))
                        (honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hMH trivial) fun t5 ht5 => ?_
                      rw [run_bind0, run_reaskOnly, hMRun, b1_run_ret] at ht5; cases Except.ok.inj ht5
                      simp only [hOutNil, not_true_eq_false, ↓reduceIte]
                      rw [B1Verify.ebind0, B1Verify.bind0, honest_bindC, b1_rlog_ret, List.append_nil, b1_run_ret]
                      refine ⟨trivial, ?_⟩
                      dsimp only
                      rw [B1Verify.ebind0, B1Verify.bind0, honest_bindC, rlog_reaskOnly, List.append_nil, run_reaskOnly, hCkARun]
                      constructor
                      · with_reducible exact hCkAH
                      dsimp only
                      rw [B1Verify.ebind0, B1Verify.bind0, honest_bindC, B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl),
                        List.append_nil, run_bind0, run_reaskOnly, hPARun, b1_run_ret]
                      refine ⟨honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hPA_H trivial, ?_⟩; dsimp only [withPre]
                      rw [B1Verify.ebind0, B1Verify.bind0, honest_bindC, rlog_reaskOnly, List.append_nil, run_reaskOnly, hCkHRun]
                      refine ⟨hCkHH, ?_⟩; dsimp only
                      rw [B1Verify.ebind0, B1Verify.bind0, honest_bindC, B1Verify.rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl),
                        List.append_nil, run_bind0, run_reaskOnly, hPHRun, b1_run_ret]
                      exact ⟨honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hPH_H trivial, trivial⟩
                  · unfold outcVerifyT
                    simp only [OwnedEndpoints.Opened.core, List.length_nil, ne_eq, not_true_eq_false, Option.isSome_none,
                      Bool.false_eq_true, or_self, refuseIf, ↓reduceIte, hpdA, hpdH, hpdM, run_ebind0, b1_run_ret,
                      run_bind0, ht1_eq, hp_eq, htH_eq, hSlRun, ← hrAcc, ← hrTr, hnF, run_reaskOnly, hMRun,
                      hOutNil, hCkARun, hPARun, hCkHRun, hPHRun, withPre, hinpNil]

end StageVerify

/-! ## 4. Full receipt verifier honesty (`honest_verifyT`) and deployed prover honesty (`honest_topT`) -/

section VerifyTop

private theorem decodeJAttachment_ok_decodeJoint (J : JointGeo) (bytes : List UInt8) (pf : DecodedOutAttachment)
    (h : decodeJAttachment J bytes = .ok pf) : decodeJoint J bytes = some (pf.first, pf.tail) := by
  unfold decodeJAttachment at h
  cases hd : decodeJoint J bytes with
  | none => rw [hd] at h; cases h
  | some p => rw [hd] at h; cases Except.ok.inj h; rfl

private theorem finishCensusProjection_some (p : JRunInterface.JointProgress) (cn : Census)
    (h : finishCensusProjection p = some cn) : censusFinish p.census = some cn := by
  unfold finishCensusProjection at h
  split_ifs at h
  exact h

private theorem shield_dec_consts (P : ShieldInstance) :
    let C := shieldConfigR lrV2 P
    C.input.blk.path = (incShape C).depth ∧
    C.input.ed.path = (tokShape C).depth ∧
    C.input.ed.encCols ≤ 2 ^ 64 ∧
    (jInStageGeom C.input).g.maskDom ≤ 2 ^ 64 ∧
    (jInStageGeom C.input).g.blk.encCols ≤ 2 ^ 64 ∧
    C.output.blk.path = (outShape C).depth ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.maskDom ≤ 2 ^ 64 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.blk.encCols ≤ 2 ^ 64 ∧
    ∀ k : Fin blocks,
      (C.middle k).geom.maskPath = 12 ∧ (C.middle k).geom.maskDom ≤ 2 ^ 64 ∧ (C.middle k).geom.mRows = 2 * 23 + 4 := by
  refine ⟨rfl, rfl, show 2 ^ 11 ≤ 2 ^ 64 by decide, show Block.W16R2.maskDom ≤ 2 ^ 64 by decide,
    show 2 ^ 14 ≤ 2 ^ 64 by decide, rfl, show Block.W16R2.maskDom ≤ 2 ^ 64 by decide,
    show 2 ^ 14 ≤ 2 ^ 64 by decide, fun k => ?_⟩
  dsimp only [shieldConfigR]
  rw [BlkEncodeRJ.jPkR_geom]
  exact ⟨rfl, show Block.W16R2.maskDom ≤ 2 ^ 64 by decide, rfl⟩

private theorem shield_pub_eqs {PB : Type} (P : ShieldInstance) (Rd : PublicRunData PB) :
    let C := shieldConfigR lrV2 P
    let V := shieldPublicR lrV2 P Rd
    V.input = C.input ∧
    V.output = C.output ∧
    V.tokenRoot = C.tokenRoot ∧
    V.stmtDigest = C.statementDigest ∧
    V.blockDigest = C.blockDigest ∧
    V.maskTag = C.stageTag ∧
    V.tags = C.towerTags ∧
    V.blockKey = C.blockKey ∧
    V.jointKey = C.jointKey ∧
    V.nttLog = C.nttLog ∧
    V.entry = Rd.entry ∧
    (∀ k : Fin blocks, pbOf lrV2 P k.val = C.middle k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem entryChecks_some {S : Sig} (R : PureR S) (E : Entry S) (l : ℕ) (segs : List S.Bytes)
    (tr : S.TS) (raw0 : S.Bytes) (h : entryChecks R E l segs = some (tr, raw0)) :
    E.transcript = some tr ∧ segs[0]? = some raw0 := by
  unfold entryChecks at h
  simp only [Bind.bind, Pure.pure] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  split_ifs at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨tr', htr, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨raw0', hraw, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨htr, hraw⟩
  · rcases Option.bind_eq_some_iff.mp h with ⟨tr', htr, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨raw0', hraw, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨htr, hraw⟩

private theorem orderedCursors_len : orderedCursors.length = 28 := by decide

private theorem orderedCursors_zero : orderedCursors[0]'(by decide) = .inC := rfl

private theorem orderedCursors_blk (k : ℕ) (hk : k < blocks) :
    orderedCursors[k + 1]'(by rw [orderedCursors_len]; change k < 26 at hk; omega) = .block ⟨k, hk⟩ := by
  have h1 : ([Cursor.inC] ++ (List.finRange blocks).map Cursor.block).length = 1 + blocks := by
    simp [List.length_finRange]; omega
  unfold orderedCursors
  rw [List.getElem_append_left (by rw [h1]; omega), List.getElem_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

private theorem orderedCursors_out : orderedCursors[outIndex]'(by decide) = .outC := by decide

private theorem posStored_mono {L : ℕ} (G : QB L → Dig) (t : Tr) (off : ℕ) {log1 log2 : List (QB L)}
    (hp : log1 <+: log2) (h : PosStored G t off log1) : PosStored G t off log2 := fun i hi => by
  have h1 := h i hi
  rw [List.getElem?_eq_getElem hi] at h1 ⊢
  exact b1_get_pfx hp h1

private theorem posStored_of_ofOC {L : ℕ} (G : QB L → Dig) (t : Tr) (c : ℕ) (log fullLog : List (QB L))
    (hc : log.length = c) (hp : log ++ OC.queries G (posOC t) <+: fullLog) : PosStored G t c fullLog := fun i hi => by
  rw [List.getElem?_eq_getElem hi]
  exact b1_get_pfx hp (by rw [b1_getElem?_off log _ _ i hc, List.getElem?_eq_getElem hi])

private theorem ofoldMT_range_from {L : ℕ} {β : Type} (G : QB L → Dig)
    (f : β → ℕ → TOC (QB L) Dig (Option β)) (log : List (QB L))
    (hfR : ∀ b k, rlog G (f b k) = []) :
    ∀ (n m : ℕ) (bseq : ℕ → β),
      (∀ j < n, Honest G (f (bseq (m + j)) (m + j)) log ∧
        ∀ y, (f (bseq (m + j)) (m + j)).run G = some y → y = bseq (m + j + 1)) →
      Honest G (ofoldMT f (bseq m) ((List.range n).map (m + ·))) log ∧
      ∀ z, (ofoldMT f (bseq m) ((List.range n).map (m + ·))).run G = some z → z = bseq (m + n)
  | 0, m, bseq, _ =>
      ⟨trivial, fun z hz => by
        simp only [List.range_zero, List.map_nil, ofoldMT, b1_run_ret] at hz
        exact (Option.some.inj hz).symm⟩
  | n + 1, m, bseq, hsteps => by
      have hmap : (List.range (n + 1)).map (m + ·) = m :: (List.range n).map ((m + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 1; congr 1; funext x; dsimp only [Function.comp_apply]; omega
      have h0 := hsteps 0 (Nat.zero_lt_succ n)
      simp only [Nat.add_zero] at h0
      have ih := ofoldMT_range_from G f log hfR n (m + 1) bseq fun j hj => by
        have h := hsteps (j + 1) (Nat.succ_lt_succ hj)
        have heq : m + (j + 1) = m + 1 + j := by omega
        rwa [heq] at h
      rw [hmap, ofoldMT]
      refine ⟨honest_obind0 G _ _ log (hfR _ _) h0.1 fun b' hb' => ?_, fun z hz => ?_⟩
      · rw [h0.2 b' hb']; exact ih.1
      · rw [run_obind0] at hz
        cases hstep : (f (bseq m) m).run G with
        | none => rw [hstep] at hz; cases hz
        | some b' =>
            rw [hstep] at hz
            rw [h0.2 b' hstep] at hz
            exact (ih.2 z hz).trans (by congr 1; omega)

/-! ### Step-level verification extraction (`emitInJT`, `emitBlkJT`, `emitOutJT`) -/

private theorem emitInJT_ok_verify {Lq : ℕ} (P : ShieldInstance)
    (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig)
    (C : NativeConfig) (hCeq : shieldConfigR lrV2 P = C)
    (s : NativeSample) (hseq : fromAdmissible P hR hW hIn hOut tok hv d = s)
    (lvTok : List (Array Dig)) (hlvTok : lvTok = (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token).run G)
    (before st' : WireRun.RunState Committed) (frame : Frame) (inE : InEmitI)
    (c : ℕ) (log0 fullLog : List (QB Lq)) (hc : log0.length = c)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
      log0[x]? = some qv)
    (hok : (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s before c).run G = .ok ((st', frame), inE))
    (hpfx : log0 ++ rlog G (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s before c) <+: fullLog) :
    st'.binding = before.binding ∧
    st'.owner.sourceSeal = before.owner.sourceSeal ∧
    PosStored G before.transcript inE.cPos0 fullLog ∧
    PosStored G st'.transcript inE.cPosEnd fullLog ∧
    ∃ (seg : StageSeg) (w endTag : Dig) (t : Tr) (emitted : List (Lane × TermClaim)),
      (posOC before.transcript).run G = w ∧
      (posOC st'.transcript).run G = endTag ∧
      Honest G (decodeInT (lrV2OC (L := Lq)) C.stageTag (jInStageGeom C.input)
        (inDecPs 1 (incShape C).depth (tokShape C).depth 0 lvTok inE) C.tokenRoot frame before.binding w) fullLog ∧
      (∀ res, (decodeInT (lrV2OC (L := Lq)) C.stageTag (jInStageGeom C.input)
        (inDecPs 1 (incShape C).depth (tokShape C).depth 0 lvTok inE) C.tokenRoot frame before.binding w).run G = some res →
        res = (seg, before.owner.sourceSeal.root, endTag)) ∧
      Honest G (reaskOnly ((List.range (jBindOps (C.statementDigest before.binding) before.owner.sourceSeal.root).length).map
        (inE.cBind + ·))
        (jOpsOC before.transcript (jBindOps (C.statementDigest before.binding) before.owner.sourceSeal.root))) fullLog ∧
      (jOpsOC before.transcript (jBindOps (C.statementDigest before.binding) before.owner.sourceSeal.root)).run G = t ∧
      seg.bRoot = none ∧
      Honest G (incVerifyT (lrV2OC (L := Lq)) C.input C.stageTag 2 256 3 256 1
        (incShape C).depth (tokShape C).depth 0 lvTok inE.inCI C.tokenRoot seg t) fullLog ∧
      (incVerifyT (lrV2OC (L := Lq)) C.input C.stageTag 2 256 3 256 1
        (incShape C).depth (tokShape C).depth 0 lvTok inE.inCI C.tokenRoot seg t).run G =
        .ok ((emitted, []), st'.transcript) ∧
      pushAll before.joint.census .inC emitted = some st'.joint.census := by
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have hT := InstalledPremises.fromAdmissible_tables P hR hW hIn hOut tok hv d
  have hC := shield_inc_consts P
  have hD := shield_dec_consts P
  have hrA0 := jIncARows P hR hW hIn hOut tok hv d
  have hrH0 := jIncHRows P hR hW hIn hOut tok hv d
  have hrT0 := jTokRows P hR hW hIn hOut tok hv d
  dsimp only at hC hD
  rw [hCeq] at hC hD
  rw [hseq] at hT hrA0 hrH0 hrT0
  have hrA : s.input.a.rows.length = C.input.lay.aRows := hrA0.trans hC.2.2.2.2.2.2.2.2.2.2.1.symm
  have hrH : ∀ ch, (s.input.h ch).rows.length = C.input.lay.hRows := fun ch =>
    (hrH0 ch).trans hC.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hrT : s.token.rows.length = C.input.geo.epRows := hrT0.trans hC.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).cols i)
      ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length, ← hC.1]; omega)
  have hlcA : ∀ i < 2 ^ (incShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.input.a.cols i) (s.input.a.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.1.2 i, hrA, hC.2.2.2.2.2.2.2.2.2.2.1]; omega)
  have hlcH : ∀ ch, ∀ i < 2 ^ (incShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((s.input.h ch).cols i) ((s.input.h ch).salts i))).length = 1 := fun ch i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [(hT.2.1 ch).2 i, hrH ch, hC.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
  have hlcT : ∀ i < 2 ^ (tokShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.token.cols i) (s.token.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.2.2.1.2 i, hrT, hC.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
  have hHon : Honest G (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s before c) log0 := by
    rw [hlvTok, ← hCeq, ← hseq]
    exact B1DriveH.honest_emitInJT P hR hW hIn hOut tok hv d hL20 G before c log0 hc (by rw [hCeq, hseq]; exact hlogTok)
  unfold emitInJT emitJInT at hHon hok hpfx
  by_cases hpre : before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true
  swap
  · rw [ite_eq_right hpre, b1_run_ret] at hok; cases hok
  rw [ite_eq_left hpre] at hHon hok hpfx
  obtain ⟨w, rl1, c1, log1, hw, hrl1, hc1, hlog1, hlen1, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  obtain ⟨t, rl2, c2, log2, ht, hrl2, hc2, hlog2, hlen2, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlen1 hHon1 hok1
  unfold B1SlotLoop.ebindC at hHon2 hok2 hr2
  obtain ⟨r, rl3, c3, log3, hr_run, hrl3, hc3, hlog3, hlen3, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlen2 hHon2 hok2
  cases r with
  | error e => rw [b1_run_ret] at hok3; cases hok3
  | ok rv =>
      dsimp only at hHon3 hok3 hr3
      obtain ⟨⟨seg, pairs, census, afterTok⟩, inCI⟩ := rv
      obtain ⟨endTag, rl4, c4, log4, hend, hrl4, hc4, hlog4, hlen4, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen3 hHon3 hok3
      obtain ⟨rfr, rl5, c5, log5, hfr, hrl5, hc5, hlog5, hlen5, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen4 hHon4 hok4
      cases rfr with
      | error e => rw [b1_run_ret] at hok5; cases hok5
      | ok fr =>
          rw [b1_run_ret] at hok5
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok5)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          have hp5 : log5 <+: fullLog := by
            rw [hr1] at hpfx
            dsimp only [B1SlotLoop.ebindC] at hpfx
            rw [hr2, hr3, hr4, hr5, b1_rlog_ret, List.append_nil] at hpfx
            rw [hlog5, hlog4, hlog3, hlog2, hlog1]
            simpa only [List.append_assoc] using hpfx
          have hp4 : log4 <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
          have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
          have hp2 : log2 <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
          have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
          have hp02 : log0 <+: log2 := (hlog1 ▸ List.prefix_append _ _).trans (hlog2 ▸ List.prefix_append _ _)
          have hlogTok2 : ∀ x qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
              log2[0 + x]? = some qv := fun x qv hq => by
            rw [Nat.zero_add]; exact b1_get_pfx hp02 (hlogTok x qv hq)
          have hpos0 : PosStored G before.transcript c fullLog :=
            posStored_of_ofOC G before.transcript c log0 fullLog hc
              (by rw [← rlog_ofOC G, hrl1, ← hlog1]; exact hp1)
          have hposE : PosStored G afterTok c3 fullLog :=
            posStored_of_ofOC G afterTok c3 log3 fullLog hlen3
              (by rw [← rlog_ofOC G, hrl4, ← hlog4]; exact hp4)
          have hBindH := honest_reaskOnly_of_ofOC G
            (jOpsOC before.transcript (jBindOps (C.statementDigest before.binding) before.owner.sourceSeal.root))
            (jBindOps (C.statementDigest before.binding) before.owner.sourceSeal.root).length c1 log1 fullLog hlen1
            (by rw [hrl2, ← hlog2]; exact hp2) (jOpsOC_queries_le G _ _)
          have hV := incStageT_ok_verify (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 3 256
            ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ 1 0 c2
            log2 fullLog hlen2 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hrA hrH hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.2.2.2.2.2.2.1
            hC.2.2.2.2.2.2.2.1 hrT hD.1 hD.2.1 hlcM hlcA hlcH hlcT h64 hlogTok2
            seg pairs census afterTok inCI (hlvTok ▸ hr_run) (by rw [← hlvTok, hrl3, ← hlog3]; exact hp3)
          have hM := incStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 3 256
            ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ 1 0 c2
            log2 hlen2 ((seg, pairs, census, afterTok), inCI) (hlvTok ▸ hr_run)
          obtain ⟨ch, close, hcls, hlvA, hlvM, hlvH, hlA, hlM, hlH, hokM, hokA, hokH, hokT⟩ := hM
          have hDec := decodeInT_honest_and_ok (lrV2OC (L := Lq)) G C.stageTag (jInStageGeom C.input)
            seg before.owner.sourceSeal.root before.binding w endTag C.tokenRoot 1 (incShape C).depth (tokShape C).depth
            0 c4 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m) s.input.a (s.input.h ch) s.token close
            ⟨c, c1, inCI, c3, seg.core.maskOpen.columns.map (·.j), seg.core.aOpen.columns.map (·.j),
              seg.core.hOpen.columns.map (·.j), (seg.closes.headD IncV.ozk0).columns.map (·.j)⟩
            fr fullLog h64 hcls rfl rfl rfl (by dsimp only at hcls; rw [hcls]; rfl) hlvM hlvA hlvH
            hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1])
            (fun d k r hg => by
              have : (jInStageGeom C.input).closes = [(C.input.ed, 1, C.input.geo.epRows)] := rfl
              rw [this] at hg; cases (List.cons.inj hg).1; exact ⟨hD.2.1, hD.2.2.1⟩)
            hD.2.2.2.1 hD.2.2.2.2.1 hlcM hlcA (hlcH ch) hlcT
            (fun x qv hq => b1_get_pfx hp3 (by rw [hlog3, ← hrl3, hlvTok]; exact hlM x qv hq))
            (fun x qv hq => b1_get_pfx hp3 (by rw [hlog3, ← hrl3, hlvTok]; exact hlA x qv hq))
            (fun x qv hq => b1_get_pfx hp3 (by rw [hlog3, ← hrl3, hlvTok]; exact hlH x qv hq))
            (fun x qv hq => b1_get_pfx hp2 (hlogTok2 x qv hq))
            (fun j => by rw [mTab, mCol_length, ← hC.1]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
            (fun j => mCol_canon _ _ _ j)
            (fun j => by rw [hT.1.2 j, hrA, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
            (fun j => hT.1.1 j)
            (fun j => by rw [(hT.2.1 ch).2 j, hrH ch, hC.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
            (fun j => (hT.2.1 ch).1 j)
            (fun d k r hg j => by
              have : (jInStageGeom C.input).closes = [(C.input.ed, 1, C.input.geo.epRows)] := rfl
              rw [this] at hg; cases (List.cons.inj hg).1; rw [hT.2.2.1.2 j, hrT])
            (fun j => hT.2.2.1.1 j)
            (hlvM ▸ hokM) (hlvA ▸ hokA) (hlvH ▸ hokH) hokT (hlvTok ▸ hfr)
          obtain ⟨hbNone, hIncH, emitted, hIncRun, hPush⟩ := hV
          refine ⟨rfl, rfl, hpos0, hposE, seg, w, endTag, t, emitted, ?_, ?_, ?_, ?_, hBindH, ?_, hbNone, ?_, ?_, hPush⟩
          · rw [← run_ofOC]; exact hw
          · rw [← run_ofOC]; exact hend
          · rw [hlvTok]; exact hDec.1
          · rw [hlvTok]; exact hDec.2
          · rw [← run_ofOC]; exact ht
          · rw [hlvTok]; exact hIncH
          · rw [hlvTok]; exact hIncRun

private theorem emitBlkJT_ok_verify {Lq : ℕ} (P : ShieldInstance)
    (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig)
    (C : NativeConfig) (hCeq : shieldConfigR lrV2 P = C)
    (s : NativeSample) (hseq : fromAdmissible P hR hW hIn hOut tok hv d = s)
    (k : Fin blocks) (before st' : WireRun.RunState Committed) (frame : Frame) (blkE : BlkEmitI)
    (prevPos c : ℕ) (log0 fullLog : List (QB Lq)) (hc : log0.length = c)
    (hpos : PosStored G before.transcript prevPos log0)
    (hok : (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s k before prevPos c).run G = .ok ((st', frame), blkE))
    (hpfx : log0 ++ rlog G (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s k before prevPos c) <+: fullLog) :
    st'.binding = before.binding ∧
    st'.owner.sourceSeal = before.owner.sourceSeal ∧
    PosStored G before.transcript blkE.cPos0 fullLog ∧
    PosStored G st'.transcript blkE.cPosEnd fullLog ∧
    ∃ (jf : JFrame) (start endTag : Dig) (t tA t1 t4 tH trSlots afterMask : Tr) (bga : Fp2 × Fp2 × Fp2)
      (recs : List SlotRec) (acc : Acc) (emitted : List (Lane × TermClaim))
      (hs : List Block.ZClaim) (bal : Block.ZClaim) (sc : ZK60.B6b.TowerExec.BlockSrc),
      (posOC before.transcript).run G = start ∧
      (posOC st'.transcript).run G = endTag ∧
      Honest G (decodeBlockT (lrV2OC (L := Lq)) C.stageTag (C.middle k).geom true k before.binding start frame
        (expPs 1 (2 ^ 12) blkE.blkI.offM blkE.blkI.lvM blkE.posM 12)) fullLog ∧
      (∀ res, (decodeBlockT (lrV2OC (L := Lq)) C.stageTag (C.middle k).geom true k before.binding start frame
        (expPs 1 (2 ^ 12) blkE.blkI.offM blkE.blkI.lvM blkE.posM 12)).run G = .ok res → res = (jf, endTag)) ∧
      Honest G (reaskOnly ((List.range (jStageOps k.val (C.blockDigest k.val)).length).map (blkE.cStage + ·))
        (jOpsOC before.transcript (jStageOps k.val (C.blockDigest k.val)))) fullLog ∧
      (jOpsOC before.transcript (jStageOps k.val (C.blockDigest k.val))).run G = t ∧
      Honest G (reaskOnly ((List.range 6).map (blkE.blkI.offRootA + ·)) (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 t)) fullLog ∧
      (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 t).run G = some tA ∧
      Honest G (reaskOnly [blkE.blkI.offRootA + 6] (QLVComp.absMOC jf.maskRoot tA)) fullLog ∧
      (QLVComp.absMOC jf.maskRoot tA).run G = t1 ∧
      Honest G (reaskOnly [blkE.blkI.offSq1, blkE.blkI.offSq2, blkE.blkI.offSq3] (QLVComp.chalOC t1)) fullLog ∧
      (QLVComp.chalOC t1).run G = (t4, bga) ∧
      Honest G (reaskOnly ((List.range 6).map (blkE.blkI.offRootH + ·)) (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4)) fullLog ∧
      (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4).run G = some tH ∧
      Honest G (vLoopReaskT (C.middle k) k.val bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH blkE.blkI.slotIs) fullLog ∧
      (vLoopReaskT (C.middle k) k.val bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH blkE.blkI.slotIs).run G =
        .ok (recs, acc, emitted, trSlots) ∧
      pushAll before.joint.census (.block k.val) emitted = some st'.joint.census ∧
      (acc.fs ++ acc.hostFs).length = (C.middle k).nFunctionals ∧
      Honest G (reaskOnly (maskList 1 blkE.blkI.offM blkE.blkI.lvM blkE.blkI.offMaskP blkE.blkI.endMaskP jf.maskOpen)
        (maskFieldOC (lrV2OC (L := Lq)) C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs) jf.maskOpen trSlots)) fullLog ∧
      (maskFieldOC (lrV2OC (L := Lq)) C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs) jf.maskOpen trSlots).run G =
        .ok afterMask ∧
      ZK60.J.Blk.splitLast (acc.claims.h ++ [(C.middle k).logupSumClaim]) = some (hs, bal) ∧
      ZK60.J.Blk.balanceOk bal = true ∧
      BlockSources.mapShieldClaims acc.claims.a hs bal = some sc ∧
      Honest G (againOf (verifyOfInfo (lrV2OC (L := Lq)) C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
        jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower
        blkE.blkI.bInfo) blkE.blkI.bInfo.2.2) fullLog ∧
      (againOf (verifyOfInfo (lrV2OC (L := Lq)) C.towerTags (QLBlock.bG C) (jCfgV2 C.blockKey C.nttLog) sc afterMask
        jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower
        blkE.blkI.bInfo) blkE.blkI.bInfo.2.2).run G = some st'.transcript ∧
      acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true := by
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have h256 : 256 ≤ Lq := by omega
  have hC := shield_blk_consts P k
  have hD := (shield_dec_consts P).2.2.2.2.2.2.2.2 k
  dsimp only at hC hD
  rw [hCeq] at hC hD
  have hLC : LeafCnt (lrV2OC (L := Lq)) G 1 100000 := leafCnt_v2 G 100000 (by omega)
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).cols i)
      ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length]; omega)
  have hHon : Honest G (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s k before prevPos c) log0 := by
    rw [← hCeq, ← hseq]
    exact B1DriveH.honest_emitBlkJT P hR hW hIn hOut tok hv d hL20 G k before prevPos c log0 hc hpos
  unfold emitBlkJT emitBlockT at hHon hok hpfx
  by_cases hpre : before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root
  · rw [ite_eq_left hpre, b1_run_ret] at hok; cases hok
  rw [ite_eq_right hpre] at hHon hok hpfx
  obtain ⟨start, rl1, c1, log1, hstart, hrl1, hc1, hlog1, hlen1, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  obtain ⟨t, rl2, c2, log2, ht, hrl2, hc2, hlog2, hlen2, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlen1 hHon1 hok1
  unfold B1SlotLoop.ebindC at hHon2 hok2 hr2
  obtain ⟨r, rl3, c3, log3, hr_run, hrl3, hc3, hlog3, hlen3, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlen2 hHon2 hok2
  cases r with
  | error e => rw [b1_run_ret] at hok3; cases hok3
  | ok rv =>
      dsimp only at hHon3 hok3 hr3
      obtain ⟨⟨jf, pairs, census, ending⟩, blkI⟩ := rv
      obtain ⟨endTag, rl4, c4, log4, hend, hrl4, hc4, hlog4, hlen4, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen3 hHon3 hok3
      obtain ⟨rfr, rl5, c5, log5, hfr, hrl5, hc5, hlog5, hlen5, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen4 hHon4 hok4
      cases rfr with
      | error e => rw [b1_run_ret] at hok5; cases hok5
      | ok fr =>
          rw [b1_run_ret] at hok5
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok5)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          have hp5 : log5 <+: fullLog := by
            rw [hr1] at hpfx
            dsimp only [B1SlotLoop.ebindC] at hpfx
            rw [hr2, hr3, hr4, hr5, b1_rlog_ret, List.append_nil] at hpfx
            rw [hlog5, hlog4, hlog3, hlog2, hlog1]
            simpa only [List.append_assoc] using hpfx
          have hp4 : log4 <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
          have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
          have hp2 : log2 <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
          have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
          have hp0 : log0 <+: fullLog := (hlog1 ▸ List.prefix_append _ _).trans hp1
          have hpos0 : PosStored G before.transcript prevPos fullLog := posStored_mono G before.transcript prevPos hp0 hpos
          have hposE : PosStored G ending c3 fullLog :=
            posStored_of_ofOC G ending c3 log3 fullLog hlen3 (by rw [← rlog_ofOC G, hrl4, ← hlog4]; exact hp4)
          have hStgH := honest_reaskOnly_of_ofOC G (jOpsOC before.transcript (jStageOps k.val (C.blockDigest k.val)))
            (jStageOps k.val (C.blockDigest k.val)).length c1 log1 fullLog hlen1
            (by rw [hrl2, ← hlog2]; exact hp2) (jOpsOC_queries_le G _ _)
          have hV := blockStageT_ok_verify (lrV2OC (L := Lq)) shdP_U shdP_hbij G C (shieldBad P) s k
            { before with transcript := t } 1 100000 c2 log2 fullLog hlen2 hlcM hLC
            hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2.1 h256
            ⟨hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1⟩
            jf pairs census ending blkI hr_run (by rw [hrl3, ← hlog3]; exact hp3)
          obtain ⟨hlvM, hlM, hokM⟩ := blockStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C (shieldBad P) s k
            { before with transcript := t } 1 c2 log2 hlen2 ((jf, pairs, census, ending), blkI) hr_run
          have hDec := decodeBlockT_honest_and_ok (lrV2OC (L := Lq)) G C.stageTag (C.middle k).geom true k jf
            before.binding start endTag (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) 1 blkI.offM c4 fr fullLog
            hlcM h64 (fun x qv hq => b1_get_pfx hp3 (by rw [hlog3, ← hrl3]; exact hlM x qv hq))
            hD.1 hD.2.1 (fun j => by rw [mTab, mCol_length, hD.2.2]) (fun j => mCol_canon _ _ _ j)
            (hlvM ▸ hokM) (hlvM ▸ hfr)
          obtain ⟨tA, t1, t4, tH, trSlots, afterMask, bga, recs, acc, emitted, hs, bal, sc,
            hA_H, hA_r, hM_H, hM_r, hCh_H, hCh_r, hH_H, hH_r, hSl_H, hSl_r, hPush,
            hnf, hMv_H, hMv_r, hSp, hBal, hMap, hTw_H, hTw_r, hio1, hio2⟩ := hV
          refine ⟨rfl, rfl, hpos0, hposE, jf, start, endTag, t, tA, t1, t4, tH, trSlots, afterMask, bga,
            recs, acc, emitted, hs, bal, sc, ?_, ?_, ?_, ?_, hStgH, ?_,
            hA_H, hA_r, hM_H, hM_r, hCh_H, hCh_r, hH_H, hH_r, hSl_H, hSl_r, hPush,
            hnf, hMv_H, hMv_r, hSp, hBal, hMap, hTw_H, hTw_r, hio1, hio2⟩
          · rw [← run_reaskOnly G [prevPos, prevPos + 1]]; exact hstart
          · rw [← run_ofOC]; exact hend
          · rw [hlvM]; exact hDec.1
          · rw [hlvM]; exact hDec.2
          · rw [← run_ofOC]; exact ht

private theorem emitOutJT_ok_verify {Lq : ℕ} (P : ShieldInstance)
    (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig)
    (C : NativeConfig) (hCeq : shieldConfigR lrV2 P = C)
    (s : NativeSample) (hseq : fromAdmissible P hR hW hIn hOut tok hv d = s)
    (src : Committed) (offSrc : ℕ) (before : WireRun.RunState Committed)
    (fin : FinalOut Committed (List SiteJ)) (outE : OutEmitI)
    (prevPos c : ℕ) (log0 fullLog : List (QB Lq)) (hc : log0.length = c)
    (hpos : PosStored G before.transcript prevPos log0)
    (hsrc : before.owner.sourceSeal.source = src)
    (hdS : src.oracle.tree = (treeOC (lrV2OC (L := Lq))
      (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts).run G)
    (hrS : src.oracle.rows.length = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes)
    (hlogS : ∀ x qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
      (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts))[x]? = some qv →
      log0[offSrc + x]? = some qv)
    (hok : (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s before prevPos c).run G = .ok (fin, outE))
    (hpfx : log0 ++ rlog G (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s before prevPos c) <+: fullLog) :
    PosStored G before.transcript outE.cPos0 fullLog ∧
    PosStored G fin.state.transcript outE.cPosEnd fullLog ∧
    ∃ (seg : StageSeg) (st et : Dig) (afterH : Tr) (emitted : List (Lane × TermClaim))
      (census cn : Census) (w : List SiteJ) (jointBytes : List UInt8),
      (posOC before.transcript).run G = st ∧
      (posOC fin.state.transcript).run G = et ∧
      Honest G (decodeOutT (lrV2OC (L := Lq)) C.stageTag (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
        shield3bOutJointGeo (outDecPs 1 (outShape C).depth outE) fin.frame before.binding st) fullLog ∧
      (∀ res, (decodeOutT (lrV2OC (L := Lq)) C.stageTag (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
        shield3bOutJointGeo (outDecPs 1 (outShape C).depth outE) fin.frame before.binding st).run G = some res →
        res.1 = seg ∧ decodeJAttachment shield3bOutJointGeo jointBytes = .ok res.2.1 ∧ res.2.2 = et) ∧
      Honest G (outcVerifyT (lrV2OC (L := Lq)) C.output C.stageTag 2 256 1 (outShape C).depth outE.outCI seg
        before.transcript) fullLog ∧
      (outcVerifyT (lrV2OC (L := Lq)) C.output C.stageTag 2 256 1 (outShape C).depth outE.outCI seg
        before.transcript).run G = .ok ((emitted, []), afterH) ∧
      pushAll before.joint.census .outC emitted = some census ∧
      censusFinish census = some cn ∧
      WideExec.projectWide cn = some w ∧
      ∀ pf, decodeJAttachment shield3bOutJointGeo jointBytes = .ok pf →
        Honest G (jointAttT (lrV2OC (L := Lq)) C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog)
          afterH src.oracle.root w pf outE.jInfo) fullLog ∧
        (jointAttT (lrV2OC (L := Lq)) C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog)
          afterH src.oracle.root w pf outE.jInfo).run G = some fin.state.transcript := by
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have hT := InstalledPremises.fromAdmissible_tables P hR hW hIn hOut tok hv d
  have hC := shield_out_consts P
  have hD := shield_dec_consts P
  have hJ := shield_joint_consts P
  have hrA0 := jOutARows P hR hW hIn hOut tok hv d
  have hrH0 := jOutHRows P hR hW hIn hOut tok hv d
  dsimp only at hC hD hJ
  rw [hCeq] at hC hD hJ
  rw [hseq] at hT hrA0 hrH0
  have hLC : LeafCnt (lrV2OC (L := Lq)) G 1 100000 := leafCnt_v2 G 100000 (by omega)
  have hrA : s.output.a.rows.length = C.output.lay.aRows := hrA0.trans hC.2.2.2.2.2.1.symm
  have hrH : ∀ ch, (s.output.h ch).rows.length = C.output.lay.hRows := fun ch =>
    (hrH0 ch).trans hC.2.2.2.2.2.2.1.symm
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).cols i)
      ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length, ← hC.1]; omega)
  have hlcA : ∀ i < 2 ^ (outShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.output.a.cols i) (s.output.a.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.2.2.2.1.2 i, hrA, hC.2.2.2.2.2.1]; omega)
  have hlcH : ∀ ch, ∀ i < 2 ^ (outShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((s.output.h ch).cols i) ((s.output.h ch).salts i))).length = 1 := fun ch i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [(hT.2.2.2.2 ch).2 i, hrH ch, hC.2.2.2.2.2.2.1]; omega)
  have hHon : Honest G (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s before prevPos c) log0 := by
    rw [← hseq]
    exact B1DriveH.honest_emitOutJT P hR hW hIn hOut tok hv d hL20 G C hCeq src offSrc before prevPos c log0 hc hpos
      hsrc hdS hrS hlogS
  unfold emitOutJT emitJOutT B1SlotLoop.ebindC at hHon hok hpfx
  dsimp only at hHon hok hpfx
  obtain ⟨r1, rl1, c1, log1, hr1_run, hrl1, hc1, hlog1, hlen1, _, hHon1, hok1, hr1⟩ := nav_bindC_abs G hc hHon hok
  cases r1 with
  | error e => rw [b1_run_ret] at hok1; cases hok1
  | ok rv =>
      dsimp only at hHon1 hok1 hr1
      obtain ⟨⟨seg, pairs, census, afterH⟩, outCI⟩ := rv
      by_cases hcur : before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root
      · rw [ite_eq_left hcur, b1_run_ret] at hok1; cases hok1
      rw [ite_eq_right hcur] at hHon1 hok1 hr1
      cases hval : InWire.validateStageWireShape (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) seg with
      | error e => rw [hval, b1_run_ret] at hok1; cases hok1
      | ok u =>
          cases u
          rw [hval] at hHon1 hok1 hr1; dsimp only at hHon1 hok1 hr1
          obtain ⟨fo, rl2, c2, log2, hfo, hrl2, hc2, hlog2, hlen2, _, hHon2, hok2, hr2⟩ := nav_bindC_abs G hlen1 hHon1 hok1
          cases fo with
          | none => rw [b1_run_ret] at hok2; cases hok2
          | some fj =>
              obtain ⟨finished, jInfo⟩ := fj
              dsimp only at hHon2 hok2 hr2
              obtain ⟨st, rl3, c3, log3, hst, hrl3, hc3, hlog3, hlen3, _, hHon3, hok3, hr3⟩ := nav_bindC_abs G hlen2 hHon2 hok2
              obtain ⟨et, rl4, c4, log4, het, hrl4, hc4, hlog4, hlen4, _, hHon4, hok4, hr4⟩ := nav_bindC_abs G hlen3 hHon3 hok3
              obtain ⟨rfr, rl5, c5, log5, hfr, hrl5, hc5, hlog5, hlen5, _, hHon5, hok5, hr5⟩ := nav_bindC_abs G hlen4 hHon4 hok4
              cases rfr with
              | error e => rw [b1_run_ret] at hok5; cases hok5
              | ok frame =>
                  rw [b1_run_ret] at hok5
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok5)
                  have hp5 : log5 <+: fullLog := by
                    rw [hr1, hr2, hr3, hr4, hr5, b1_rlog_ret, List.append_nil] at hpfx
                    rw [hlog5, hlog4, hlog3, hlog2, hlog1]
                    simpa only [List.append_assoc] using hpfx
                  have hp4 : log4 <+: fullLog := (hlog5 ▸ List.prefix_append _ _).trans hp5
                  have hp3 : log3 <+: fullLog := (hlog4 ▸ List.prefix_append _ _).trans hp4
                  have hp2 : log2 <+: fullLog := (hlog3 ▸ List.prefix_append _ _).trans hp3
                  have hp1 : log1 <+: fullLog := (hlog2 ▸ List.prefix_append _ _).trans hp2
                  have hp0 : log0 <+: fullLog := (hlog1 ▸ List.prefix_append _ _).trans hp1
                  have hp01 : log0 <+: log1 := hlog1 ▸ List.prefix_append _ _
                  have hpos0 : PosStored G before.transcript prevPos fullLog :=
                    posStored_mono G before.transcript prevPos hp0 hpos
                  have hposE : PosStored G finished.afterTower c3 fullLog :=
                    posStored_of_ofOC G finished.afterTower c3 log3 fullLog hlen3
                      (by rw [← rlog_ofOC G, hrl4, ← hlog4]; exact hp4)
                  have hOV := outcStageT_ok_verify (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 before 1 c log0
                    fullLog hc hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hrA hrH hD.2.2.2.2.2.1 hlcM hlcA hlcH h64
                    seg pairs census afterH outCI hr1_run (by rw [hrl1, ← hlog1]; exact hp1)
                  obtain ⟨hOutH, emitted, hOutRun, hPush⟩ := hOV
                  obtain ⟨ch, _, hlvA, hlvM, hlvH, hlA, hlM, hlH, hokM, hokA, hokH⟩ :=
                    outcStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 before 1 c log0 hc
                      ((seg, pairs, census, afterH), outCI) hr1_run
                  have hDec := decodeOutT_honest_and_ok (lrV2OC (L := Lq)) G C.stageTag
                    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) shield3bOutJointGeo
                    seg finished.proof before.binding st et 1 (outShape C).depth c4
                    (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m) s.output.a (s.output.h ch)
                    ⟨prevPos, outCI, jInfo, c3, seg.core.maskOpen.columns.map (·.j), seg.core.aOpen.columns.map (·.j),
                      seg.core.hOpen.columns.map (·.j)⟩
                    frame fullLog h64 hval rfl rfl rfl hlvM hlvA hlvH
                    hC.2.2.2.2.2.2.2.2.1 (by rw [hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.1])
                    hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1 hlcM hlcA (hlcH ch)
                    (fun x qv hq => b1_get_pfx hp1 (by rw [hlog1, ← hrl1]; exact hlM x qv hq))
                    (fun x qv hq => b1_get_pfx hp1 (by rw [hlog1, ← hrl1]; exact hlA x qv hq))
                    (fun x qv hq => b1_get_pfx hp1 (by rw [hlog1, ← hrl1]; exact hlH x qv hq))
                    (fun j => by rw [mTab, mCol_length, ← hC.1]; exact hC.2.2.2.2.2.2.2.1.symm)
                    (fun j => mCol_canon _ _ _ j)
                    (fun j => by rw [hT.2.2.2.1.2 j, hrA, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1])
                    (fun j => hT.2.2.2.1.1 j)
                    (fun j => by rw [(hT.2.2.2.2 ch).2 j, hrH ch, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2])
                    (fun j => (hT.2.2.2.2 ch).1 j)
                    (hlvM ▸ hokM) (hlvA ▸ hokA) (hlvH ▸ hokH) hfr
                  -- Unpack `finishJointT`
                  unfold finishJointT at hfo hrl2
                  cases hcp : finishCensusProjection ⟨pairs.next, census⟩ with
                  | none => rw [hcp, b1_run_ret] at hfo; cases hfo
                  | some cn =>
                      rw [hcp] at hfo hrl2; dsimp only at hfo hrl2
                      cases hpw : WideExec.projectWide cn with
                      | none => rw [hpw, b1_run_ret] at hfo; cases hfo
                      | some w =>
                          rw [hpw] at hfo hrl2; dsimp only at hfo hrl2
                          rw [run_bindC, b1_run_ret] at hfo
                          rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hrl2
                          unfold attachT at hfo hrl2
                          rw [hsrc] at hfo hrl2
                          cases hpt : (produceJointTowerT (lrV2OC (L := Lq)) C.towerTags
                              (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w afterH s.joint.switch
                              offSrc 1 c1).run G with
                          | none => rw [hpt] at hfo; cases hfo
                          | some out =>
                              rw [hpt] at hfo
                              obtain ⟨hfin_eq, hj_eq⟩ := Prod.mk.inj (Option.some.inj hfo)
                              subst hfin_eq; subst hj_eq
                              refine ⟨hpos0, hposE, seg, st, et, afterH, emitted, census, cn, w, out.1.1,
                                ?_, ?_, hDec.1, hDec.2, hOutH, hOutRun, hPush,
                                finishCensusProjection_some ⟨pairs.next, census⟩ cn hcp, hpw, fun pf hpf => ?_⟩
                              · rw [← run_reaskOnly G [prevPos, prevPos + 1]]; exact hst
                              · rw [← run_ofOC]; exact het
                              · exact produceJointTowerT_end (lrV2OC (L := Lq)) G C.towerTags
                                  (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w afterH s.joint.switch
                                  offSrc 1 100000 c1 log1 fullLog hlen1 hdS hrS
                                  (fun x qv hq => b1_get_pfx hp01 (hlogS x qv hq))
                                  hLC hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 h64
                                  ⟨hJ.2.2.2.2.2.1, hJ.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.2⟩
                                  out hpt (by rw [hrl2, ← hlog2]; exact hp2) pf
                                  (decodeJAttachment_ok_decodeJoint shield3bOutJointGeo out.1.1 pf hpf)

/-! ### Full receipt verifier honesty (`honest_verifyT`) -/

/-- **Honesty of `B1Verify.verifyT`** after an accepting `pTraceT` on the deployed instance (no collision or
canonicality premise; no premise on pure verifier guards). -/
theorem honest_verifyT {PB : Type} {Lq : ℕ} (P : ShieldInstance) (Rd : PublicRunData PB)
    (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig)
    (statementStart : Tr) (hEnt : Rd.entry.transcript = some statementStart)
    (C : NativeConfig) (hCeq : shieldConfigR lrV2 P = C)
    (V : PublicInstance PB) (hVeq : shieldPublicR lrV2 P Rd = V)
    (Pb : ℕ → BlockParams) (hPbeq : pbOf lrV2 P = Pb)
    (s : NativeSample) (hseq : fromAdmissible P hR hW hIn hOut tok hv d = s)
    (lvTok : List (Array Dig))
    (hlvTok : lvTok = (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token).run G)
    (c : ℕ) (log0 : List (QB Lq)) (hc : log0.length = c)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
      log0[x]? = some qv)
    (tr : Trace (WireRun.RunState Committed) Frame) (trI : TraceI) (frames : List Frame)
    (htr : (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok 2 256 3 256 2 256 1 0 s
      statementStart c).run G = some (tr, trI))
    (hpub : tr.publicView = .ok frames) :
    Honest G (verifyT (lrV2OC (L := Lq)) V Pb C.stageTag 2 256 3 256 C.stageTag 2 256 C.stageTag 1
      (incShape C).depth (tokShape C).depth (outShape C).depth 0 lvTok trI frames)
      (log0 ++ rlog G (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok 2 256 3 256 2 256 1 0 s
        statementStart c)) := by
  have hV := shield_pub_eqs P Rd
  dsimp only at hV
  rw [hCeq, hVeq] at hV
  obtain ⟨hVin, hVout, hVtok, hVstmt, hVblk, hVmask, hVtags, hVbkey, hVjkey, hVntt, hVent, hPb0⟩ := hV
  have hPb : ∀ k : Fin blocks, Pb k.val = C.middle k := fun k => by rw [← hPbeq]; exact hPb0 k
  -- Unpack `pTraceT` into `startT` + `driveJT`
  set fullLog := log0 ++ rlog G (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok
    2 256 3 256 2 256 1 0 s statementStart c)
  have hHonTr : Honest G (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok
      2 256 3 256 2 256 1 0 s statementStart c) log0 := by
    rw [hlvTok, ← hCeq, ← hseq]
    exact honest_pTraceT P hR hW hIn hOut tok hv d hL20 G statementStart c log0 hc (by rw [hCeq, hseq]; exact hlogTok)
  have hfull_eq : fullLog = log0 ++ rlog G (traceT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok
      2 256 3 256 2 256 1 0 s statementStart c) := by
    simp only [fullLog, pTraceT_eq]
  rw [pTraceT_eq] at hHonTr htr
  unfold traceT at hHonTr htr hfull_eq
  obtain ⟨oStart, rlS, c1, log1, hoS, hrlS, hc1, hlog1, hlen1, _, hHon1, htr1, hrS_eq⟩ := nav_bindC_abs G hc hHonTr htr
  cases oStart with
  | none => rw [b1_run_ret] at htr1; cases htr1
  | some sp =>
      obtain ⟨st0, offSrc⟩ := sp
      dsimp only at hHon1 htr1 hrS_eq
      obtain ⟨trPair, rlD, c2, log2, htrD, hrlD, hc2, hlog2, hlen2, _, _, htr2, hrD_eq⟩ := nav_bindC_abs G hlen1 hHon1 htr1
      rw [b1_run_ret] at htr2
      have hpair : trPair = (tr, trI) := Option.some.inj htr2
      have hfull2 : fullLog = log2 := by
        rw [hfull_eq, hrS_eq, hrD_eq, b1_rlog_ret, List.append_nil, ← List.append_assoc, ← hlog1, ← hlog2]
      -- Extract `startT` facts
      have hstart : (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
          (s.prepared.filled s.unusedJoint)).run G = some st0.owner.sourceSeal.source ∧
          st0 = Bookends.freshJState statementStart.state statementStart
            ⟨st0.owner.sourceSeal.source, st0.owner.sourceSeal.source.oracle.root, s.prepared, s.unusedJoint⟩ ∧
          offSrc = c ∧
          rlS = OC.queries G (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
            (s.prepared.filled s.unusedJoint)) := by
        unfold startT at hoS hrlS
        rw [run_bindC, run_ofOC, b1_run_ret] at hoS
        rw [rlog_bindC, rlog_ofOC, b1_rlog_ret, List.append_nil] at hrlS
        cases hjc : (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
            (s.prepared.filled s.unusedJoint)).run G with
        | none => rw [hjc] at hoS; cases hoS
        | some src =>
            rw [hjc] at hoS
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hoS)
            exact ⟨rfl, rfl, rfl, hrlS.symm⟩
      obtain ⟨hjc, hst0_eq, hoff_eq, hrlS_q⟩ := hstart
      set src := st0.owner.sourceSeal.source
      obtain ⟨hdS, hrS, hqS⟩ := jointCommitOC_some (lrV2OC (L := Lq)) G C s.joint (s.prepared.filled s.unusedJoint) src hjc
      have hlogS1 : ∀ x qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
          (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
          (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts))[x]? = some qv →
          log1[offSrc + x]? = some qv := fun x qv hq => by
        rw [hoff_eq, hlog1, hrlS_q, hqS, b1_getElem?_off log0 _ _ x hc]; exact hq
      have hlogTok1 : ∀ x qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
          log1[x]? = some qv := fun x qv hq => b1_get_pfx (hlog1 ▸ List.prefix_append _ _) (hlogTok x qv hq)
      -- Extract the 28 steps from `driveJT` via `runTraceT_steps`
      have hpubD : ((driveJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) lvTok
          2 256 3 256 2 256 offSrc 1 0 s st0 ⟨offSrc, default, fun _ => default, default⟩ 0 c1).run G).1.publicView =
          .ok frames := by
        rw [htrD, hpair]; exact hpub
      unfold driveJT driveT at hpubD htrD hrlD
      obtain ⟨hflen, st, inf, pp, cnt, lg, hst_0, hinf_0, hpp_0, hcnt_0, hlg_0, hinf_E, hlg_E, hsteps⟩ :=
        runTraceT_steps G _ st0 ⟨offSrc, default, fun _ => default, default⟩ 0 c1 log1 frames hlen1 hpubD
      have hlenSteps : (orderedCursors.map fun cur => schedStepT cur
          (planStepT (fun ω => emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 ω)
            (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1)
            (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1) cur s)).length = 28 := by
        rw [List.length_map, orderedCursors_len]
      have hfl28 : frames.length = 28 := hflen.trans hlenSteps
      have hinf28 : inf 28 = trI := by
        rw [← hlenSteps, hinf_E, htrD, hpair]
      have hlg28 : lg 28 = fullLog := by
        rw [← hlenSteps, hlg_E, hfull2, hlog2, hrlD]
      -- Monotonicity of `lg`
      have hlg_pfx : ∀ i j, i ≤ j → j ≤ 28 → lg i <+: lg j := by
        intro i j hij hj
        induction j with
        | zero =>
            have : i = 0 := by omega
            subst this; exact List.prefix_refl _
        | succ j ih =>
            rcases Nat.eq_or_lt_of_le hij with rfl | hlt
            · exact List.prefix_refl _
            · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
              have hs := hsteps j (by rw [hlenSteps]; omega)
              exact (ih hle (by omega)).trans (hs.2.2.2 ▸ List.prefix_append _ _)
      -- Unpack step 0 (IN-C)
      have hst0_run : pp 1 = (inf 1).inE.cPosEnd ∧
          (∃ st1', st 1 = { st1' with cursor := Cursor.inC.next } ∧
            (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s (st 0) (cnt 0)).run G =
              .ok ((st1', frames[0]'(by omega)), (inf 1).inE)) ∧
          lg 1 = lg 0 ++ rlog G (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s (st 0) (cnt 0)) := by
        have hs0 := hsteps 0 (by rw [hlenSteps]; omega)
        obtain ⟨_, hrun0, _, hlg0'⟩ := hs0
        simp only [List.getElem_map, orderedCursors_zero] at hrun0 hlg0'
        unfold schedStepT at hrun0 hlg0'
        by_cases hc0 : (st 0).cursor = .inC
        swap
        · rw [ite_eq_right hc0, b1_run_ret] at hrun0; cases hrun0
        rw [ite_eq_left hc0] at hrun0 hlg0'
        rw [run_bindC, b1_run_ret] at hrun0
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg0'
        unfold planStepT at hrun0 hlg0'
        rw [run_bindC, b1_run_ret] at hrun0
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg0'
        cases hem : (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C lvTok 2 256 3 256 1 0 s (st 0) (cnt 0)).run G with
        | error e => rw [hem] at hrun0; cases hrun0
        | ok x =>
            rw [hem] at hrun0; dsimp only [Except.map, Except.mapError] at hrun0
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hrun0)
            obtain ⟨hst1, hf0⟩ := Prod.mk.inj h1
            obtain ⟨hinf1, hpp1⟩ := Prod.mk.inj h2
            refine ⟨by rw [← hinf1, ← hpp1], ⟨x.1.1, hst1.symm, by rw [← hinf1, ← hf0]⟩, hlg0'⟩
      obtain ⟨hpp1_eq, ⟨st1', hst1_eq, hemIn⟩, hlg1_eq⟩ := hst0_run
      -- Unpack block steps `k < blocks` (step index `k + 1`)
      have hblkStep : ∀ k (hk : k < blocks),
          (inf (k + 2)).inE = (inf (k + 1)).inE ∧
          (∀ j, (inf (k + 2)).blkE j = if j = k then (inf (k + 2)).blkE k else (inf (k + 1)).blkE j) ∧
          pp (k + 2) = ((inf (k + 2)).blkE k).cPosEnd ∧
          (∃ stk', st (k + 2) = { stk' with cursor := (Cursor.block ⟨k, hk⟩).next } ∧
            (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s ⟨k, hk⟩ (st (k + 1)) (pp (k + 1))
              (cnt (k + 1))).run G = .ok ((stk', frames[k + 1]'(by change k < 26 at hk; omega)), (inf (k + 2)).blkE k)) ∧
          lg (k + 2) = lg (k + 1) ++ rlog G (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s ⟨k, hk⟩
            (st (k + 1)) (pp (k + 1)) (cnt (k + 1))) := by
        intro k hk
        have hs := hsteps (k + 1) (by rw [hlenSteps]; change k < 26 at hk; omega)
        obtain ⟨_, hrun, _, hlg'⟩ := hs
        simp only [List.getElem_map, orderedCursors_blk k hk] at hrun hlg'
        unfold schedStepT at hrun hlg'
        by_cases hck : (st (k + 1)).cursor = .block ⟨k, hk⟩
        swap
        · rw [ite_eq_right hck, b1_run_ret] at hrun; cases hrun
        rw [ite_eq_left hck] at hrun hlg'
        rw [run_bindC, b1_run_ret] at hrun
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg'
        unfold planStepT at hrun hlg'
        rw [run_bindC, b1_run_ret] at hrun
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg'
        cases hem : (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s ⟨k, hk⟩ (st (k + 1)) (pp (k + 1))
            (cnt (k + 1))).run G with
        | error e => rw [hem] at hrun; cases hrun
        | ok x =>
            rw [hem] at hrun; dsimp only [Except.map, Except.mapError] at hrun
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hrun)
            obtain ⟨hstk, hfk⟩ := Prod.mk.inj h1
            obtain ⟨hinfk, hppk⟩ := Prod.mk.inj h2
            refine ⟨by rw [← hinfk], fun j => by rw [← hinfk]; dsimp only; simp only [↓reduceIte],
              by rw [← hinfk, ← hppk]; simp, ⟨x.1.1, hstk.symm, ?_⟩, hlg'⟩
            rw [← hinfk, ← hfk]; dsimp only; simp only [↓reduceIte]
      -- Unpack OUT-C step (index `outIndex = 27`)
      have houtStep : (inf 28).inE = (inf 27).inE ∧
          (∀ j, (inf 28).blkE j = (inf 27).blkE j) ∧
          (∃ fin, fin.frame = frames[outIndex]'(by rw [hfl28]; decide) ∧
            (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s (st 27) (pp 27) (cnt 27)).run G =
              .ok (fin, (inf 28).outE)) ∧
          lg 28 = lg 27 ++ rlog G (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s (st 27) (pp 27) (cnt 27)) := by
        have hs := hsteps outIndex (by rw [hlenSteps]; decide)
        obtain ⟨_, hrun, _, hlg'⟩ := hs
        simp only [List.getElem_map, orderedCursors_out] at hrun hlg'
        unfold schedStepT at hrun hlg'
        by_cases hco : (st outIndex).cursor = .outC
        swap
        · rw [ite_eq_right hco, b1_run_ret] at hrun; cases hrun
        rw [ite_eq_left hco] at hrun hlg'
        rw [run_bindC, b1_run_ret] at hrun
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg'
        unfold planStepT at hrun hlg'
        rw [run_bindC, b1_run_ret] at hrun
        rw [rlog_bindC, b1_rlog_ret, List.append_nil] at hlg'
        cases hem : (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s (st outIndex) (pp outIndex)
            (cnt outIndex)).run G with
        | error e => rw [hem] at hrun; cases hrun
        | ok x =>
            rw [hem] at hrun; dsimp only [Except.map, Except.mapError] at hrun
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hrun)
            obtain ⟨_, hfo⟩ := Prod.mk.inj h1
            obtain ⟨hinfo, _⟩ := Prod.mk.inj h2
            have hout27 : outIndex = 27 := rfl
            rw [hout27] at hinfo hem hlg'
            refine ⟨by rw [← hinfo], fun j => by rw [← hinfo], ⟨x.1, hfo, by rw [← hinfo]; exact hem⟩, hlg'⟩
      -- Extract `trI.inE = (inf 1).inE` and `∀ k < blocks, trI.blkE k = (inf (k + 2)).blkE k`
      have hinE_stay : ∀ j, j ≤ blocks → (inf (1 + j)).inE = (inf 1).inE := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
            have hb := (hblkStep j (by omega)).1
            have heq : 1 + (j + 1) = j + 2 := by omega
            have heq' : 1 + j = j + 1 := by omega
            rw [heq, hb, ← heq']; exact ih (by omega)
      have htrI_inE : trI.inE = (inf 1).inE := by
        rw [← hinf28, houtStep.1]; exact hinE_stay blocks (le_refl _)
      have hblkE_stay : ∀ k (hk : k < blocks), ∀ j, k + 2 + j ≤ 27 → (inf (k + 2 + j)).blkE k = (inf (k + 2)).blkE k := by
        intro k hk j hj
        induction j with
        | zero => rfl
        | succ j ih =>
            have hm : k + 1 + j < blocks := by change k < 26 at hk; change k + 1 + j < 26; omega
            have hb := (hblkStep (k + 1 + j) hm).2.1 k
            have hne : k ≠ k + 1 + j := by omega
            have heq1 : k + 2 + (j + 1) = (k + 1 + j) + 2 := by omega
            have heq2 : (k + 1 + j) + 1 = k + 2 + j := by omega
            rw [heq1, hb, ite_eq_right hne, heq2]; exact ih (by omega)
      have htrI_blkE : ∀ k (hk : k < blocks), trI.blkE k = (inf (k + 2)).blkE k := fun k hk => by
        rw [← hinf28, houtStep.2.1 k]
        have h := hblkE_stay k hk (27 - (k + 2)) (by change k < 26 at hk; omega)
        have heq : k + 2 + (27 - (k + 2)) = 27 := by change k < 26 at hk; omega
        rwa [heq] at h
      have htrI_outE : trI.outE = (inf 28).outE := by rw [← hinf28]
      -- Propagate `binding`, `owner.sourceSeal`, and `PosStored` across steps `1..27`
      have hstep1_pos : (st 1).binding = statementStart.state ∧
          (st 1).owner.sourceSeal = st0.owner.sourceSeal ∧
          PosStored G (st 1).transcript (pp 1) (lg 1) := by
        have hpos1 := emitJInT_ok_pos (lrV2OC (L := Lq)) G _ _ _ _ _ _ _ _ _ (st 0) st1' (frames[0]'(by omega))
          (inf 1).inE (cnt 0) (lg 0) (hsteps 0 (by rw [hlenSteps]; omega)).1 hemIn
        have hbd1 : st1'.binding = (st 0).binding := by
          have := emitInJT_ok_verify P hR hW hIn hOut tok hv d hL20 G C hCeq s hseq lvTok hlvTok (st 0) st1'
            (frames[0]'(by omega)) (inf 1).inE (cnt 0) (lg 0) fullLog (hsteps 0 (by rw [hlenSteps]; omega)).1
            (hlg_0 ▸ hlogTok1) hemIn (hlg1_eq ▸ hlg28 ▸ hlg_pfx 1 28 (by omega) (le_refl _))
          exact this.1
        rw [hst1_eq, hpp1_eq, hlg1_eq]
        refine ⟨by dsimp only; rw [hbd1, hst_0, hst0_eq]; rfl,
          by dsimp only; rw [hpos1.1, hst_0], hpos1.2⟩
      have hblk_inv : ∀ j, j ≤ blocks →
          (st (1 + j)).binding = statementStart.state ∧
          (st (1 + j)).owner.sourceSeal = st0.owner.sourceSeal ∧
          PosStored G (st (1 + j)).transcript (pp (1 + j)) (lg (1 + j)) := by
        intro j hj
        induction j with
        | zero => exact hstep1_pos
        | succ j ih =>
            obtain ⟨hbdj, hsrcj, hposj⟩ := ih (by omega)
            have hjlt : j < blocks := by omega
            obtain ⟨_, _, hppk, ⟨stk', hstk_eq, hemk⟩, hlgk_eq⟩ := hblkStep j hjlt
            have heq1 : 1 + j = j + 1 := by omega
            have heq2 : 1 + (j + 1) = j + 2 := by omega
            rw [heq1] at hbdj hsrcj hposj
            have hposk := emitBlockT_ok_pos (lrV2OC (L := Lq)) G _ _ _ _ _ _ ⟨j, hjlt⟩ (st (j + 1)) stk'
              (frames[j + 1]'(by change j < 26 at hjlt; omega)) ((inf (j + 2)).blkE j) (pp (j + 1)) (cnt (j + 1))
              (lg (j + 1)) (hsteps (j + 1) (by rw [hlenSteps]; change j < 26 at hjlt; omega)).1 hemk
            have hbdk : stk'.binding = (st (j + 1)).binding := by
              have := emitBlkJT_ok_verify P hR hW hIn hOut tok hv d hL20 G C hCeq s hseq ⟨j, hjlt⟩ (st (j + 1)) stk'
                (frames[j + 1]'(by change j < 26 at hjlt; omega)) ((inf (j + 2)).blkE j) (pp (j + 1)) (cnt (j + 1))
                (lg (j + 1)) fullLog (hsteps (j + 1) (by rw [hlenSteps]; change j < 26 at hjlt; omega)).1 hposj hemk
                (hlgk_eq ▸ hlg28 ▸ hlg_pfx (j + 2) 28 (by change j < 26 at hjlt; omega) (le_refl _))
              exact this.1
            rw [heq2, hstk_eq, hppk, hlgk_eq]
            exact ⟨by dsimp only; rw [hbdk, hbdj], by dsimp only; rw [hposk.1, hsrcj], hposk.2⟩
      -- Now unfold `verifyT` / `acceptT` and walk step-by-step through `accRunT`, `ofoldMT`, and `accTailT`!
      unfold verifyT acceptT
      cases hent : entryChecks (vPureR V) V.entry blocks frames with
      | none => trivial
      | some p =>
          obtain ⟨tr0, raw0⟩ := p
          obtain ⟨htr0_eq, hraw0_eq⟩ := entryChecks_some (vPureR V) V.entry blocks frames tr0 raw0 hent
          have htr0 : tr0 = statementStart := Option.some.inj (htr0_eq.symm.trans (hVent ▸ hEnt))
          have hraw0 : raw0 = frames[0]'(by omega) := Option.some.inj (by rw [← hraw0_eq, List.getElem?_eq_getElem (by omega)])
          subst tr0; subst raw0
          -- Apply `emitInJT_ok_verify`
          have hInV := emitInJT_ok_verify P hR hW hIn hOut tok hv d hL20 G C hCeq s hseq lvTok hlvTok (st 0) st1'
            (frames[0]'(by omega)) (inf 1).inE (cnt 0) (lg 0) fullLog (hsteps 0 (by rw [hlenSteps]; omega)).1
            (hlg_0 ▸ hlogTok1) hemIn (hlg1_eq ▸ hlg28 ▸ hlg_pfx 1 28 (by omega) (le_refl _))
          obtain ⟨_, _, hInPos0, hInPosE, inSeg, w0, end0, tBind, inEmitted, hw0, hend0, hDecInH, hDecInOk,
            hBindH, hBindRun, hbNone, hIncH, hIncRun, hInPush⟩ := hInV
          have hst0_tr : (st 0).transcript = statementStart := by rw [hst_0, hst0_eq]; rfl
          have hst0_bd : (st 0).binding = statementStart.state := by rw [hst_0, hst0_eq]; rfl
          have hst0_cn : (st 0).joint.census = [] := by rw [hst_0, hst0_eq]; rfl
          have hst0_rt : (st 0).owner.sourceSeal.root = src.oracle.root := by rw [hst_0, hst0_eq]; rfl
          rw [hst0_tr] at hInPos0 hw0 hBindH hBindRun
          rw [hst0_bd] at hDecInH hDecInOk hBindH hBindRun
          rw [hst0_cn] at hInPush
          rw [hst0_rt] at hDecInOk hBindH hBindRun
          have hst1_tr : st1'.transcript = (st 1).transcript := by rw [hst1_eq]
          have hst1_cn : st1'.joint.census = (st 1).joint.census := by rw [hst1_eq]
          rw [hst1_tr] at hInPosE hend0 hIncRun
          rw [hst1_cn] at hInPush
          -- Step through `accRunT`
          set XT := vStepsT (lrV2OC (L := Lq)) V Pb C.stageTag 2 256 3 256 C.stageTag 2 256 C.stageTag 1
            (incShape C).depth (tokShape C).depth (outShape C).depth 0 lvTok trI
          have hNF := B1Verify.vStepsT_noFresh (lrV2OC (L := Lq)) G V Pb C.stageTag 2 256 3 256 C.stageTag 2 256
            C.stageTag 1 (incShape C).depth (tokShape C).depth (outShape C).depth 0 lvTok trI
          unfold accRunT
          -- 1. `posIn0`
          have hPosIn0_H : Honest G (XT.posIn0 statementStart) fullLog := by
            show Honest G (reaskOnly [trI.inE.cPos0, trI.inE.cPos0 + 1] (posOC statementStart)) fullLog
            rw [htrI_inE]; exact honest_reaskOnly_posOC G statementStart _ fullLog hInPos0
          have hPosIn0_r : (XT.posIn0 statementStart).run G = w0 := by
            show (reaskOnly _ (posOC statementStart)).run G = w0
            rw [run_reaskOnly]; exact hw0
          refine honest_bind0 G _ _ fullLog (hNF.posIn0 _) hPosIn0_H ?_
          rw [hPosIn0_r]
          -- 2. `decodeIn`
          have hDecIn_H : Honest G (XT.decodeIn (frames[0]'(by omega)) ((vPureR V).state statementStart) w0) fullLog := by
            show Honest G (decodeInT (lrV2OC (L := Lq)) V.maskTag (jInStageGeom V.input)
              (inDecPs 1 (incShape C).depth (tokShape C).depth 0 lvTok trI.inE) V.tokenRoot
              (frames[0]'(by omega)) statementStart.state w0) fullLog
            rw [hVmask, hVin, hVtok, htrI_inE]; exact hDecInH
          refine honest_obind0 G _ _ fullLog (hNF.decodeIn _ _ _) hDecIn_H fun xIn hxIn => ?_
          have hxIn_eq : xIn = (inSeg, src.oracle.root, end0) := by
            change (decodeInT (lrV2OC (L := Lq)) V.maskTag (jInStageGeom V.input)
              (inDecPs 1 (incShape C).depth (tokShape C).depth 0 lvTok trI.inE) V.tokenRoot
              (frames[0]'(by omega)) statementStart.state w0).run G = some xIn at hxIn
            rw [hVmask, hVin, hVtok, htrI_inE] at hxIn
            exact hDecInOk xIn hxIn
          rw [hxIn_eq]; dsimp only
          -- 3. Pure guards (`towerOk`, `keyed`)
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
            honest_obind0 G _ _ fullLog rfl trivial fun _ _ => ?_
          -- 4. `bindRoot`
          have hBind_H : Honest G (XT.bindRoot ((vPureR V).state statementStart) src.oracle.root statementStart) fullLog := by
            show Honest G (reaskOnly ((List.range (jBindOps (V.stmtDigest statementStart.state) src.oracle.root).length).map
              (trI.inE.cBind + ·))
              (jOpsOC statementStart (jBindOps (V.stmtDigest statementStart.state) src.oracle.root))) fullLog
            rw [hVstmt, htrI_inE]; exact hBindH
          have hBind_r : (XT.bindRoot ((vPureR V).state statementStart) src.oracle.root statementStart).run G = tBind := by
            show (reaskOnly _ (jOpsOC statementStart (jBindOps (V.stmtDigest statementStart.state) src.oracle.root))).run G = tBind
            rw [run_reaskOnly, hVstmt]; exact hBindRun
          refine honest_bind0 G _ _ fullLog (hNF.bindRoot _ _ _) hBind_H ?_
          rw [hBind_r]
          -- 5. `inC`
          have hInC_H : Honest G (XT.inC inSeg tBind) fullLog := by
            show Honest G (bind0 (incVerifyT (lrV2OC (L := Lq)) V.input C.stageTag 2 256 3 256 1
              (incShape C).depth (tokShape C).depth 0 lvTok trI.inE.inCI V.tokenRoot inSeg tBind) _) fullLog
            refine honest_bind0 G _ _ fullLog (B1Verify.rlog_incVerifyT _ G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ trivial
            rw [hVin, hVtok, htrI_inE]; exact hIncH
          refine honest_obind0 G _ _ fullLog (hNF.inC _ _) hInC_H fun yIn hyIn => ?_
          have hyIn_eq : yIn = ((st 1).transcript, inEmitted, [], none) := by
            change (bind0 (incVerifyT (lrV2OC (L := Lq)) V.input C.stageTag 2 256 3 256 1
              (incShape C).depth (tokShape C).depth 0 lvTok trI.inE.inCI V.tokenRoot inSeg tBind)
              fun x => ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2, inSeg.bRoot))).run G = some yIn at hyIn
            rw [run_bind0, hVin, hVtok, htrI_inE, hIncRun, b1_run_ret] at hyIn
            simp only [Except.toOption, Option.map_some, hbNone] at hyIn
            exact (Option.some.inj hyIn).symm
          rw [hyIn_eq]; dsimp only
          -- 6. `pushAll`, pending guard, `posInEnd`, end0 guard
          refine honest_obind0 G _ _ fullLog rfl trivial fun cIn hcIn => ?_
          rw [b1_run_ret, hInPush] at hcIn; cases Option.some.inj hcIn
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ => ?_
          have hPosInE_H : Honest G (XT.posInEnd (st 1).transcript) fullLog := by
            show Honest G (reaskOnly [trI.inE.cPosEnd, trI.inE.cPosEnd + 1] (posOC (st 1).transcript)) fullLog
            rw [htrI_inE]; exact honest_reaskOnly_posOC G (st 1).transcript _ fullLog hInPosE
          refine honest_bind0 G _ _ fullLog (hNF.posInEnd _) hPosInE_H ?_
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ => ?_
          -- 7. Block loop `ofoldMT` across `0..25`
          set bseq : ℕ → Tr × Census := fun i => ((st (i + 1)).transcript, (st (i + 1)).joint.census)
          have hLoop := ofoldMT_range_from G (blockStepT (vPureR V) (vPureB Pb) XT frames statementStart.state)
            fullLog (fun b k => B1Verify.rlog_blockStepT G hNF (vPureR V) (vPureB Pb) frames statementStart.state b k)
            blocks 0 bseq fun k hk => by
              simp only [Nat.zero_add]
              have hk_lt : k + 1 < frames.length := by change k < 26 at hk; omega
              obtain ⟨hbd_k, _, hpos_k⟩ := hblk_inv k (Nat.le_of_lt hk)
              have heq_k : 1 + k = k + 1 := by omega
              rw [heq_k] at hbd_k hpos_k
              obtain ⟨_, _, _, ⟨stk', hstk_eq, hemk⟩, hlgk_eq⟩ := hblkStep k hk
              have hBV := emitBlkJT_ok_verify P hR hW hIn hOut tok hv d hL20 G C hCeq s hseq ⟨k, hk⟩ (st (k + 1)) stk'
                (frames[k + 1]'hk_lt) ((inf (k + 2)).blkE k) (pp (k + 1)) (cnt (k + 1))
                (lg (k + 1)) fullLog (hsteps (k + 1) (by rw [hlenSteps]; change k < 26 at hk; omega)).1 hpos_k hemk
                (hlgk_eq ▸ hlg28 ▸ hlg_pfx (k + 2) 28 (by change k < 26 at hk; omega) (le_refl _))
              obtain ⟨_, _, hBkPos0, hBkPosE, jf, startK, endK, tStg, tA, t1, t4, tH, trSlots, afterMask, bga,
                recs, acc, emitted, hs, bal, sc, hstK, hendK, hDecBkH, hDecBkOk, hStgH, hStgRun,
                hA_H, hA_r, hM_H, hM_r, hCh_H, hCh_r, hH_H, hH_r, hSl_H, hSl_r, hBkPush,
                hnf, hMv_H, hMv_r, hSp, hBal, hMap, hTw_H, hTw_r, hio1, hio2⟩ := hBV
              have hstk_tr : stk'.transcript = (st (k + 2)).transcript := by rw [hstk_eq]
              have hstk_cn : stk'.joint.census = (st (k + 2)).joint.census := by rw [hstk_eq]
              rw [hbd_k] at hDecBkH hDecBkOk
              rw [hstk_tr] at hBkPosE hendK hTw_r
              rw [hstk_cn] at hBkPush
              have hTrK := htrI_blkE k hk
              have hPbK := hPb ⟨k, hk⟩
              -- Common step facts for `XT` at block `k`
              have hPos0_H : Honest G (XT.posBlk0 k (st (k + 1)).transcript) fullLog := by
                show Honest G (reaskOnly [(trI.blkE k).cPos0, (trI.blkE k).cPos0 + 1] (posOC (st (k + 1)).transcript)) fullLog
                rw [hTrK]; exact honest_reaskOnly_posOC G _ _ fullLog hBkPos0
              have hPos0_r : (XT.posBlk0 k (st (k + 1)).transcript).run G = startK := by
                show (reaskOnly _ (posOC (st (k + 1)).transcript)).run G = startK
                rw [run_reaskOnly]; exact hstK
              have hPosE_H : Honest G (XT.posBlkEnd k (st (k + 2)).transcript) fullLog := by
                show Honest G (reaskOnly [(trI.blkE k).cPosEnd, (trI.blkE k).cPosEnd + 1] (posOC (st (k + 2)).transcript)) fullLog
                rw [hTrK]; exact honest_reaskOnly_posOC G _ _ fullLog hBkPosE
              have hDecF_H : V.layoutOk k = true →
                  Honest G (XT.decodeFrame k (frames[k + 1]'hk_lt) statementStart.state startK) fullLog :=
                fun hlo => by
                  show Honest G (vDecFrameT (lrV2OC (L := Lq)) V Pb 1 trI k
                    (frames[k + 1]'hk_lt) statementStart.state startK) fullLog
                  unfold vDecFrameT
                  simp only [hlo, ↓reduceIte, hk, ↓reduceDIte]
                  refine honest_bind0 G _ _ fullLog (B1Verify.rlog_decodeBlockT _ G _ _ _ _ _ _ _ _) ?_ trivial
                  rw [hVmask, hPbK, hTrK]; exact hDecBkH
              have hDecF_ok : V.layoutOk k = true → ∀ x,
                  (XT.decodeFrame k (frames[k + 1]'hk_lt) statementStart.state startK).run G = some x →
                  x = ((jCoreOf jf, some jf.tower), endK) := fun hlo x hx => by
                change (vDecFrameT (lrV2OC (L := Lq)) V Pb 1 trI k
                  (frames[k + 1]'hk_lt) statementStart.state startK).run G = some x at hx
                unfold vDecFrameT at hx
                simp only [hlo, ↓reduceIte, hk, ↓reduceDIte, hVmask, hPbK, hTrK] at hx
                rw [run_bind0, b1_run_ret] at hx
                cases hdb : (decodeBlockT (lrV2OC (L := Lq)) C.stageTag (C.middle ⟨k, hk⟩).geom true ⟨k, hk⟩
                    statementStart.state startK (frames[k + 1]'hk_lt)
                    (expPs 1 (2 ^ 12) ((inf (k + 2)).blkE k).blkI.offM ((inf (k + 2)).blkE k).blkI.lvM
                      ((inf (k + 2)).blkE k).posM 12)).run G with
                | error e => rw [hdb] at hx; cases hx
                | ok dr =>
                    rw [hdb] at hx
                    have hdr := hDecBkOk dr hdb
                    rw [hdr] at hx
                    exact (Option.some.inj hx).symm
              have hAbsStg_H : Honest G (XT.absorbStage k (st (k + 1)).transcript) fullLog := by
                show Honest G (reaskOnly ((List.range (jStageOps k (V.blockDigest k)).length).map ((trI.blkE k).cStage + ·))
                  (jOpsOC (st (k + 1)).transcript (jStageOps k (V.blockDigest k)))) fullLog
                rw [hVblk, hTrK]; exact hStgH
              have hAbsStg_r : (XT.absorbStage k (st (k + 1)).transcript).run G = tStg := by
                show (reaskOnly _ (jOpsOC (st (k + 1)).transcript (jStageOps k (V.blockDigest k)))).run G = tStg
                rw [run_reaskOnly, hVblk]; exact hStgRun
              have hAbsA_H : Honest G (XT.absorbA k (jCoreOf jf, some jf.tower) tStg) fullLog := by
                show Honest G (reaskOnly ((List.range 6).map ((trI.blkE k).blkI.offRootA + ·))
                  (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 tStg)) fullLog
                rw [hTrK]; exact hA_H
              have hAbsA_r : (XT.absorbA k (jCoreOf jf, some jf.tower) tStg).run G = some tA := by
                show (reaskOnly _ (QLVComp.absSrcOC labA jf.aRoot jSrcAV2 tStg)).run G = some tA
                rw [run_reaskOnly]; exact hA_r
              have hAbsM_H : Honest G (XT.absorbM k (jCoreOf jf, some jf.tower) tA) fullLog := by
                show Honest G (reaskOnly [(trI.blkE k).blkI.offRootA + 6] (QLVComp.absMOC jf.maskRoot tA)) fullLog
                rw [hTrK]; exact hM_H
              have hAbsM_r : (XT.absorbM k (jCoreOf jf, some jf.tower) tA).run G = t1 := by
                show (reaskOnly _ (QLVComp.absMOC jf.maskRoot tA)).run G = t1
                rw [run_reaskOnly]; exact hM_r
              have hChal_H : Honest G (XT.challenges k t1) fullLog := by
                show Honest G (reaskOnly [(trI.blkE k).blkI.offSq1, (trI.blkE k).blkI.offSq2, (trI.blkE k).blkI.offSq3]
                  (QLVComp.chalOC t1)) fullLog
                rw [hTrK]; exact hCh_H
              have hChal_r : (XT.challenges k t1).run G = (t4, bga) := by
                show (reaskOnly _ (QLVComp.chalOC t1)).run G = (t4, bga)
                rw [run_reaskOnly]; exact hCh_r
              have hAbsH_H : Honest G (XT.absorbH k (jCoreOf jf, some jf.tower) t4) fullLog := by
                show Honest G (reaskOnly ((List.range 6).map ((trI.blkE k).blkI.offRootH + ·))
                  (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4)) fullLog
                rw [hTrK]; exact hH_H
              have hAbsH_r : (XT.absorbH k (jCoreOf jf, some jf.tower) t4).run G = some tH := by
                show (reaskOnly _ (QLVComp.absSrcOC labH jf.hRoot jSrcHV2 t4)).run G = some tH
                rw [run_reaskOnly]; exact hH_r
              have hSlots_H : ∀ blk, Honest G (XT.slots k blk (jCoreOf jf, some jf.tower) bga tH) fullLog := fun _ => by
                show Honest G (bind0 (vLoopReaskT (Pb k) k bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH
                  (trI.blkE k).blkI.slotIs) _) fullLog
                refine honest_bind0 G _ _ fullLog (B1Verify.rlog_vLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _) ?_ trivial
                rw [hPbK, hTrK]; exact hSl_H
              have hSlots_r : ∀ blk, (XT.slots k blk (jCoreOf jf, some jf.tower) bga tH).run G =
                  some (trSlots, emitted, acc) := fun _ => by
                show (bind0 (vLoopReaskT (Pb k) k bga.1 bga.2.1 bga.2.2 [] 0 jf.slots {} [] tH
                  (trI.blkE k).blkI.slotIs)
                  (fun x => ret (match x with | .ok (_, acc, ios, t') => some (t', ios, acc) | .error _ => none))).run G =
                    some (trSlots, emitted, acc)
                rw [run_bind0, hPbK, hTrK, hSl_r, b1_run_ret]
              have hMask_H : Honest G (XT.maskVerify k (jCoreOf jf, some jf.tower) acc trSlots) fullLog := by
                show Honest G (if (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals then
                  bind0 (reaskOnly (maskList 1 (trI.blkE k).blkI.offM (trI.blkE k).blkI.lvM (trI.blkE k).blkI.offMaskP
                    (trI.blkE k).blkI.endMaskP jf.maskOpen)
                    (maskFieldOC (lrV2OC (L := Lq)) C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs) jf.maskOpen trSlots))
                    (fun x => ret x.toOption)
                  else ret none) fullLog
                rw [hPbK, hTrK, ite_eq_left hnf]
                exact honest_bind0 G _ _ fullLog (rlog_reaskOnly G _ _) hMv_H trivial
              have hMask_r : (XT.maskVerify k (jCoreOf jf, some jf.tower) acc trSlots).run G = some afterMask := by
                show (if (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals then
                  bind0 (reaskOnly _ (maskFieldOC (lrV2OC (L := Lq)) C.stageTag 23 jf.maskRoot (acc.fs ++ acc.hostFs)
                    jf.maskOpen trSlots)) (fun x => ret x.toOption)
                  else ret none).run G = some afterMask
                rw [hPbK, ite_eq_left hnf, run_bind0, run_reaskOnly, hMv_r, b1_run_ret]; rfl
              have hSrcCl : (vPureB (PublicBlock := PB) Pb).sourceClaims k acc.claims.a (acc.claims.h ++ [(Pb k).logupSumClaim]) =
                  some (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) := by
                unfold vPureB
                dsimp only
                rw [hPbK]
                simp only [Bind.bind, Pure.pure, Option.bind_some, hSp, hBal, guard, ↓reduceIte, hMap]
              have hTow_H : Honest G (XT.tower k jf.aRoot jf.hRoot
                  (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower afterMask)
                  fullLog := by
                show Honest G (againOf (verifyOfInfo (lrV2OC (L := Lq)) V.tags
                  (TowerBackend.blockFirstGeometry V.blockKey V.nttLog) (jCfgV2 V.blockKey V.nttLog) sc afterMask
                  jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
                  jf.tower (trI.blkE k).blkI.bInfo) (trI.blkE k).blkI.bInfo.2.2) fullLog
                rw [hVtags, hVbkey, hVntt, hTrK]; exact hTw_H
              have hTow_r : (XT.tower k jf.aRoot jf.hRoot
                  (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) jf.tower afterMask).run G =
                  some (st (k + 2)).transcript := by
                show (againOf (verifyOfInfo (lrV2OC (L := Lq)) V.tags
                  (TowerBackend.blockFirstGeometry V.blockKey V.nttLog) (jCfgV2 V.blockKey V.nttLog) sc afterMask
                  jf.aRoot jf.hRoot (acc.claims.a.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
                  jf.tower (trI.blkE k).blkI.bInfo) (trI.blkE k).blkI.bInfo.2.2).run G = some (st (k + 2)).transcript
                rw [hVtags, hVbkey, hVntt, hTrK]; exact hTw_r
              have hfrK : frames[k + 1]? = some (frames[k + 1]'hk_lt) :=
                List.getElem?_eq_getElem hk_lt
              refine ⟨?_, fun y hy => ?_⟩
              · -- Honesty of `blockStepT`
                unfold blockStepT
                dsimp only [bseq]
                refine honest_obind0 G _ _ fullLog rfl trivial fun blk _ =>
                  honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
                  honest_obind0 G _ _ fullLog rfl trivial fun _ hlo =>
                  honest_obind0 G _ _ fullLog rfl trivial fun raw hraw => ?_
                have hlo' : V.layoutOk k = true := by
                  rw [b1_run_ret] at hlo
                  unfold vPureR guard at hlo; dsimp only at hlo
                  split_ifs at hlo with h; exact h
                have hraw' : raw = frames[k + 1]'hk_lt := by
                  rw [b1_run_ret, hfrK] at hraw; exact (Option.some.inj hraw).symm
                rw [hraw']
                refine honest_bind0 G _ _ fullLog (hNF.posBlk0 k _) hPos0_H ?_
                rw [hPos0_r]
                refine honest_obind0 G _ _ fullLog (hNF.decodeFrame k _ _ _) (hDecF_H hlo') fun x hx => ?_
                rw [hDecF_ok hlo' x hx]; dsimp only
                refine honest_bind0 G _ _ fullLog (hNF.absorbStage k _) hAbsStg_H ?_
                rw [hAbsStg_r]
                refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
                  honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
                  honest_obind0 G _ _ fullLog (hNF.absorbA k _ _) hAbsA_H fun tA' htA' => ?_
                rw [hAbsA_r] at htA'; cases Option.some.inj htA'
                refine honest_bind0 G _ _ fullLog (hNF.absorbM k _ _) hAbsM_H ?_
                rw [hAbsM_r]
                refine honest_bind0 G _ _ fullLog (hNF.challenges k _) hChal_H ?_
                rw [hChal_r]; dsimp only
                refine honest_obind0 G _ _ fullLog (hNF.absorbH k _ _) hAbsH_H fun tH' htH' => ?_
                rw [hAbsH_r] at htH'; cases Option.some.inj htH'
                refine honest_obind0 G _ _ fullLog (hNF.slots k _ _ _ _) (hSlots_H blk) fun z hz => ?_
                rw [hSlots_r blk] at hz; cases Option.some.inj hz; dsimp only
                refine honest_obind0 G _ _ fullLog rfl trivial fun cB hcB => ?_
                rw [b1_run_ret, hBkPush] at hcB; cases Option.some.inj hcB
                refine honest_obind0 G _ _ fullLog (hNF.maskVerify k _ _ _) hMask_H fun tM htM => ?_
                rw [hMask_r] at htM; cases Option.some.inj htM
                dsimp only [vPureB]
                refine honest_obind0 G _ _ fullLog rfl trivial fun pf hpf => ?_
                rw [b1_run_ret] at hpf; cases Option.some.inj hpf
                refine honest_obind0 G _ _ fullLog rfl trivial fun sc' hsc' => ?_
                rw [b1_run_ret] at hsc'
                have hscEq : sc' = (sc, acc.claims.a.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero]) := by
                  have h' : (vPureB (PublicBlock := PB) Pb).sourceClaims k acc.claims.a (acc.claims.h ++ [(Pb k).logupSumClaim]) = some sc' := hsc'
                  rw [hSrcCl] at h'; exact (Option.some.inj h').symm
                rw [hscEq]
                refine honest_obind0 G _ _ fullLog (hNF.tower k _ _ _ _ _) hTow_H fun tE htE => ?_
                dsimp only [jCoreOf] at htE
                rw [hTow_r] at htE; cases Option.some.inj htE
                refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ => ?_
                exact honest_bind0 G _ _ fullLog (hNF.posBlkEnd k _) hPosE_H
                  (honest_obind0 G _ _ fullLog rfl trivial fun _ _ => trivial)
              · -- Result equality of `blockStepT` when it returns `some y`
                unfold blockStepT at hy
                dsimp only [bseq] at hy ⊢
                rw [run_obind0, b1_run_ret] at hy
                cases hld : (vPureR V).load k with
                | none => rw [hld] at hy; cases hy
                | some blk =>
                    rw [hld] at hy; dsimp only at hy
                    rw [run_obind0, b1_run_ret] at hy
                    cases hps : (if (!(vPureR V).passed k) = true then guard ((vPureR V).stageOk k blk = true) else some ()) with
                    | none => rw [hps] at hy; cases hy
                    | some _ =>
                        rw [hps] at hy; dsimp only at hy
                        rw [run_obind0, b1_run_ret] at hy
                        cases hlo : (guard ((vPureR V).layoutOk k = true) : Option Unit) with
                        | none => rw [hlo] at hy; cases hy
                        | some _ =>
                            have hlo' : V.layoutOk k = true := by
                              unfold vPureR guard at hlo; dsimp only at hlo; split_ifs at hlo with h; exact h
                            rw [hlo] at hy; dsimp only at hy
                            rw [run_obind0, b1_run_ret, hfrK] at hy; dsimp only at hy
                            rw [run_bind0, hPos0_r, run_obind0] at hy
                            cases hdf : (XT.decodeFrame k (frames[k + 1]'hk_lt) statementStart.state
                                startK).run G with
                            | none => rw [hdf] at hy; cases hy
                            | some x =>
                                rw [hdf, hDecF_ok hlo' x hdf] at hy; dsimp only at hy
                                rw [run_bind0, hAbsStg_r, run_obind0, b1_run_ret] at hy
                                cases hrv : (guard ((vPureB (PublicBlock := PB) Pb).revision2 k = true) : Option Unit) with
                                | none => rw [hrv] at hy; cases hy
                                | some _ =>
                                    rw [hrv] at hy; dsimp only at hy
                                    rw [run_obind0, b1_run_ret] at hy
                                    cases hpr : (guard ((vPureB (PublicBlock := PB) Pb).pre k blk (jCoreOf jf, some jf.tower) = true) : Option Unit) with
                                    | none => rw [hpr] at hy; cases hy
                                    | some _ =>
                                        rw [hpr] at hy; dsimp only at hy
                                        rw [run_obind0, hAbsA_r] at hy; dsimp only at hy
                                        rw [run_bind0, hAbsM_r, run_bind0, hChal_r] at hy; dsimp only at hy
                                        rw [run_obind0, hAbsH_r] at hy; dsimp only at hy
                                        rw [run_obind0, hSlots_r blk] at hy; dsimp only at hy
                                        rw [run_obind0, b1_run_ret, hBkPush] at hy; dsimp only at hy
                                        rw [run_obind0, hMask_r] at hy; dsimp only [vPureB] at hy
                                        rw [run_obind0, b1_run_ret] at hy; dsimp only at hy
                                        rw [run_obind0, b1_run_ret] at hy
                                        have hsc' : (vPureB (PublicBlock := PB) Pb).sourceClaims k acc.claims.a
                                            (acc.claims.h ++ [(Pb k).logupSumClaim]) =
                                            some (sc, acc.claims.a.map Block.ZClaim.value,
                                              hs.map Block.ZClaim.value ++ [Fp2.zero]) := hSrcCl
                                        unfold vPureB at hsc'; dsimp only at hsc'
                                        rw [hsc'] at hy; dsimp only [jCoreOf] at hy
                                        rw [run_obind0, hTow_r] at hy; dsimp only at hy
                                        rw [run_obind0, b1_run_ret] at hy
                                        simp only [hio1, hio2, Bool.and_self, guard, ↓reduceIte, run_bind0, run_obind0, b1_run_ret] at hy
                                        split_ifs at hy
                                        exact (Option.some.inj hy).symm
          have hMapId : (List.range blocks).map (0 + ·) = List.range blocks := by
            conv_rhs => rw [← List.map_id (List.range blocks)]
            congr 1; funext x; exact Nat.zero_add x
          rw [hMapId] at hLoop
          refine honest_obind0 G _ _ fullLog
            (B1Verify.rlog_ofoldMT G _ (B1Verify.rlog_blockStepT G hNF (vPureR V) (vPureB Pb) frames statementStart.state) _ _)
            hLoop.1 fun z hz => ?_
          rw [hLoop.2 z hz]; dsimp only [bseq]
          -- 8. `accTailT` (OUT-C + joint attachment)
          obtain ⟨hbd27, hsrc27, hpos27⟩ := hblk_inv blocks (le_refl _)
          have h27 : 1 + blocks = 27 := rfl
          rw [h27] at hbd27 hsrc27 hpos27
          obtain ⟨_, _, ⟨fin, hfin_fr, hemOut⟩, hlg28_eq⟩ := houtStep
          have hlogS27 : ∀ x qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
              (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
              (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts))[x]? = some qv →
              (lg 27)[offSrc + x]? = some qv := fun x qv hq =>
            b1_get_pfx (hlg_pfx 0 27 (Nat.zero_le _) (by omega)) (hlg_0 ▸ hlogS1 x qv hq)
          have hOV := emitOutJT_ok_verify P hR hW hIn hOut tok hv d hL20 G C hCeq s hseq src offSrc (st 27) fin
            (inf 28).outE (pp 27) (cnt 27) (lg 27) fullLog (hsteps 27 (by rw [hlenSteps]; omega)).1
            hpos27 (by rw [hsrc27, hst0_eq]; rfl) hdS hrS hlogS27 hemOut (hlg28_eq ▸ hlg28 ▸ List.prefix_refl _)
          obtain ⟨hOutPos0, hOutPosE, outSeg, stO, etO, afterH, outEmitted, outCensus, cn, wJ, jBytes,
            hstO, hetO, hDecOutH, hDecOutOk, hOutVH, hOutVRun, hOutPush, hFinCn, hProjW, hJoint⟩ := hOV
          rw [hbd27] at hDecOutH hDecOutOk
          unfold accTailT
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
            honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
            honest_obind0 G _ _ fullLog rfl trivial fun rawO hrawO => ?_
          have hrawO_eq : rawO = fin.frame := by
            rw [b1_run_ret, List.getElem?_eq_getElem (by rw [hfl28]; decide), ← hfin_fr] at hrawO
            exact (Option.some.inj hrawO).symm
          rw [hrawO_eq]
          have hPosOut0_H : Honest G (XT.posOut0 (st (0 + blocks + 1)).transcript) fullLog := by
            show Honest G (reaskOnly [trI.outE.cPos0, trI.outE.cPos0 + 1] (posOC (st 27).transcript)) fullLog
            rw [htrI_outE]; exact honest_reaskOnly_posOC G _ _ fullLog hOutPos0
          have hPosOut0_r : (XT.posOut0 (st (0 + blocks + 1)).transcript).run G = stO := by
            show (reaskOnly _ (posOC (st 27).transcript)).run G = stO
            rw [run_reaskOnly]; exact hstO
          refine honest_bind0 G _ _ fullLog (hNF.posOut0 _) hPosOut0_H ?_
          rw [hPosOut0_r]
          have hDecOut_H : Honest G (XT.decodeOut fin.frame ((vPureR V).state statementStart) stO) fullLog := by
            show Honest G (decodeOutT (lrV2OC (L := Lq)) V.maskTag
              (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk) shield3bOutJointGeo
              (outDecPs 1 (outShape C).depth trI.outE) fin.frame statementStart.state stO) fullLog
            rw [hVmask, hVout, htrI_outE]; exact hDecOutH
          refine honest_obind0 G _ _ fullLog (hNF.decodeOut _ _ _) hDecOut_H fun xO hxO => ?_
          have hxO_eq : xO.1 = outSeg ∧ decodeJAttachment shield3bOutJointGeo jBytes = .ok xO.2.1 ∧ xO.2.2 = etO := by
            change (decodeOutT (lrV2OC (L := Lq)) V.maskTag
              (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk) shield3bOutJointGeo
              (outDecPs 1 (outShape C).depth trI.outE) fin.frame statementStart.state stO).run G = some xO at hxO
            rw [hVmask, hVout, htrI_outE] at hxO
            exact hDecOutOk xO hxO
          obtain ⟨outSeg', proofO, endO⟩ := xO
          obtain ⟨hsegO, hpfO, hendO⟩ := hxO_eq
          dsimp only at hsegO hendO
          subst outSeg'; subst endO
          dsimp only
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ => ?_
          have hOutC_H : Honest G (XT.outC outSeg (st (0 + blocks + 1)).transcript) fullLog := by
            show Honest G (bind0 (outcVerifyT (lrV2OC (L := Lq)) V.output C.stageTag 2 256 1 (outShape C).depth
              trI.outE.outCI outSeg (st 27).transcript) _) fullLog
            refine honest_bind0 G _ _ fullLog (B1Verify.rlog_outcVerifyT _ G _ _ _ _ _ _ _ _ _) ?_ trivial
            rw [hVout, htrI_outE]; exact hOutVH
          refine honest_obind0 G _ _ fullLog (hNF.outC _ _) hOutC_H fun yO hyO => ?_
          have hyO_eq : yO = (afterH, outEmitted, []) := by
            change (bind0 (outcVerifyT (lrV2OC (L := Lq)) V.output C.stageTag 2 256 1 (outShape C).depth
              trI.outE.outCI outSeg (st 27).transcript) fun x => ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2))).run G =
              some yO at hyO
            rw [run_bind0, hVout, htrI_outE, hOutVRun, b1_run_ret] at hyO
            simp only [Except.toOption, Option.map_some] at hyO
            exact (Option.some.inj hyO).symm
          rw [hyO_eq]; dsimp only
          refine honest_obind0 G _ _ fullLog rfl trivial fun cO hcO => ?_
          have hcO_eq : cO = outCensus := by
            change pushAll (st 27).joint.census .outC outEmitted = some cO at hcO
            rw [hOutPush] at hcO; exact (Option.some.inj hcO).symm
          rw [hcO_eq]
          refine honest_obind0 G _ _ fullLog rfl trivial fun _ _ =>
            honest_obind0 G _ _ fullLog rfl trivial fun cn' hcn' => ?_
          rw [b1_run_ret, hFinCn] at hcn'; cases Option.some.inj hcn'
          refine honest_obind0 G _ _ fullLog rfl trivial fun wc hwc => ?_
          have hwc_eq : wc = wJ := by
            change WideExec.projectWide cn = some wc at hwc
            rw [hProjW] at hwc; exact (Option.some.inj hwc).symm
          rw [hwc_eq]
          obtain ⟨hJ_H, hJ_r⟩ := hJoint proofO hpfO
          have hJoint_H : Honest G (XT.joint src.oracle.root wJ proofO afterH) fullLog := by
            show Honest G (jointAttT (lrV2OC (L := Lq)) V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog)
              afterH src.oracle.root wJ proofO trI.outE.jInfo) fullLog
            rw [hVtags, hVjkey, hVntt, htrI_outE]; exact hJ_H
          have hJoint_r : (XT.joint src.oracle.root wJ proofO afterH).run G = some fin.state.transcript := by
            show (jointAttT (lrV2OC (L := Lq)) V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog)
              afterH src.oracle.root wJ proofO trI.outE.jInfo).run G = some fin.state.transcript
            rw [hVtags, hVjkey, hVntt, htrI_outE]; exact hJ_r
          refine honest_obind0 G _ _ fullLog (hNF.joint _ _ _ _) hJoint_H fun tFin htFin => ?_
          rw [hJoint_r] at htFin; cases Option.some.inj htFin
          have hPosOutE_H : Honest G (XT.posOutEnd fin.state.transcript) fullLog := by
            show Honest G (reaskOnly [trI.outE.cPosEnd, trI.outE.cPosEnd + 1] (posOC fin.state.transcript)) fullLog
            rw [htrI_outE]; exact honest_reaskOnly_posOC G _ _ fullLog hOutPosE
          exact honest_bind0 G _ _ fullLog (hNF.posOutEnd _) hPosOutE_H trivial

/-! ### Top-level deployed prover honesty (`honest_publishT`, `honest_tailDT`, `honest_topTailT`, `honest_topT`) -/

theorem honest_publishT {L : ℕ} {Owner : Type} (G : QB L → Dig)
    (chkT : List (List UInt8) → TOC (QB L) Dig (Option Unit)) (tr : Trace Owner (List UInt8)) (log : List (QB L))
    (hr : ∀ fr, rlog G (chkT fr) = []) (hchk : ∀ fr, tr.publicView = .ok fr → Honest G (chkT fr) log) :
    Honest G (publishT chkT tr) log := by
  unfold publishT
  cases hp : tr.publicView with
  | error e => trivial
  | ok frames => exact honest_bind0 G _ _ log (hr frames) (hchk frames hp) trivial

theorem honest_tailDT {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr)
    (hv : classifySpecP R tok = some s.verdict) (d : Draws) (lv : List (Array Dig)) (t : Tr) (c : ℕ)
    (log : List (QB Lq)) (hc : log.length = c)
    (hlv : lv = (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg s)).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg s))).depth (sampleD R hR hWeights hIn hOut cfg tok s hv d).token).run G)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg s)).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg s))).depth
      (sampleD R hR hWeights hIn hOut cfg tok s hv d).token))[x]? = some qv → log[x]? = some qv) :
    Honest G (tailDT Lq R hR hWeights hIn hOut cfg tok s hv d lv t c) log := by
  unfold tailDT
  rw [honest_bindC]
  refine ⟨?_, ?_⟩
  · rw [hlv]
    exact honest_pTraceT (instS cfg s) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
      (cfg.hStmt₀.symm ▸ hOut) tok (by rw [show (instS cfg s).statement = R from cfg.hStmt₀]; exact hv) d hL20 G t c log
      hc hlogTok
  · cases ho : (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg s)) (shieldBad (instS cfg s))
        lv 2 256 3 256 2 256 1 0 (sampleD R hR hWeights hIn hOut cfg tok s hv d) t c).run G with
    | none => trivial
    | some p =>
        obtain ⟨tr, trI⟩ := p
        unfold tailContT
        refine honest_bind0 G _ _ _ (B1TopT.rlog_publishT G _ (fun fr => rlog_verifyT _ G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trI fr) tr)
          ?_ trivial
        refine honest_publishT G _ tr _ (fun fr => rlog_verifyT _ G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trI fr) fun frames hpub => ?_
        exact honest_verifyT (instS cfg s) { cfg.R₀ with entry := { cfg.baseEntry with transcript := some t } }
          (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut)
          tok (by rw [show (instS cfg s).statement = R from cfg.hStmt₀]; exact hv) d hL20 G t rfl
          (shieldConfigR lrV2 (instS cfg s)) rfl (pubS R cfg s t) rfl (pbOf lrV2 (instS cfg s)) rfl
          (sampleD R hR hWeights hIn hOut cfg tok s hv d) rfl lv hlv c log hc hlogTok tr trI frames ho hpub

theorem honest_topTailT {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (s : ClsStmt Hdr) (hv : classifySpecP R tok = some s.verdict)
    (cs : JFullSaltedCoins rJ tJ rB tB) (lv : List (Array Dig)) (t : Tr) (c : ℕ) (log : List (QB Lq))
    (hc : log.length = c)
    (hlv : lv = (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg s)).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg s))).depth
      (sampleD R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs)).token).run G)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg s)).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg s))).depth
      (sampleD R hR hWeights hIn hOut cfg tok s hv (jInstallFullSaltedDrawsS dBase cs)).token))[x]? = some qv →
      log[x]? = some qv) :
    Honest G (topTailT Lq R hR hWeights hIn hOut cfg dBase tok s hv cs lv t c) log := by
  unfold topTailT
  exact honest_tailDT Lq hL20 R hR hWeights hIn hOut cfg G tok s hv (jInstallFullSaltedDrawsS dBase cs) lv t c log hc hlv hlogTok

/-- **Main Piece [A] theorem: unconditional honesty of `B1TopT.topT`** (zero collision premise, zero canonicality
premise, every oracle `G`, every input `tok`, every coin draw `cs`). -/
theorem honest_topT {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (G : QB Lq → Dig) (W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    Honest G (topT Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs) [] := by
  unfold topT
  split
  · trivial
  · rename_i v hv
    rw [honest_bindC]
    refine ⟨honest_ofOC G _ [], ?_⟩
    rw [honest_bindC]
    refine ⟨honest_ofOC G _ _, ?_⟩
    set lv := (ofOC (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
      (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1))).run G
    set stmt : ClsStmt Hdr := ⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩
    have hplane : pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
        (jTeCoinsToEpx cs.1.1.1.1) =
        tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg stmt)).stageTag
          (tokShape (shieldConfigR lrV2 (instS cfg stmt))).depth
          (sampleD R hR hWeights hIn hOut cfg tok stmt hv (jInstallFullSaltedDrawsS dBase cs)).token := by
      rw [planeTreeOC_eq_tableTreeOC, stageTag_shieldConfigR, tokShape_shieldConfigR, sampleD,
        fromAdmissible_token, jInstallFullSaltedDrawsS_token, topEpTable_hdr]
    have hlv_eq : lv = (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg stmt)).stageTag
        (tokShape (shieldConfigR lrV2 (instS cfg stmt))).depth
        (sampleD R hR hWeights hIn hOut cfg tok stmt hv (jInstallFullSaltedDrawsS dBase cs)).token).run G := by
      simp only [lv, run_ofOC, hplane]
    have hlen : (([] ++ rlog G (ofOC (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
        (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1)))) ++
        rlog G (ofOC (clsStartOC cfg.domain cfg.key cfg.hw stmt))).length =
        0 + (rlog G (ofOC (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
          (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1)))).length +
          (rlog G (ofOC (clsStartOC cfg.domain cfg.key cfg.hw stmt))).length := by
      simp only [List.nil_append, List.length_append, Nat.zero_add]
    have hlogTok : ∀ x qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg stmt)).stageTag
        (tokShape (shieldConfigR lrV2 (instS cfg stmt))).depth
        (sampleD R hR hWeights hIn hOut cfg tok stmt hv (jInstallFullSaltedDrawsS dBase cs)).token))[x]? = some qv →
        (([] ++ rlog G (ofOC (pPlaneOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
          (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1)))) ++
          rlog G (ofOC (clsStartOC cfg.domain cfg.key cfg.hw stmt)))[x]? = some qv := fun x qv hq => by
      rw [List.nil_append, rlog_ofOC, hplane]
      exact b1_get_pfx (List.prefix_append _ _) hq
    exact honest_topTailT Lq hL20 R hR hWeights hIn hOut cfg dBase G tok stmt hv cs lv _ _ _ hlen hlv_eq hlogTok

end VerifyTop

/-! ## 5. Non-vacuity: positive wire/fold/publish fixture and failure controls -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises d := d = zeroDig
  honestAccepts d :=
    jDigOf d.toList = .ok d ∧
    digOf? d.toList = some d ∧
    (∀ rest, rdDig (d.toList ++ rest) = .ok (d, rest)) ∧
    jDigOf (d.toList.take 31) ≠ .ok d ∧
    (∀ G : QB 64 → Dig,
      Honest G (ofoldMT (L := 64) (fun b (_ : ℕ) => ret (some (b + 1))) 0 [1, 2]) [] ∧
      (ofoldMT (L := 64) (fun b (_ : ℕ) => ret (some (b + 1))) 0 [1, 2]).run G = some 2 ∧
      Honest G (obind0 (L := 64) (ret (none : Option ℕ)) (fun n => ret (some n))) [] ∧
      (obind0 (L := 64) (ret (none : Option ℕ)) (fun n => ret (some n))).run G = none ∧
      Honest G (publishT (L := 64) (fun _ => ret (some ())) (Trace.done () : Trace Unit (List UInt8))) [] ∧
      Honest G (publishT (L := 64) (fun _ => ret (some ())) (Trace.refused () : Trace Unit (List UInt8))) [])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨zeroDig, rfl, jDigOf_toList zeroDig, digOf?_toList zeroDig, fun rest => Block.rdDig_enc zeroDig rest, ?_, fun G => ?_⟩
  · intro h
    have hlen : (zeroDig.toList.take 31).length = 31 := by simp
    unfold jDigOf at h
    simp only [hlen, Nat.reduceEqDiff, ↓reduceDIte] at h
    cases h
  · refine ⟨honest_ofoldMT G _ (fun _ _ => rfl) [] (fun _ _ => True) [1, 2] 0 trivial (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩),
      rfl,
      honest_obind0 G _ _ [] rfl trivial (fun _ h => by cases h),
      by rw [run_obind0, b1_run_ret],
      honest_publishT G _ _ [] (fun _ => rfl) (fun _ _ => trivial),
      honest_publishT G _ _ [] (fun _ => rfl) (fun _ _ => trivial)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1VerifyH
