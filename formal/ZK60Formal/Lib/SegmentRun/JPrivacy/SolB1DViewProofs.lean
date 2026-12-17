/-
Complete slot proofs read from the existing retained endpoint, tower and segment views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndProofs
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSNVGood

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.HonestClassify ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs astQs astHostCoeffs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At d2At_pos inpAt inpCast incInp outInp blkInp hdOfAt pubOfV goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segCs segRhos segBlk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot epRdOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DProofValues (viewSlotProof programSlotProof program_proof_segment_view)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- The host record of the ACTUAL D2 provider is the same public answer reader. -/
theorem actual_hosts_nf : astHostCoeffs (hdOfAt B W v) = SolB1DHostCode.answerHosts cfg (extend (vJ B W v)) := rfl

/-- Undo the public middle-segment index at its actual block. -/
theorem block_index_roundtrip (k : Fin blocks) (h0 : (blkSeg k).val ≠ 0) (h27 : (blkSeg k).val ≠ 27) :
    segBlk (blkSeg k) h0 h27 = k := by
  apply Fin.ext
  change k.val + 1 - 1 = k.val
  omega

variable (vd : ℕ) (ha : goodAt B hdom hsh hx0 W v)

/-- The input branch uses its EXISTING actual input half, with its own type. -/
theorem input_half_nf :
    inpAt B hdom hsh hx0 hPins W v ha vd ⟨0,by decide⟩ = incInp B hdom hsh hx0 hPins W v ha vd := by
  unfold inpAt
  rw [dite_eq_left rfl]
  rfl

/-- The output branch uses its EXISTING actual output half. -/
theorem output_half_nf :
    inpAt B hdom hsh hx0 hPins W v ha vd ⟨27,by decide⟩ = outInp B hdom hsh hx0 hPins W v ha vd := by
  unfold inpAt
  rw [dite_eq_right (by decide),dite_eq_left rfl]
  rfl

/-- Transport of the SAME block input half along equal block indices. -/
theorem block_half_cast (j k : Fin blocks) (hj : j = k) (hs : blkSeg j = blkSeg k) :
    inpCast B hdom hsh hx0 hPins W v ha vd hs (blkInp B hdom hsh hx0 hPins W v ha vd j) =
      blkInp B hdom hsh hx0 hPins W v ha vd k := by
  cases hj
  rfl

/-- The actual middle branch selects the SAME original block input half. -/
theorem block_half_nf (k : Fin blocks) :
    inpAt B hdom hsh hx0 hPins W v ha vd (blkSeg k) = blkInp B hdom hsh hx0 hPins W v ha vd k := by
  have h0 : (blkSeg k).val ≠ 0 := by change k.val + 1 ≠ 0; omega
  have h27 : (blkSeg k).val ≠ 27 := by
    have hk : k.val < 26 := k.isLt
    change k.val + 1 ≠ 27
    omega
  unfold inpAt
  rw [dite_eq_right h0,dite_eq_right h27]
  exact block_half_cast B hdom hsh hx0 hPins W v vd ha _ k (block_index_roundtrip k h0 h27) _

include ha in
/-- ALL actual segment challenges are the original public answer values. -/
theorem actual_data_public (s : Fin 28) :
    (d2At B hdom hsh hx0 hPins W v vd s).c = (fun j => (segCs (extend (vJ B W v)) s j).toK shdP_U) ∧
    (d2At B hdom hsh hx0 hPins W v vd s).ρ =
      (fun j => vecK shdP_U ((shdP_L2Spec s).n j + 1) (segRhos (extend (vJ B W v)) s j)) := by
  rw [d2At_pos B hdom hsh hx0 hPins W v vd s ha]
  exact ⟨rfl,rfl⟩

include ha in
/-- The actual input D2 function, as a WHOLE function of data/coins/slot/vector. -/
theorem actual_input_f :
    (d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).f =
      incFL1 hR hW hIn cfg hPins dBase (l2Fix ⟨0,by decide⟩) vd (extend (vJ B W v)) := by
  rw [d2At_pos B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩ ha]
  change (inpAt B hdom hsh hx0 hPins W v ha vd ⟨0,by decide⟩).f = _
  rw [input_half_nf B hdom hsh hx0 hPins W v vd ha]
  rfl

include ha in
/-- The actual output D2 whole function. -/
theorem actual_output_f :
    (d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).f =
      outFL1 hR hW hIn hOut cfg dBase l2Fix vd (extend (vJ B W v)) := by
  rw [d2At_pos B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩ ha]
  change (inpAt B hdom hsh hx0 hPins W v ha vd ⟨27,by decide⟩).f = _
  rw [output_half_nf B hdom hsh hx0 hPins W v vd ha]
  rfl

include ha in
/-- The actual block D2 whole function at every original block. -/
theorem actual_block_f (k : Fin blocks) :
    (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).f =
      fun y w => blkFL1 hR hW hIn cfg dBase l2Fix vd (extend (vJ B W v)) y w k := by
  rw [d2At_pos B hdom hsh hx0 hPins W v vd (blkSeg k) ha]
  change (inpAt B hdom hsh hx0 hPins W v ha vd (blkSeg k)).f = _
  rw [block_half_nf B hdom hsh hx0 hPins W v vd ha k]
  rfl

/-- The actual evaluated native coin type, with the existing tower constructors. -/
abbrev proofNativeCoins := JNativeL1Coins jInstalledEpSpec
  (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)) (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
  (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
  (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))

/-- The EXISTING native retained Level-1 view type. -/
abbrev proofRetainedL1 := JNativeL1View jInstalledEpSpec astKs
  (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)) (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotTerms (incTermWords outTermWords blkTermWords)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incBp incEl incDfU incAsgL1 incPlaneL1 incPairL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outDfU outAsgL1 outPlaneL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkW drL1 blkHistU blkDfU blkPlaneL1 pairAt)

/-- A pure complete input proof from existing retained views and public answers. -/
noncomputable def inputViewProof (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩))
    (t : Fin (shdSegNS ⟨0,by decide⟩)) : SlotProof :=
  let u := extend (vJ B W v)
  viewSlotProof ⟨0,by decide⟩ (SolB1DHostCode.answerHosts cfg u) u x2 t
    (incTermWords cfg vd u (epRdOf B hdom hsh hPins W v vd x1.1).1 (x1.2.1.2.1 ⟨0,by decide⟩) t)

/-- A pure complete output proof; the retained selected terminal is site53. -/
noncomputable def outputViewProof (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩))
    (t : Fin (shdSegNS ⟨27,by decide⟩)) : SlotProof :=
  let u := extend (vJ B W v)
  viewSlotProof ⟨27,by decide⟩ (SolB1DHostCode.answerHosts cfg u) u x2 t
    (outTermWords cfg vd u (epRdOf B hdom hsh hPins W v vd x1.1).2 (x1.2.1.2.1 ⟨53,by decide⟩) t)

/-- A pure complete block proof from its EXISTING compact and joint values. -/
noncomputable def blockViewProof (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k)))
    (t : Fin (shdSegNS (blkSeg k))) : SlotProof :=
  let u := extend (vJ B W v)
  viewSlotProof (blkSeg k) (SolB1DHostCode.answerHosts cfg u) u x2 t
    (blkTermWords cfg vd u (x1.2.2 k).2.1
      (x1.2.1.2.1 ⟨2 * k.val + 1,by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
      (x1.2.1.2.1 ⟨2 * (k.val + 1),by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩) k t)

variable (y : AdmissibleFor R vd) (w : proofNativeCoins B hdom hsh hx0 W v)
  (c : ShdL2Coins GF shdP_K shdP_L2Spec)

include ha in
/-- At EVERY actual segment, the full retained proof is the original
program record at the SAME polynomial, challenges and mask coins. -/
theorem actual_segment_view (s : Fin 28) (t : Fin (shdSegNS s)) (terms : List Fp2) :
    viewSlotProof s (SolB1DHostCode.answerHosts cfg (extend (vJ B W v))) (extend (vJ B W v))
      ((d2At B hdom hsh hx0 hPins W v vd s).view y w (c s)) t terms =
    programSlotProof s (SolB1DHostCode.answerHosts cfg (extend (vJ B W v))) (extend (vJ B W v))
      ((d2At B hdom hsh hx0 hPins W v vd s).f y w) (c s) t terms := by
  have hp := actual_data_public B hdom hsh hx0 hPins W v vd ha s
  have h := program_proof_segment_view s (astHostCoeffs (hdOfAt B W v)) (extend (vJ B W v))
    (d2At B hdom hsh hx0 hPins W v vd s) hp.1 hp.2 y w (c s) t terms
  exact h

/-- Existing input proof value at the actual evaluated coin type and fixed source. -/
noncomputable def inputProgramProof (t : Fin (shdSegNS ⟨0,by decide⟩)) : SlotProof :=
  let u := extend (vJ B W v)
  let P := atLog (incBp cfg vd u) (incEl cfg vd t.val)
  programSlotProof ⟨0,by decide⟩ (SolB1DHostCode.answerHosts cfg u) u
    (incFL1 hR hW hIn cfg hPins dBase (l2Fix ⟨0,by decide⟩) vd u y w) (c ⟨0,by decide⟩) t
    (ConcreteSlots.privateWords shdP_U shdP_hbij P (incAsgL1 cfg dBase (c ⟨0,by decide⟩) vd y w u)
      (jIncSel t.val) (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) (incDfU cfg vd u t.val)
      ((segRhos u ⟨0,by decide⟩ t).take (slotShape P t.val).1) ((segRhos u ⟨0,by decide⟩ t).drop (slotShape P t.val).1))

/-- Existing output proof value at the actual evaluated coin type. -/
noncomputable def outputProgramProof (t : Fin (shdSegNS ⟨27,by decide⟩)) : SlotProof :=
  let u := extend (vJ B W v)
  let P := atLog (outBp cfg vd) (outBp cfg vd).endpointLogN
  programSlotProof ⟨27,by decide⟩ (SolB1DHostCode.answerHosts cfg u) u
    (outFL1 hR hW hIn hOut cfg dBase l2Fix vd u y w) (c ⟨27,by decide⟩) t
    (ConcreteSlots.privateWords shdP_U shdP_hbij P (outAsgL1 hOut dBase c vd y w u)
      (jOutcSel t.val) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (jOutcSel t.val)) (outDfU cfg vd u t.val)
      ((segRhos u ⟨27,by decide⟩ t).take (slotShape P t.val).1) ((segRhos u ⟨27,by decide⟩ t).drop (slotShape P t.val).1))

/-- Existing block proof value at the actual evaluated coin type. -/
noncomputable def blockProgramProof (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) : SlotProof :=
  let u := extend (vJ B W v)
  let P := atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN
  programSlotProof (blkSeg k) (SolB1DHostCode.answerHosts cfg u) u
    (blkFL1 hR hW hIn cfg dBase l2Fix vd u y w k) (c (blkSeg k)) t
    (ConcreteSlots.privateWords shdP_U shdP_hbij P
      (BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase c w).block k) ((drL1 dBase c w).compact k) (blkHistU cfg vd u k t.val))
      (Blk.selected k.val t.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (Blk.selected k.val t.val))
      (blkDfU cfg vd u k t.val) ((segRhos u (blkSeg k) t).take (slotShape P t.val).1)
      ((segRhos u (blkSeg k) t).drop (slotShape P t.val).1))

include ha in
/-- ALL fields of the input proof are the PURE getters of the SAME D1/D2 views.
The existing terminal-word law is APPLIED at every original mask coin. -/
theorem input_program_view (t : Fin (shdSegNS ⟨0,by decide⟩)) :
    inputProgramProof B hdom hsh hx0 hPins W v vd y w c t =
    inputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y w)
      ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y w (c ⟨0,by decide⟩)) t := by
  have ht := SolB1DSlotTerms.input_term_words B hdom hsh hx0 hPins W v vd y w ha (c ⟨0,by decide⟩) t
  unfold inputProgramProof inputViewProof
  dsimp only
  rw [ht]
  rw [← actual_input_f B hdom hsh hx0 hPins W v vd ha]
  exact (actual_segment_view B hdom hsh hx0 hPins W v vd ha y w c ⟨0,by decide⟩ t _).symm

include ha in
/-- Every original output proof field is read from the SAME retained views. -/
theorem output_program_view (t : Fin (shdSegNS ⟨27,by decide⟩)) :
    outputProgramProof B hdom hsh hx0 W v vd y w c t =
    outputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y w)
      ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y w (c ⟨27,by decide⟩)) t := by
  have ht := SolB1DSlotTerms.output_term_words B hdom hsh hx0 hPins W v vd y w ha c t
  unfold outputProgramProof outputViewProof
  dsimp only
  rw [ht]
  rw [← actual_output_f B hdom hsh hx0 hPins W v vd ha]
  exact (actual_segment_view B hdom hsh hx0 hPins W v vd ha y w c ⟨27,by decide⟩ t _).symm

include ha in
/-- Every block's FULL proof is the PURE getter from its SAME retained views. -/
theorem block_program_view (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    blockProgramProof B hdom hsh hx0 W v vd y w c k t =
    blockViewProof B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y w) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y w (c (blkSeg k))) t := by
  have ht := SolB1DSlotTerms.block_term_words B hdom hsh hx0 (epTot B hdom hsh hPins) W v vd y w ha c k t
  unfold blockProgramProof blockViewProof
  dsimp only
  rw [ht]
  rw [← congrFun (congrFun (actual_block_f B hdom hsh hx0 hPins W v vd ha k) y) w]
  exact (actual_segment_view B hdom hsh hx0 hPins W v vd ha y w c (blkSeg k) t _).symm

open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJoint_coins_eq astBlk_coins_eq)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)

/-- The original installed coins transported by the EXISTING canonical type laws. -/
noncomputable def proofCoins (cs : JFullSaltedCoins rJ tJ rB tB) : proofNativeCoins B hdom hsh hx0 W v :=
  jL1CoinsEquiv
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))) cs.1.1

include ha in
/-- The SAME original input proof value is its pure retained-view getter.
The canonical coin transport is exactly the one required by DPartA. -/
theorem input_proof_view (cs : JFullSaltedCoins rJ tJ rB tB) (t : Fin (shdSegNS (⟨0,by decide⟩))) :
    SolB1DProofValues.inputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) (hPins:=hPins) (l2Fix ⟨0,by decide⟩) t =
    inputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨0,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨0,by decide⟩))) t := by
  change inputProgramProof B hdom hsh hx0 hPins W v vd y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 t = _
  exact input_program_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 t

include ha in
/-- The SAME original output proof value is its pure retained-view getter.
The canonical coin transport is exactly the one required by DPartA. -/
theorem output_proof_view (cs : JFullSaltedCoins rJ tJ rB tB) (t : Fin (shdSegNS (⟨27,by decide⟩))) :
    SolB1DProofValues.outputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix t =
    outputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨27,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨27,by decide⟩))) t := by
  change outputProgramProof B hdom hsh hx0 W v vd y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 t = _
  exact output_program_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 t

include ha in
/-- The SAME original block proof value is its pure retained-view getter.
The canonical coin transport is exactly the one required by DPartA. -/
theorem block_proof_view (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    SolB1DProofValues.blockProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix k t =
    blockViewProof B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) t := by
  change blockProgramProof B hdom hsh hx0 W v vd y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 k t = _
  exact block_program_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 k t

include ha in
/-- The COMPLETE original input proof list is the pure ordered retained list. -/
theorem input_list_view (cs : JFullSaltedCoins rJ tJ rB tB) :
    List.ofFn (fun t => SolB1DProofValues.inputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) (hPins:=hPins) (l2Fix ⟨0,by decide⟩) t) =
    List.ofFn (fun t => inputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨0,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨0,by decide⟩))) t) := by
  apply congrArg List.ofFn
  funext t
  exact input_proof_view B hdom hsh hx0 hPins W v vd ha y cs t

include ha in
/-- The COMPLETE original output proof list is the pure ordered retained list. -/
theorem output_list_view (cs : JFullSaltedCoins rJ tJ rB tB) :
    List.ofFn (fun t => SolB1DProofValues.outputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix t) =
    List.ofFn (fun t => outputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨27,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨27,by decide⟩))) t) := by
  apply congrArg List.ofFn
  funext t
  exact output_proof_view B hdom hsh hx0 hPins W v vd ha y cs t

include ha in
/-- The COMPLETE original block proof list is the pure ordered retained list. -/
theorem block_list_view (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    List.ofFn (fun t => SolB1DProofValues.blockProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix k t) =
    List.ofFn (fun t => blockViewProof B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) t) := by
  apply congrArg List.ofFn
  funext t
  exact block_proof_view B hdom hsh hx0 hPins W v vd ha y cs k t

/-- All original proof lists at one verdict, stated using the exact already
proved source-to-retained equations, with no premise on reader fields. -/
noncomputable def retainedProofsAt : Prop :=
  ∀ (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB),
    (List.ofFn (fun t => SolB1DProofValues.inputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) (hPins:=hPins) (l2Fix ⟨0,by decide⟩) t) =
    List.ofFn (fun t => inputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨0,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨0,by decide⟩))) t)) ∧
    (List.ofFn (fun t => SolB1DProofValues.outputProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix t) =
    List.ofFn (fun t => outputViewProof B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      ((d2At B hdom hsh hx0 hPins W v vd (⟨27,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨27,by decide⟩))) t)) ∧
    (∀ k : Fin blocks, List.ofFn (fun t => SolB1DProofValues.blockProofValue
      (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (hJ:=astJoint_coins_eq rJ _ tJ _) (hB:=fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      (vd:=vd) (y:=y) (cs:=cs) (v:=vJ B W v) l2Fix k t) =
    List.ofFn (fun t => blockViewProof B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) t))

include ha in
/-- All 28 COMPLETE retained proof lists follow from the SAME acceptance. -/
theorem retained_proofs_of_acceptance : retainedProofsAt B hdom hsh hx0 hPins W v vd := by
  intro y cs
  exact ⟨input_list_view B hdom hsh hx0 hPins W v vd ha y cs,
    output_list_view B hdom hsh hx0 hPins W v vd ha y cs,
    fun k => block_list_view B hdom hsh hx0 hPins W v vd ha y cs k⟩

/-- Dropping the complete input proof list fails its actual ordered slot count. -/
theorem input_retained_nonempty (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) :
    List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 x2) ≠ [] := by
  intro h
  have hn := congrArg List.length h
  rw [List.length_ofFn,List.length_nil] at hn
  have hz : shdSegNS (0 : Fin 28) ≠ 0 := by decide
  exact hz hn

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic mkStartState)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (incEndAt outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeInJPure encodeJOutPure)

include ha in
/-- The SAME actual accepted input frame and ending tag use the complete
PURE retained-view list; all original encoder fields are preserved. -/
theorem accepted_input_retained_proofs (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let hd := headAt hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
    let st := mkStartState s hd.header hd.source
    let ei := incEndAt hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
      e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
    ∃ sps : List SlotProof, e.input.slots.2.2.1 = some (sps,ei.cur) ∧
      sps = List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
        ((d2At B hdom hsh hx0 hPins W v vd (⟨0,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨0,by decide⟩)))) ∧
      encodeInJPure (InWire.jInStageGeom C.input) ⟨none,e.inOpen.core e.input.slots.2.1 sps,[e.token]⟩
        st.owner.sourceSeal.root st.binding e.input.bind.1 ei.tag = .ok e.stages.input.2.1 ∧
      e.stages.input.2.2 = ei.tag := by
  intro u s C hd st ei
  obtain ⟨sps,hs,hvalue,hencode,htag⟩ := SolB1DEndProofs.accepted_input_proofs
    hR hW hIn hOut cfg dBase (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
    (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _)
    vd y cs hL hdom hsh hx0 (vJ B W v) ha hPins (l2Fix ⟨0,by decide⟩) e he
  exact ⟨sps,hs,hvalue.trans (input_list_view B hdom hsh hx0 hPins W v vd ha y cs),hencode,htag⟩

include ha in
/-- The SAME actual accepted output frame and ending tag use the complete
PURE retained-view list; all original encoder fields are preserved. -/
theorem accepted_output_retained_proofs (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    ∃ sps : List SlotProof, e.output.slots.2.2.1 = some (sps,eo.cur) ∧
      sps = List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
        ((d2At B hdom hsh hx0 hPins W v vd (⟨27,by decide⟩)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (⟨27,by decide⟩)))) ∧
      encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
        ⟨none,e.outOpen.core e.output.slots.2.1 sps,[]⟩ eo.tower.1 before.binding e.stages.block.2.2 eo.tag = .ok e.stages.output.2.1 ∧
      e.stages.output.2.2 = eo.tag := by
  intro u s C before eo
  obtain ⟨sps,hs,hvalue,hencode,htag⟩ := SolB1DEndProofs.accepted_output_proofs
    hR hW hIn hOut cfg dBase (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
    (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _)
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix e he
  exact ⟨sps,hs,hvalue.trans (output_list_view B hdom hsh hx0 hPins W v vd ha y cs),hencode,htag⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- At the admitted deployed run, an ACTUAL accepted answer vector realizes
all 28 retained proof-list laws for every verdict and original installed coin.
The acceptance witness is the delivered completeness-based dependency. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd, retainedProofsAt B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd => retained_proofs_of_acceptance B admDom admSh ⟨admX⟩
    CompleteSVJ.jConfigPinsS_adm W v vd ha⟩

/-- A refused token cannot be a fixture, and dropping the retained input
proof list fails its ORIGINAL slot count at every existing retained view. -/
theorem nonVacuity_discriminates (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) :
    (∀ x : JAdmInput admRunS, x.1 ≠ oobTokS) ∧
    List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 x2) ≠ [] :=
  ⟨ZkSNVAcc.nonVacuity_discriminates.1,input_retained_nonempty B hdom hsh hx0 hPins W v vd x1 x2⟩

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeBlockJPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)

include ha in
/-- Each SAME original accepted block frame and body uses its COMPLETE
pure retained-view proof list at the SAME original frame position. -/
theorem accepted_block_retained_proofs (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    ∃ (before : WireRun.RunState Committed) (ws : Dig) (frame : Frame) (act : Bool) (t : Tr)
      (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
      (ar hr mr : Dig) (tow : List UInt8) (et : Dig),
      sourceCustody s.prepared before ∧ e.stages.block.2.1[k.val]? = some frame ∧
      encodeBlockJPure ((incCfg cfg vd).middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et = .ok frame ∧
      (jBlkBodyProg L hL (incCfg cfg vd) s k before act (blkBgaU u k) (middleMaskTree u k) t).res
        (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) ∧
      sps = List.ofFn (blockViewProof B hdom hsh hx0 W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
        ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k)))) := by
  intro u s
  obtain ⟨before,ws,frame,act,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hsrc,hframe,hencode,hbody,hvalue⟩ :=
    SolB1DSourceRun.accepted_middle_proofs hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha
      (rJ':=astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (tJ':=astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (rB':=fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB':=fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _)
      vd y cs l2Fix e he k
  exact ⟨before,ws,frame,act,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hsrc,hframe,hencode,hbody,
    hvalue.trans (block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs
