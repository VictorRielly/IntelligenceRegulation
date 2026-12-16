/-
Original middle-segment mask code at the existing public D2 specification.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DHostCode
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkL2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.HonestOpen (MTable)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.ProtocolClassify
open ZK60.HonestClassify (slotN)
open ZK60.HonestShieldU1 (shdU1_blk_hosted_spec blkU1_hosted_align blkU1TM)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DHostCode (host_words_spec hosted_spec_terms answerHosts)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns blkBgaU blkB0 blkDfU segP_segOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic)

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Theta R) (vd : ℕ)

/-- A block's challenge uses the same exact public slot base and schedule. -/
theorem middle_code_cs (u : ℕ → Dig) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    codeCs ((incCfg cfg vd).middle k) u (blkB0 k) t.val = ZkSD2Rd.segCs u (blkSeg k) t := by
  have hs := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd) k
  unfold ZkSD2Rd.segCs ZkSD2Rd.segSlotPos
  rw [segP_segOf,ZkSDSelT.segSlot0_blk]
  change challengeFp2Of (u (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 t.val +
      ((incCfg cfg vd).middle k).draws t.val + 1)) =
    challengeFp2Of (u (blkB0 k + slotsFixedLen cBlkP 0 t.val + cBlkP.draws t.val + 1))
  rw [slotsFixedLen_of_stgSame hs,hs.1]

/-- All main and extension sumcheck challenges agree at their original positions. -/
theorem middle_code_rhos (u : ℕ → Dig) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    codeRhos ((incCfg cfg vd).middle k) u (blkB0 k) t.val = ZkSD2Rd.segRhos u (blkSeg k) t := by
  have hs := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd) k
  unfold ZkSD2Rd.segRhos ZkSD2Rd.segSlotPos
  rw [segP_segOf,ZkSDSelT.segSlot0_blk]
  unfold codeRhos
  rw [slotsFixedLen_of_stgSame hs]
  exact SolB1DEpReads.slot_rhos_stgSame hs u _ _

/-- The installed middle slot kind in a one-sided normal form. -/
theorem middle_kind_nf (k : Fin blocks) : ((incCfg cfg vd).middle k).kind = shdP_slotKind := by
  rw [ZkSD2BlkF.jMid_eq,ZkSD2BlkV.jPkR_withV]
  exact shdU1_Pk0_kind _ _ _ _ _ _

/-- Every native hosted coefficient of an actual middle definition is canonical. -/
theorem middle_host_canon (u : ℕ → Dig) (k : Fin blocks)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (t : Fin (shdSegNS (blkSeg k))) : ∀ hk ∈ (blkDfU cfg vd u k t.val).hosted, hk.2.Canon := by
  have ht : t.val < 23 := by simpa only [segOf_ns] using t.isLt
  have hd := ZkSD2BlkH.blkDfU_spec cfg vd u k hdef t.val t.val ht le_rfl ht
  rw [ZkSD2BlkH.mid_define] at hd
  let P := dInstStatic cfg vd
  obtain ⟨Ly,Pb,hp⟩ := shdU1_Pk0_exists_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  rw [hp] at hd
  intro hk hm
  exact ((shdU1_blk_hosted_spec P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb t.val ht _ _ _ hd).2.2 hk hm).2.2.2

/-- All middle hosted words equal the existing D2 representatives, with
public coefficients read from the SAME answer-derived definitions. -/
theorem middle_hosted_spec (u : ℕ → Dig) (k : Fin blocks)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (t : Fin (shdSegNS (blkSeg k))) :
    (blkDfU cfg vd u k t.val).hosted = (ZkSD2Code.specDfs (blkSeg k) (answerHosts cfg u) t).hosted := by
  let P := dInstStatic cfg vd
  have hdefA : ∀ t' : Fin 23, ∃ hist dr, (shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).define
      t'.val hist dr = .ok (blkDfU cfg vd u k t'.val) := by
    intro t'
    have hd := ZkSD2BlkH.blkDfU_spec cfg vd u k hdef t'.val t'.val t'.isLt le_rfl t'.isLt
    rw [ZkSD2BlkH.mid_define] at hd
    exact ⟨_,_,hd⟩
  have hhc : ∀ (t' : Fin 23) (j : ℕ), (answerHosts cfg u).νBlk k t' j =
      (((blkDfU cfg vd u k t'.val).hosted.find? (fun p => p.1 == j)).map (fun p => p.2.toK shdP_U)).getD 0 := by
    intro t' j
    rw [ZkSD2BlkH.blkDfU_vd cfg vd u k t'.val]
    rfl
  apply host_words_spec
  · exact middle_host_canon cfg vd u k hdef t
  · exact (blkU1_hosted_align P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k (answerHosts cfg u)
      (fun t' => blkDfU cfg vd u k t'.val) hdefA hhc t).1

/-- Complete original middle code-functional terms at the EXISTING D2
specification: all main and hosted functionals, in their native order. -/
theorem middle_code_spec (u : ℕ → Dig) (k : Fin blocks)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j) :
    (maskCodeFs ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (blkB0 k) 23).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs (blkSeg k) (answerHosts cfg u) (ZkSD2Rd.segCs u (blkSeg k))
        (ZkSD2Rd.segRhos u (blkSeg k))).map Block.MaskFunctional.terms := by
  rw [maskCodeFs_terms,ZkSD2Code.specFs_terms]
  have hn := segOf_ns k
  have ht := hosted_spec_terms (blkSeg k) (answerHosts cfg u) ((incCfg cfg vd).middle k)
    (codeCs ((incCfg cfg vd).middle k) u (blkB0 k)) (codeRhos ((incCfg cfg vd).middle k) u (blkB0 k))
    (codeDfs ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (blkB0 k))
    (ZkSD2Rd.segCs u (blkSeg k)) (ZkSD2Rd.segRhos u (blkSeg k))
  rw [← hn]
  apply ht
  · intro t
    rw [middle_kind_nf]
    have ht' : t.val < 23 := by simpa only [segOf_ns] using t.isLt
    have hkind : shdP_slotKind t.val = ZkSD2Code.slotKindOf (ZK60.Exec.Slot.W16R2.kindOf t.val) := by
      have hh : ∀ t : Fin 23, shdP_slotKind t.val = ZkSD2Code.slotKindOf (ZK60.Exec.Slot.W16R2.kindOf t.val) := by decide
      exact hh ⟨t.val,ht'⟩
    rw [hkind]
    unfold shdSegKind
    rw [dite_eq_right (by simp [blkSeg]),dite_eq_right (by have := ZkSD2BlkF.blk_lt k; simp [blkSeg]; omega)]
    rfl
  · intro t
    exact ⟨ZkSD2BlkG.blkN_eq (dInstStatic cfg vd) k _ t,ZkSD2BlkG.blkD_eq (dInstStatic cfg vd) k t⟩
  · exact middle_code_cs cfg vd u k
  · exact middle_code_rhos cfg vd u k
  · intro t _
    exact middle_hosted_spec cfg vd u k hdef t

open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg)
open private jBlkBodyProg_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- The original middle body starts its slot accumulator empty. -/
def midBodyStart (before : WireRun.RunState Committed) (t : Tr) : SlotCursor :=
  ⟨[],{},[],t,before.owner.pairs,before.joint.census⟩

/-- The original slot-loop result, with no alternative execution model. -/
noncomputable def midBodySlots {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Option (List SlotProof × SlotCursor) × Tr :=
  (ownedSlotsFixedProg L hL (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
    ((LeafRuleRun.algorithmsR LeafRuleExec.lrV2 C shdP_U shdP_hbij).blockSlot s k)
    before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 active 0 (midBodyStart before t)).res H u base

/-- The cursor used by the original body's mask opening, on either branch. -/
def midBodyCursor (before : WireRun.RunState Committed) (r : Option (List SlotProof × SlotCursor) × Tr) : SlotCursor :=
  match r.1 with | some (_,cur) => cur | none => midBodyStart before r.2

/-- Exact original body decomposition. All large computations remain named. -/
theorem mid_body_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let rs := midBodySlots hL C s k before active bga t H u base
    let cur := midBodyCursor before rs
    let rm := (zkBMaskFixedProg L hL JTrTag.stage.key shdP_U shdP_hbij
      (rs.1.isSome && decide ((cur.acc.fs ++ cur.acc.hostFs).length = (C.middle k).nFunctionals))
      (s.middle k).mask 23 tree (cur.acc.fs ++ cur.acc.hostFs) cur.tr).res H u (base + 1258)
    (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (rs.1,rm.1,rm.2) := by
  intro rs cur rm
  exact jBlkBodyProg_res_eq hL C hStg s k before active bga tree t H u base rs rfl cur rfl rm rfl

/-- Successful original body execution supplies the actual original slot loop
and every original mask-functional term; no hfs premise is requested. -/
theorem mid_body_terms {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    (midBodySlots hL C s k before active bga t H u base).1 = some (sps,cur) ∧
      (cur.acc.fs ++ cur.acc.hostFs).map Block.MaskFunctional.terms =
        (maskCodeFs (C.middle k) (fun _ => (C.middle k).endpointLogN) u bga.1 bga.2.1 bga.2.2 base 23).map Block.MaskFunctional.terms := by
  have hd := mid_body_res hL C hStg s k before active bga tree t H u base
  have hs : (midBodySlots hL C s k before active bga t H u base).1 = some (sps,cur) :=
    congrArg (fun q : Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr => q.1) (hd.symm.trans hb)
  refine ⟨hs,?_⟩
  exact original_mask_terms hL (C.middle k) (fun _ => (C.middle k).endpointLogN) _ _ _ _
    bga.1 bga.2.1 bga.2.2 H u base 23 active (midBodyStart before t) sps cur rfl rfl hs

/-- Functional counts are determined by slot kinds, not private values. -/
theorem mid_terms_count (P : BlockParams) (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef) :
    ∀ is : List ℕ, (is.flatMap (mainTerms P c rho)).length + (is.filterMap (maskHostTerms P c df)).length =
      (is.map (fun j => match P.kind j with | .priv => 1 | _ => 2)).sum
  | [] => rfl
  | j :: js => by
    have ih := mid_terms_count P c rho df js
    cases hk : P.kind j <;>
      simp only [List.flatMap_cons,List.filterMap_cons,mainTerms,maskHostTerms,hk,List.length_append,
        List.length_cons,List.length_nil,List.map_cons,List.sum_cons] at * <;> omega

/-- The explicit native middle code has exactly 34 functionals. -/
theorem middle_code_count (u : ℕ → Dig) (k : Fin blocks) :
    (maskCodeFs ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (blkB0 k) 23).length = 34 := by
  unfold maskCodeFs maskPrefixData
  rw [List.length_map,List.length_append,mid_terms_count]
  rw [middle_kind_nf]
  decide

/-- J's actual middle parameters require the same 34 functionals. -/
theorem middle_nfunctionals (k : Fin blocks) : ((incCfg cfg vd).middle k).nFunctionals = 34 := by
  rw [ZkSD2BlkF.jMid_eq,ZkSD2BlkV.jPkR_withV]
  let P := dInstStatic cfg vd
  obtain ⟨Ly,Pb,hp⟩ := shdU1_Pk0_exists_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  change (shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).nFunctionals = 34
  rw [hp]
  rfl

/-- Original middle-body success supplies D2's exact full code terms,
including every hosted coefficient, with define success discharged internally. -/
theorem middle_body_spec {L : ℕ} (hL : 2 ^ 20 ≤ L) (u : ℕ → Dig) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before active (blkBgaU u k) tree t).res H u (blkB0 k) =
      (some (sps,cur),mo,tr)) :
    (cur.acc.fs ++ cur.acc.hostFs).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs (blkSeg k) (answerHosts cfg u) (ZkSD2Rd.segCs u (blkSeg k))
        (ZkSD2Rd.segRhos u (blkSeg k))).map Block.MaskFunctional.terms ∧
      (cur.acc.fs ++ cur.acc.hostFs).length = ((incCfg cfg vd).middle k).nFunctionals := by
  obtain ⟨hs,ht⟩ := mid_body_terms hL (incCfg cfg vd) (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd))
    s k before active (blkBgaU u k) tree t H u (blkB0 k) sps cur mo tr hb
  have hd := ZkSD2Def.ownedSlots_def hL ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN)
    (ZK60.J.Blk.selected k.val) _ _ (.block k.val) (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 H u
    23 active 0 (midBodyStart before t) (blkB0 k) hs
  refine ⟨ht.trans (middle_code_spec cfg vd u k hd),?_⟩
  have hlen := congrArg List.length ht
  simp only [List.length_map] at hlen
  exact hlen.trans ((middle_code_count cfg vd u k).trans (middle_nfunctionals cfg vd k).symm)

/-- The original middle mask branch is enabled by its OWN successful loop's
functional count. The complete mask wire is evaluated directly. -/
theorem middle_body_mask_value {L : ℕ} (hL : 2 ^ 20 ≤ L) (u : ℕ → Dig) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before active (blkBgaU u k) tree t).res H u (blkB0 k) =
      (some (sps,cur),mo,tr)) :
    mo = SolB1DMProof.maskValue shdP_U shdP_hbij true (s.middle k).mask 23 tree
      (cur.acc.fs ++ cur.acc.hostFs) u (blkB0 k + 1258) := by
  have he := mid_body_res hL (incCfg cfg vd) (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd))
    s k before active (blkBgaU u k) tree t H u (blkB0 k)
  have hs := (mid_body_terms hL (incCfg cfg vd) (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd))
    s k before active (blkBgaU u k) tree t H u (blkB0 k) sps cur mo tr hb).1
  have hcur : midBodyCursor before (midBodySlots hL (incCfg cfg vd) s k before active (blkBgaU u k) t H u (blkB0 k)) = cur := by
    unfold midBodyCursor
    rw [hs]
  have hn := (middle_body_spec cfg vd hL u s k before active tree t H sps cur mo tr hb).2
  dsimp only at he
  rw [hs,hcur] at he
  simp only [Option.isSome_some,Bool.true_and,hn,decide_true] at he
  rw [SolB1DMProof.mask_programme_res] at he
  exact (congrArg (fun q : Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr => q.2.1) (he.symm.trans hb)).symm

/-- Reindexing the SAME native mask-table constructor along a slot-count
equality leaves the full table and salt function unchanged. -/
theorem mid_table_index_cast {n m : ℕ} (h : n = m) (a : Fin n → Fin 512 → Fp2)
    (br bi ur ui : Fin 1024 → GF) (salts : ℕ → Dig) :
    mkMTable m (fun t => a (Fin.cast h.symm t)) br bi ur ui salts = mkMTable n a br bi ur ui salts := by
  subst h
  rfl

open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstallCompleteDraws jInstallCompleteDraws_block)
open private fromAdmissible_middle_mask_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Every ACTUAL salted v2 middle mask table is exactly the native Level-2
table at its own coins, including its original salt function. -/
theorem sample_middle_native (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    ((ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)).middle k).mask =
      SolB1DMProof.nativeMTable (blkSeg k) (cs.1.2 (blkSeg k)) := by
  rw [fromAdmissible_middle_mask_eq]
  change blkU1TM ((jInstallCompleteDraws (jInstallTowerSalts d cs.2) cs.1).block k) = _
  rw [jInstallCompleteDraws_block]
  change mkMTable 23 (fun t => packSegMA (blkSeg k) (cs.1.2 (blkSeg k)) ⟨t.val,by simpa only [segOf_ns] using t.isLt⟩)
    ((cs.1.2 (blkSeg k)).1.2.2.1 true) ((cs.1.2 (blkSeg k)).1.2.2.1 false)
    ((cs.1.2 (blkSeg k)).1.2.2.2 true) ((cs.1.2 (blkSeg k)).1.2.2.2 false) (extSalt (cs.1.2 (blkSeg k)).2) = _
  exact mid_table_index_cast (segOf_ns k) _ _ _ _ _ _

/-- D2's middle mask base is the original body's mask-opener position. -/
theorem middle_mask_base (k : Fin blocks) : ZkSD2Rd.segMaskBase (blkSeg k) = blkB0 k + 1258 := by
  have hk0 : (blkSeg k).val ≠ 0 := by simp [blkSeg]
  have hk27 : (blkSeg k).val ≠ 27 := by have := ZkSD2BlkF.blk_lt k; simp [blkSeg]; omega
  unfold ZkSD2Rd.segMaskBase
  rw [dite_eq_right hk0,dite_eq_right hk27]
  have he : ZkSD2Rd.segBlk (blkSeg k) hk0 hk27 = k := Fin.ext (by simp [ZkSD2Rd.segBlk,blkSeg])
  rw [he]
  rfl

open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProgGen jBlkFixedProg jBlkAssemble jBlkCommitAMProg jBlkDrawHProg
  jBlkCommitAMLen jBlkDrawHLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeBlockJPure)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga blkSlotBase jBlkDrawHProg_res_bga)
open private jBlkFixedProgGen_res_eq jBlkEndProg_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- A successful original assembler encoded the SAME mask opening in its
actual frame; there is no decoded-frame or replacement-wire assumption. -/
theorem mid_assemble_encoded (C : NativeConfig) (k : Fin blocks) (active : Bool)
    (before : WireRun.RunState Committed) (ws et ar hr mr : Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tow : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jBlkAssemble C k active before ws et ar hr mr (some (sps,cur)) mo tow tr).1 = some p) :
    encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et = .ok p.2.1 := by
  unfold jBlkAssemble at h
  dsimp only at h
  split_ifs at h
  cases he : encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et with
  | error e => rw [he] at h; cases h
  | ok f =>
    rw [he] at h
    dsimp only at h
    have hf := congrArg (fun q : WireRun.RunState Committed × Frame × Dig => q.2.1) (Option.some.inj h)
    exact congrArg Except.ok hf

open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (commitTowerTreeFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (commitTableFixedProg_res)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open private commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- The mask-tree cache is the original public answer cache, independent
of all private source words and incoming transcript values. -/
theorem mid_commit_mtree {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base).2.2 =
      levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA) := by
  unfold jBlkCommitAMProg
  rw [PProg.res_andThen H u _ _ 2 base (trAbsOpsFixedProg_ptLen L hL .stage before.transcript _ _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tidA) (base + 2)
    (commitTowerTreeFixedProg_ptLen L hL cs tidA _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tidM) (base + 2 + treePtLen tidA)
    (commitTableFixedProg_ptLen L hL cs tidM _)]
  dsimp only [PProg.res]
  rw [commitTableFixedProg_res]

/-- An original tree-depth cast preserves the public cache verbatim. -/
theorem mid_levels_cast {n m : ℕ} (h : n = m) (u : ℕ → Dig) (base : ℕ) :
    cast (congrArg MerkleLevels h) (levelsOfV u n base) = levelsOfV u m base := by
  subst h
  rfl

/-- Accepted original block execution contains a successful original body,
and its emitted mask is in the actual encoded frame. -/
theorem mid_gen_body_cut {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    ∃ (act : Bool) (t : Tr) (sps : List SlotProof) (cur : SlotCursor)
      (mo : Block.MaskOpening) (tr : Tr) (ar hr mr : Dig) (tow : List UInt8) (et : Dig),
      (jBlkBodyProg L hL C s k before act (blkBga tidA tidM u base)
        (levelsOfV u 12 (base + 2 + treePtLen tidA)) t).res H u (blkSlotBase tidA tidM tidH base) =
        (some (sps,cur),mo,tr) ∧
      encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et = .ok p.2.1 := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  have htree0 : rAM.2.2 = levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA) := by
    rw [← hrAM]
    exact mid_commit_mtree hL cs tidA tidM C s k before H u base
  have htree := (congrArg (cast (congrArg MerkleLevels hdM)) htree0).trans (mid_levels_cast hdM u _)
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
  · have henc := mid_assemble_encoded C k _ before ws _ _ _ _ sps cur mo _ _ p h
    refine ⟨act,rH.2.2,sps,cur,mo,tr,_,_,_,_,_,?_,henc⟩
    rw [← hbga,← htree]
    exact hrB

open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkChainFixedProg jBlkLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (jBlkFixedProg_ptLen_resIndepH jBlkChainFixedProg_ptLen_resIndepH)

/-- Every original accepted chain frame is the exact corresponding block's
emitted frame, at its own original fixed-answer position. -/
theorem mid_chain_frame {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (H : QB Lq → Dig) (u : ℕ → Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (prevTag : Dig)
      (b : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      ((jBlkChainFixedProg Lq hL20 cs C bad s start m hb active before prevTag).res H u b).1 = some p →
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m → ∃ (act : Bool) (bf : WireRun.RunState Committed)
        (ws : Dig) (q : WireRun.RunState Committed × Frame × Dig),
        ((jBlkFixedProg Lq hL20 cs C bad s k act bf ws).res H u (b + jBlkLen * (k.val - start))).1 = some q ∧ p.2.1[k.val - start]? = some q.2.1 := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ k hlo hhi; omega
  | succ m ih =>
    intro start hb active before prevTag b p h k hlo hhi
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen b
      (jBlkFixedProg_ptLen_resIndepH hL20 cs C hStg bad s ⟨start, by omega⟩ active before prevTag).1] at h
    generalize hr : (jBlkFixedProg Lq hL20 cs C bad s ⟨start, by omega⟩ active before prevTag).res H u b = r at h
    rcases r with ⟨_ | ⟨st', f, e⟩, t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (b + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) false _ prevTag).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (b + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true st' e).res H u
        (b + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'', fs, e''⟩, t'⟩
      · cases h
      · have hf : p.2.1 = f :: fs :=
          (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.2.1) (Option.some.inj h)).symm
        by_cases hk0 : k.val = start
        · have hk : k = ⟨start, by omega⟩ := Fin.ext hk0
          refine ⟨active, before, prevTag, (st', f, e), ?_, ?_⟩
          · rw [hk0, Nat.sub_self, Nat.mul_zero, Nat.add_zero, hk, hr]
          · rw [hf,hk0,Nat.sub_self]
            rfl
        · obtain ⟨act, bf, ws, q, hq, hframe⟩ := ih (start + 1) (by omega) true st' e (b + jBlkLen) (st'', fs, e'')
            (by rw [hrest]) k (by omega) (by omega)
          refine ⟨act, bf, ws, q, ?_, ?_⟩
          · rw [show b + jBlkLen * (k.val - start) = b + jBlkLen + jBlkLen * (k.val - (start + 1)) by
              rw [show k.val - start = (k.val - (start + 1)) + 1 by omega, Nat.mul_succ]; omega]
            exact hq
          · rw [hf,show k.val - start = (k.val - (start + 1)) + 1 by omega]
            exact hframe

open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)

variable {L : ℕ} (hL : 2 ^ 20 ≤ L) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
  (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin Schedule.jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)

/-- The whole public M record of any original successful middle body equals
D2's EXISTING P. All native functional/host/position premises are internal. -/
theorem middle_body_public (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (tree : MerkleLevels 12) (t : Tr) (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before active (blkBgaU (extend v) k) tree t).res
      (fun _ => zeroDig) (extend v) (blkB0 k) = (some (sps,cur),mo,tr)) :
    SolB1DMProof.maskPub256 (blkSeg k) (cur.acc.fs ++ cur.acc.hostFs) (extend v) (blkB0 k + 1258) =
      (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha (blkSeg k) (answerHosts cfg (extend v))).P := by
  have ht := (middle_body_spec cfg vd hL (extend v) s k before active tree t (fun _ => zeroDig) sps cur mo tr hb).1
  have hm := ZkSD2Fun.mPub256_congr_terms (blkSeg k) _ _ (code_termsK_congr _ _ ht)
    (ZkSD2Rd.segTheta (extend v) (blkSeg k)) (ZkSD2Rd.segRs (extend v) (blkSeg k)) (ZkSD2Rd.segIdx (extend v) (blkSeg k))
  have hp := mask_public_segment (blkSeg k) (cur.acc.fs ++ cur.acc.hostFs) (extend v)
  rw [middle_mask_base] at hp
  exact hp.trans hm

/-- The COMPLETE middle M auxiliary view is the existing D2 view, at the
original Level-2 mask coins and every original ordered query coordinate. -/
theorem middle_body_nativeView (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (tree : MerkleLevels 12) (t : Tr) (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before active (blkBgaU (extend v) k) tree t).res
      (fun _ => zeroDig) (extend v) (blkB0 k) = (some (sps,cur),mo,tr))
    (c : SegL2Coins GF shdP_K (shdP_L2Spec (blkSeg k))) :
    SolB1DMProof.nativeMaskView (blkSeg k) c (cur.acc.fs ++ cur.acc.hostFs) (extend v) (blkB0 k + 1258) =
      Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha
        (blkSeg k) (answerHosts cfg (extend v))).P (by norm_num) (segMaskW (blkSeg k) c.1.1) c.1.2 := by
  have hp := middle_body_public cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha s k before active tree t sps cur mo tr hb
  exact congrArg (fun P : Hiding.MOpenPub GF 512 (shdSegNS (blkSeg k)) 256 256 =>
    Hiding.mOpenView (7 : GF) P (by norm_num) (segMaskW (blkSeg k) c.1.1) c.1.2) hp

/-- The original successful body emits the full D2 middle mask opening
at its own ACTUAL sample, coins, tree and cursor. No table/view premise. -/
theorem middle_body_nativeOpening (y : ShieldProtocolBridge.AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool) (tree : MerkleLevels 12) (t : Tr)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hb : let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
      (jBlkBodyProg L hL (incCfg cfg vd) s k before active (blkBgaU (extend v) k) tree t).res
        (fun _ => zeroDig) (extend v) (blkB0 k) = (some (sps,cur),mo,tr)) :
    let c := cs.1.2 (blkSeg k)
    mo = SolB1DMProof.openMask256 (shdSegNS (blkSeg k)) (ZkSD2Rd.segIdx (extend v) (blkSeg k)) tree
      (Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha
        (blkSeg k) (answerHosts cfg (extend v))).P (by norm_num) (segMaskW (blkSeg k) c.1.1) c.1.2) c.2 := by
  intro c
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  have hm := middle_body_mask_value cfg vd hL (extend v) s k before active tree t (fun _ => zeroDig) sps cur mo tr hb
  let P := dInstStatic cfg (B1RunProg.verdictOf (SolB1DGlobalParts.asAdm y))
  have hs : (s.middle k).mask = SolB1DMProof.nativeMTable (blkSeg k) c :=
    sample_middle_native P (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW) (cfg.hStmt₀.symm ▸ hIn)
      (cfg.hStmt₀.symm ▸ hOut) y.val (cfg.hStmt₀.symm ▸ B1RunProg.hvOf (SolB1DGlobalParts.asAdm y)) dBase cs k
  have he := congrArg (fun M : MTable => SolB1DMProof.maskValue shdP_U shdP_hbij true M 23 tree
    (cur.acc.fs ++ cur.acc.hostFs) (extend v) (blkB0 k + 1258)) hs
  have hsize := congrArg (fun n => SolB1DMProof.maskValue shdP_U shdP_hbij true (SolB1DMProof.nativeMTable (blkSeg k) c)
    n tree (cur.acc.fs ++ cur.acc.hostFs) (extend v) (blkB0 k + 1258)) (segOf_ns k).symm
  have hn := hsize.trans (SolB1DMProof.maskValue_native (blkSeg k) c (cur.acc.fs ++ cur.acc.hostFs) (extend v) (blkB0 k + 1258) tree)
  have hv := middle_body_nativeView cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha s k before active tree t sps cur mo tr hb c
  have hi := mask_indices_segment (extend v) (blkSeg k)
  rw [middle_mask_base] at hi
  have hh := hm.trans (he.trans hn)
  rw [hv,hi] at hh
  exact hh

/-- The original middle mask cache, read only from the public answers. -/
noncomputable def middleMaskTree (u : ℕ → Dig) (k : Fin blocks) : MerkleLevels 12 :=
  levelsOfV u 12 (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val + 2 + treePtLen (.inr (.blkA k)))

/-- Every actual accepted whole-run middle frame contains its existing-D2
mask opening, at the original sample, coins and fixed public cache.
The original body success and frame position are DERIVED internally. -/
theorem accepted_middle_opening (y : ShieldProtocolBridge.AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)
    (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) (k : Fin blocks) :
    let c := cs.1.2 (blkSeg k)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
    ∃ (before : WireRun.RunState Committed) (ws : Dig) (frame : Frame) (act : Bool) (t : Tr)
      (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
      (ar hr mr : Dig) (tow : List UInt8) (et : Dig),
      e.stages.block.2.1[k.val]? = some frame ∧
      encodeBlockJPure ((incCfg cfg vd).middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et = .ok frame ∧
      (jBlkBodyProg L hL (incCfg cfg vd) s k before act (blkBgaU (extend v) k)
        (middleMaskTree (extend v) k) t).res (fun _ => zeroDig) (extend v) (blkB0 k) = (some (sps,cur),mo,tr) ∧
      mo = SolB1DMProof.openMask256 (shdSegNS (blkSeg k)) (ZkSD2Rd.segIdx (extend v) (blkSeg k))
        (middleMaskTree (extend v) k)
        (Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha
          (blkSeg k) (answerHosts cfg (extend v))).P (by norm_num) (segMaskW (blkSeg k) c.1.1) c.1.2) c.2 := by
  intro c s
  have hc := he.1.2.1
  rw [SolB1DGlobalParts.verdict_asAdm y] at hc
  obtain ⟨aBlock,before,ws,q,hq,hframe⟩ := mid_chain_frame hL cs (incCfg cfg vd)
    (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)) (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s
    (fun _ => zeroDig) (extend v) blocks 0 (by decide) true e.stages.input.1 e.stages.input.2.2
    B1RunProg.jBlkBase e.stages.block hc k (Nat.zero_le _) k.isLt
  simp only [Nat.sub_zero] at hq hframe
  obtain ⟨aBody,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hbody,hencode⟩ :=
    mid_gen_body_cut hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl
      (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
      (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)) s k aBlock before ws
      (fun _ => zeroDig) (extend v) (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val) q hq
  have hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before aBody (blkBgaU (extend v) k)
      (middleMaskTree (extend v) k) t).res (fun _ => zeroDig) (extend v) (blkB0 k) = (some (sps,cur),mo,tr) := hbody
  exact ⟨before,ws,q.2.1,aBody,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hframe,hencode,hb,
    middle_body_nativeOpening cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y cs k before aBody
      (middleMaskTree (extend v) k) t sps cur mo tr hb⟩

/-- Middle slot geometry for the public functional-count fixture. -/
def midCodeNVP : BlockParams := ZkSD2Code.specBP (blkSeg ⟨0,by decide⟩)

/-- The actual middle kind schedule contributes exactly 34 functionals. -/
theorem mid_code_nv_count (u : ℕ → Dig) :
    (maskCodeFs midCodeNVP (fun _ => 14) u Fp2.one Fp2.one Fp2.one 0 23).length = 34 := by
  unfold maskCodeFs maskPrefixData
  rw [List.length_map,List.length_append,mid_terms_count]
  decide

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 23
  honestAccepts n := ∀ u : ℕ → Dig, (maskCodeFs midCodeNVP (fun _ => 14) u Fp2.one Fp2.one Fp2.one 0 n).length = 34

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(23 : ℕ),rfl,mid_code_nv_count⟩

/-- A 22-slot prefix is missing the final standalone slot's two functionals. -/
theorem nonVacuity_discriminates (u : ℕ → Dig) :
    (maskCodeFs midCodeNVP (fun _ => 14) u Fp2.one Fp2.one Fp2.one 0 22).length ≠ 34 := by
  unfold maskCodeFs maskPrefixData
  rw [List.length_map,List.length_append,mid_terms_count]
  decide

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode
