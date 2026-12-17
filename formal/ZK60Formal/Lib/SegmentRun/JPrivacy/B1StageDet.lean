/-
Route (b1), D110: block wire injectivity (`encodeBlockJPure_inj`), exact 194-tree leaf-offset map
(`jTreeBase`, `jRunSchedJ_leaf_at`, `jRunSchedJ_eq_leaf_iff`), and stage-by-stage accepting `ptAt`
determinism for `jIncFixedProg`, `jBlkFixedProg`, `jBlkChainFixedProg`, and `jOutcFixedProg`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerDet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageDet

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding posTagKeyed_res trChallengeFp2Keyed_res trChallengeFp2VecKeyed_res trSqueezeVecKeyed_res trAbsorbVecsFixed_res scProveFixedProg_ptLen slotProveFixedProg_ptLen trAbsorbVecsFixed_ptLen zkBMaskFixedProg_ptLen openingAuditFixedProg_ptLen
open ZK60.Circuit (GF gP)
open ZK60.HonestOpen (Table MTable mTab mCol)
open ZK60.B6b.TowerExec (Shp FirstGeo JointGeo SiteJ Role jointWireLen)
open ZK60.J (blocks sites Lane Stage segments)
open ZK60.J.Blk (JFrame jValidates jLimit runHeader laterV2 jMagic)
open ZK60.J.Run (jTake labJStmt labJRoot jIncSel jOutcSel)
open ZK60.ProtocolClassify (StgSame ClsHdrW ClsStmt abLabShape shdP_U shdP_hbij)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData physicalRows encodeCoeffRow sourceRowsOk sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.InWire (jInStageGeom jInWireGeomOk)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutStageGeom jOutWireGeomOk jOutColumnsLimit shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (ebPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn
  (ptLen_of_sliceSpecJ jHdrFixedProg_ptLen jBlkChainFixedProg_ptLen_resIndepH
   jOutcFixedProg_ptLen_resIndepH blockTowerFixedProg_ptLen_resIndepH
   jointTowerFixedProg_ptLen_resIndepH shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame
   shieldConfigR_outc_stgSame dSampleS_salts_exact)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity encFp2s_length
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1WireDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerDet hiding nonVacuitySpec nonVacuity

open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private commitTableFixedProg_ptLen jBindOpsFixedProg_ptLen jBindOpsFixedProg_res
  jIncBindProg_ptLen jIncAMHeadProg_ptLen jIncSlotsProg_ptLen
  jBlkCommitAMProg_ptLen jBlkDrawHProg_ptLen jBlkBodyProg_ptLen
  jOutcHeadProg_ptLen jOutcSlotsProg_ptLen
  InStageGeomFacts inStageGeom_facts BlkGeomFacts blkGeom_facts OutStageGeomFacts outStageGeom_facts
  slotProofShape_zip_of_idx ownedSlotsFixedProg_res_shape_elog
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. Block Wire Injectivity (`encodeBlockJPure_inj`) and Static Salt Exactness -/

section BlockWireInj

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Decompose `packMaskPure g m = .ok bs` into `(clear, compact)` matching `packCandidate`. -/
private theorem packMaskPure_ok_decomp (g : Geom) (extent : ℕ)
    (hlim : retainedMaskExtent g = .ok extent)
    {m : Block.MaskOpening} {bs : List UInt8} (h : packMaskPure g m = .ok bs) :
    ∃ c : List UInt8, c.length < 2 ^ 32 ∧
      packCandidate (maskColumns g) (m.columns.flatMap encColumn) = .ok c ∧
      bs = (encFp2s m.q ++ encFp2s m.prox) ++ leBytes 4 c.length ++ c := by
  unfold packMaskPure at h
  rw [hlim] at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split_ifs at h with hne
  cases hpk : packCandidate (maskColumns g) (m.columns.flatMap encColumn) with
  | error e => rw [hpk] at h; cases h
  | ok c =>
    rw [hpk] at h; dsimp only at h
    split_ifs at h with hsz
    exact ⟨c, by omega, rfl, (Except.ok.inj h).symm⟩

/-- **Full injectivity of `encodeBlockJPure`** on well-shaped interior-block frames at identical
opened mask positions: recovers `aRoot`, `hRoot`, `maskRoot`, `slots`, `maskOpen` (`q`, `prox`,
opened `(col, salt)`), and exact `tower` bytes! -/
theorem encodeBlockJPure_inj (g : Geom) (k : Fin blocks) (extent : ℕ)
    (hgt : g.slots.length = g.terms.length)
    (hlim : retainedMaskExtent g = .ok extent) (_hdom : g.maskDom = 2 ^ g.maskPath)
    {b₁ b₂ s₁ s₂ e₁ e₂ : Dig} {f₁ f₂ : JFrame} {pos : List ℕ} {bs : List UInt8}
    (hsl₁ : f₁.slots.length = g.slots.length) (hsl₂ : f₂.slots.length = g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < f₁.slots.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) f₁.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < f₂.slots.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) f₂.slots[j])
    (hm₁ : MaskOpenShape g f₁.maskOpen pos) (hm₂ : MaskOpenShape g f₂.maskOpen pos)
    (hcon₁ : ∀ a ∈ f₁.maskOpen.columns, ∀ b ∈ f₁.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hcon₂ : ∀ a ∈ f₂.maskOpen.columns, ∀ b ∈ f₂.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (he₁ : encodeBlockJPure g true k f₁ b₁ s₁ e₁ = .ok bs)
    (he₂ : encodeBlockJPure g true k f₂ b₂ s₂ e₂ = .ok bs) :
    f₁.aRoot = f₂.aRoot ∧
    f₁.hRoot = f₂.hRoot ∧
    f₁.maskRoot = f₂.maskRoot ∧
    f₁.slots = f₂.slots ∧
    (f₁.maskOpen.q = f₂.maskOpen.q ∧ f₁.maskOpen.prox = f₂.maskOpen.prox ∧
      ∀ a ∈ f₁.maskOpen.columns, ∀ b ∈ f₂.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    f₁.tower = f₂.tower := by
  unfold encodeBlockJPure ebPost at he₁ he₂
  simp only [Bind.bind, Except.bind, hgt, ne_eq, not_true_eq_false] at he₁ he₂
  cases hjl : jLimit g blocks (k.val + 1) true blockTowerCap with
  | error _ => rw [hjl] at he₁; cases he₁
  | ok lim =>
    rw [hjl] at he₁ he₂; dsimp only at he₁ he₂
    split_ifs at he₁ with hv₁
    split_ifs at he₂ with hv₂
    have htLe₁ : f₁.tower.length ≤ blockTowerCap := by
      have hv : jValidates g blockTowerCap f₁ = true := by
        cases h : jValidates g blockTowerCap f₁ <;> simp_all
      unfold jValidates at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
    have htLe₂ : f₂.tower.length ≤ blockTowerCap := by
      have hv : jValidates g blockTowerCap f₂ = true := by
        cases h : jValidates g blockTowerCap f₂ <;> simp_all
      unfold jValidates at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
    have htLt₁ : f₁.tower.length < 2 ^ 32 := lt_of_le_of_lt htLe₁ (by decide)
    have htLt₂ : f₂.tower.length < 2 ^ 32 := lt_of_le_of_lt htLe₂ (by decide)
    cases hpm₁ : packMaskPure g f₁.maskOpen with
    | error _ => rw [hpm₁] at he₁; cases he₁
    | ok m₁ =>
      rw [hpm₁] at he₁; dsimp only at he₁
      cases hpm₂ : packMaskPure g f₂.maskOpen with
      | error _ => rw [hpm₂] at he₂; cases he₂
      | ok m₂ =>
        rw [hpm₂] at he₂; dsimp only at he₂
        split_ifs at he₁ with hlim₁
        split_ifs at he₂ with hlim₂
        have hEq := (Except.ok.inj he₁).trans (Except.ok.inj he₂).symm
        obtain ⟨c₁, hcLt₁, hpk₁, hm1Eq⟩ := packMaskPure_ok_decomp g extent hlim hpm₁
        obtain ⟨c₂, hcLt₂, hpk₂, hm2Eq⟩ := packMaskPure_ok_decomp g extent hlim hpm₂
        rw [hm1Eq, hm2Eq] at hEq
        simp only [List.append_assoc] at hEq
        have h1 := List.append_cancel_left hEq
        obtain ⟨_, h2⟩ := List.append_inj h1 (by rw [b₁.toList_length, b₂.toList_length])
        have h3 := List.append_cancel_left (List.append_cancel_left h2)
        obtain ⟨_, h4⟩ := List.append_inj h3 (by rw [s₁.toList_length, s₂.toList_length])
        obtain ⟨hAR, h5⟩ := List.append_inj h4 (by rw [f₁.aRoot.toList_length, f₂.aRoot.toList_length])
        obtain ⟨hHR, h6⟩ := List.append_inj h5 (by rw [f₁.hRoot.toList_length, f₂.hRoot.toList_length])
        obtain ⟨hMR, h7⟩ := List.append_inj h6 (by rw [f₁.maskRoot.toList_length, f₂.maskRoot.toList_length])
        have hslLenEq : (f₁.slots.flatMap encSlot).length = (f₂.slots.flatMap encSlot).length := by
          rw [flatMap_encSlot_length (g.slots.zip g.terms) f₁.slots (by simp [hsl₁, hgt]) hsh₁,
            flatMap_encSlot_length (g.slots.zip g.terms) f₂.slots (by simp [hsl₂, hgt]) hsh₂]
        obtain ⟨hSlB, h8⟩ := List.append_inj h7 hslLenEq
        have hSlotsEq : f₁.slots = f₂.slots := by
          have hzipL : (g.slots.zip g.terms).length = g.slots.length := by simp [hgt]
          refine encSlots_inj (g.slots.zip g.terms) (hsl₁.trans hzipL.symm) (hsl₂.trans hzipL.symm) ?_ ?_ hSlB
          · intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hj2 : j < f₁.slots.length := by simp at hj; omega
            simpa [List.getElem_zip, SlotProofShape] using hsh₁ j hj2
          · intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hj2 : j < f₂.slots.length := by simp at hj; omega
            simpa [List.getElem_zip, SlotProofShape] using hsh₂ j hj2
        have hclr1 : (encFp2s f₁.maskOpen.q ++ encFp2s f₁.maskOpen.prox).length = 2 * g.maskVec * 16 := by
          rw [List.length_append, encFp2s_length, encFp2s_length, hm₁.1, hm₁.2.1]; ring
        have hclr2 : (encFp2s f₂.maskOpen.q ++ encFp2s f₂.maskOpen.prox).length = 2 * g.maskVec * 16 := by
          rw [List.length_append, encFp2s_length, encFp2s_length, hm₂.1, hm₂.2.1]; ring
        have h8' : (encFp2s f₁.maskOpen.q ++ encFp2s f₁.maskOpen.prox) ++
            (leBytes 4 c₁.length ++ (c₁ ++ (leBytes 4 f₁.tower.length ++ (f₁.tower ++ e₁.toList)))) =
            (encFp2s f₂.maskOpen.q ++ encFp2s f₂.maskOpen.prox) ++
            (leBytes 4 c₂.length ++ (c₂ ++ (leBytes 4 f₂.tower.length ++ (f₂.tower ++ e₂.toList)))) := by
          simpa only [List.append_assoc] using h8
        obtain ⟨hMClr, h9⟩ := List.append_inj h8' (hclr1.trans hclr2.symm)
        obtain ⟨hMq, hMp⟩ := encMask_clear_inj hm₁.1 hm₂.1 hm₁.2.1 hm₂.2.1 hMClr
        obtain ⟨hCLenB, h10⟩ := List.append_inj h9 (by rw [leBytes_length, leBytes_length])
        have hCLen : c₁.length = c₂.length := leBytes_inj 4 hcLt₁ hcLt₂ hCLenB
        obtain ⟨hCEq, h11⟩ := List.append_inj h10 hCLen
        obtain ⟨hTLenB, h12⟩ := List.append_inj h11 (by rw [leBytes_length, leBytes_length])
        have hTLen : f₁.tower.length = f₂.tower.length := leBytes_inj 4 htLt₁ htLt₂ hTLenB
        obtain ⟨hTowEq, _⟩ := List.append_inj h12 hTLen
        have hMCols := packCandidate_encColumns_inj (maskColumns g) extent hlim
          hm₁.2.2.1 hm₂.2.2.1
          (fun x hx => ⟨(hm₁.2.2.2.2 x hx).1, (hm₁.2.2.2.2 x hx).2.1, (hm₁.2.2.2.2 x hx).2.2.1⟩)
          (fun x hx => ⟨(hm₂.2.2.2.2 x hx).1, (hm₂.2.2.2.2 x hx).2.1, (hm₂.2.2.2.2 x hx).2.2.1⟩)
          (hm₁.2.2.2.1.trans hm₂.2.2.2.1.symm) hcon₁ hcon₂ hpk₁ (hCEq ▸ hpk₂)
        exact ⟨dig_toList_inj hAR, dig_toList_inj hHR, dig_toList_inj hMR, hSlotsEq,
          ⟨hMq, hMp, hMCols⟩, hTowEq⟩

/-- All 194 tree leaf-salt equalities for `dSampleStatic` (direct corollary of `dSampleS_salts_exact`). -/
theorem dSampleStatic_salts_exact {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
    (∀ i : Fin (2 ^ 11), s.token.salts i.val = jLeafSalt cs ⟨.inl .te, i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.input.a.salts i.val = jLeafSalt cs ⟨.inl .inA, i⟩) ∧
    (∀ i : Fin (2 ^ 12), s.input.m.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨0, by decide⟩), i⟩) ∧
    (∀ ch (i : Fin (2 ^ 14)), (s.input.h ch).salts i.val = jLeafSalt cs ⟨.inl .inH, i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 12)),
      (s.middle k).mask.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 21)), (s.middle k).aSalt i.val = jLeafSalt cs ⟨.inr (.blkA k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 21)), (s.middle k).hSalt i.val = jLeafSalt cs ⟨.inr (.blkH k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 18)), (s.middle k).tower.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW2 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 15)), (s.middle k).tower.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW3 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 16)), (s.middle k).tower.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW4 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 16)), (s.middle k).tower.base.salts i.val = jLeafSalt cs ⟨.inr (.blkBaseMask k), i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.output.a.salts i.val = jLeafSalt cs ⟨.inl .outA, i⟩) ∧
    (∀ i : Fin (2 ^ 12), s.output.m.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨27, by decide⟩), i⟩) ∧
    (∀ ch (i : Fin (2 ^ 14)), (s.output.h ch).salts i.val = jLeafSalt cs ⟨.inl .outH, i⟩) ∧
    (∀ i : Fin (2 ^ 20), s.joint.sourceSalt i.val = jLeafSalt cs ⟨.inr .jointSrc, i⟩) ∧
    (∀ i : Fin (2 ^ 18), s.joint.switch.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW2, i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.joint.switch.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW3, i⟩) ∧
    (∀ i : Fin (2 ^ 15), s.joint.switch.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW4, i⟩) ∧
    (∀ i : Fin (2 ^ 15), s.joint.switch.base.salts i.val = jLeafSalt cs ⟨.inr .jointBaseMask, i⟩) := by
  dsimp only
  rw [dSampleStatic_eq_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x (fun _ => zeroDig) cs]
  exact dSampleS_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) (fun _ => zeroDig) cs

end BlockWireInj

/-! ## 2. Exact 194-Tree Base Offsets (`jTreeBase`) and `jRunSchedJ` Leaf Characterization -/

section TreeSchedule

/-- Exact starting point index of every one of the 194 Merkle trees inside `jRunSchedJ`. -/
def jTreeBase : JTreeId → ℕ
  | .inl .te => jTeBase
  | .inr .jointSrc => jSrcBase
  | .inl .inA => jInBase + 4
  | .inl .inH => jInBase + 4 + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩))
  | .inl .outA => jOutBase
  | .inl .outH => jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩))
  | .inl (.segM s) =>
    if s.val = 0 then
      jInBase + 4 + treePtLen (.inl .inA)
    else if h : s.val ≤ blocks then
      let k : Fin blocks := ⟨s.val - 1, by unfold blocks at h ⊢; omega⟩
      jBlkBase + jBlkLen * k.val + 2 + treePtLen (.inr (.blkA k))
    else
      jOutBase + treePtLen (.inl .outA)
  | .inr (.blkA k) => jBlkBase + jBlkLen * k.val + 2
  | .inr (.blkH k) =>
    let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
    jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) tidM + 10
  | .inr (.blkW2 k) => jBlkBodyBase k + 1373 + blkTowerW2Off
  | .inr (.blkW3 k) =>
    jBlkBodyBase k + 1373 + blkTowerSuffixOff k + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩
  | .inr (.blkW4 k) =>
    jBlkBodyBase k + 1373 + blkTowerSuffixOff k +
      laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
      laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩
  | .inr (.blkBaseMask k) =>
    jBlkBodyBase k + 1373 + blkTowerSuffixOff k +
      laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
      laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k))
  | .inr .jointW2 => jOutOpenBase + 389 + jointTowerW2Off
  | .inr .jointW3 =>
    jOutOpenBase + 389 + jointTowerSuffixOff +
      laterRungTreeOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩
  | .inr .jointW4 =>
    jOutOpenBase + 389 + jointTowerSuffixOff +
      laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
      laterRungTreeOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩
  | .inr .jointBaseMask =>
    jOutOpenBase + 389 + jointTowerSuffixOff +
      laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
      laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4)

private theorem jMerkleSched_leaf_at (tid : JTreeId) (nk : Option Dig) (base : ℕ)
    (p : Fin (2 ^ jTreeDepth tid)) :
    jMerkleSched tid nk base (base + p.val) = .leaf ⟨tid, p⟩ := by
  unfold jMerkleSched
  dsimp only
  have hlt : base + p.val - base < 2 ^ jTreeDepth tid := by rw [Nat.add_sub_cancel_left]; exact p.isLt
  rw [dite_eq_left hlt]
  congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel_left base p.val)))

private theorem jBlkChainSchedJ_block_eq :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (base tip : ℕ)
      (k : Fin blocks), start ≤ k.val → k.val < start + count → ∀ (j : ℕ),
      base + jBlkLen * (k.val - start) ≤ j → j < base + jBlkLen * (k.val - start + 1) →
      ∃ tipK, jBlkChainSchedJ start count hbound base tip j =
        jBlkSchedJ k (base + jBlkLen * (k.val - start)) tipK j
  | 0, _, _, _, _, _, hk1, hk2, _, _, _ => by omega
  | m + 1, start, hbound, base, tip, k, hk1, hk2, j, hj1, hj2 => by
    unfold jBlkChainSchedJ spliceSchedJ
    by_cases hkeq : k.val = start
    · have hkfin : (⟨start, by omega⟩ : Fin blocks) = k := Fin.ext hkeq.symm
      simp only [hkeq, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one] at hj1 hj2 ⊢
      rw [ite_eq_left hj2, hkfin]
      exact ⟨tip, rfl⟩
    · have hge : base + jBlkLen ≤ j := by
        have : 1 ≤ k.val - start := by omega
        have : jBlkLen * 1 ≤ jBlkLen * (k.val - start) := Nat.mul_le_mul_left jBlkLen this
        omega
      rw [ite_eq_right (by omega : ¬ j < base + jBlkLen)]
      have ih := jBlkChainSchedJ_block_eq m (start + 1) (by omega) (base + jBlkLen) (base + jBlkLen - 3) k
        (by omega) (by omega) j
        (by have : k.val - start = (k.val - (start + 1)) + 1 := by omega
            rw [this, Nat.mul_succ] at hj1; omega)
        (by have : k.val - start + 1 = (k.val - (start + 1) + 1) + 1 := by omega
            rw [this, Nat.mul_succ] at hj2; omega)
      obtain ⟨tipK, hEq⟩ := ih
      refine ⟨tipK, ?_⟩
      rw [hEq]
      have hidx : base + jBlkLen + jBlkLen * (k.val - (start + 1)) = base + jBlkLen * (k.val - start) := by
        have : k.val - start = (k.val - (start + 1)) + 1 := by omega
        rw [this, Nat.mul_succ]; omega
      rw [hidx]

private theorem suffixSchedJ_w3_leaf (tk : JTrTag) (L : ZK60.B6b.TowerExec.LaterGeo)
    (tid3 tid4 tidM : JTreeId) (base tip : ℕ) (p : Fin (2 ^ jTreeDepth tid3)) :
    suffixSchedJ tk L tid3 tid4 tidM base tip (base + laterRungTreeOff ⟨L.w2, L.w3⟩ + p.val) = .leaf ⟨tid3, p⟩ := by
  have hp := p.isLt
  have htp : p.val < treePtLen tid3 := by unfold treePtLen; omega
  unfold suffixSchedJ spliceSchedJ
  have h1 : base + laterRungTreeOff ⟨L.w2, L.w3⟩ + p.val < base + laterRungLen ⟨L.w2, L.w3⟩ tid3 := by
    unfold laterRungLen laterRungTrLen laterRungTreeOff; omega
  rw [ite_eq_left h1, laterRungSchedJ_tree tk ⟨L.w2, L.w3⟩ tid3 base tip _ (by omega) (by omega)]
  exact jMerkleSched_leaf_at tid3 _ _ p

private theorem suffixSchedJ_w4_leaf (tk : JTrTag) (L : ZK60.B6b.TowerExec.LaterGeo)
    (tid3 tid4 tidM : JTreeId) (base tip : ℕ) (p : Fin (2 ^ jTreeDepth tid4)) :
    suffixSchedJ tk L tid3 tid4 tidM base tip
      (base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungTreeOff ⟨L.w3, L.w4⟩ + p.val) = .leaf ⟨tid4, p⟩ := by
  have hp := p.isLt
  have htp : p.val < treePtLen tid4 := by unfold treePtLen; omega
  unfold suffixSchedJ spliceSchedJ
  have h1 : ¬ base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungTreeOff ⟨L.w3, L.w4⟩ + p.val <
      base + laterRungLen ⟨L.w2, L.w3⟩ tid3 := by omega
  have h2 : base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungTreeOff ⟨L.w3, L.w4⟩ + p.val <
      base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4 := by
    unfold laterRungLen laterRungTrLen laterRungTreeOff; omega
  rw [ite_eq_right h1, ite_eq_left h2,
    laterRungSchedJ_tree tk ⟨L.w3, L.w4⟩ tid4 (base + laterRungLen ⟨L.w2, L.w3⟩ tid3) _ _ (by omega) (by omega)]
  exact jMerkleSched_leaf_at tid4 _ _ p

private theorem suffixSchedJ_mask_leaf (tk : JTrTag) (L : ZK60.B6b.TowerExec.LaterGeo)
    (tid3 tid4 tidM : JTreeId) (base tip : ℕ) (p : Fin (2 ^ jTreeDepth tidM)) :
    suffixSchedJ tk L tid3 tid4 tidM base tip
      (base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4 + p.val) = .leaf ⟨tidM, p⟩ := by
  have hp := p.isLt
  have htp : p.val < treePtLen tidM := by unfold treePtLen; omega
  unfold suffixSchedJ spliceSchedJ
  have h1 : ¬ base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4 + p.val <
      base + laterRungLen ⟨L.w2, L.w3⟩ tid3 := by omega
  have h2 : ¬ base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4 + p.val <
      base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4 := by omega
  rw [ite_eq_right h1, ite_eq_right h2,
    baseLineSchedJ_tree tk L.w4 tidM (base + laterRungLen ⟨L.w2, L.w3⟩ tid3 + laterRungLen ⟨L.w3, L.w4⟩ tid4) _ _ (by omega) (by omega)]
  exact jMerkleSched_leaf_at tidM _ _ p

private theorem jBlkBase_blk_range (k : Fin blocks) (off : ℕ) (hoff : off < jBlkLen) :
    jInBase ≤ jBlkBase + jBlkLen * k.val + off ∧
    jBlkBase ≤ jBlkBase + jBlkLen * k.val + off ∧
    jBlkBase + jBlkLen * k.val + off < jOutBase ∧
    jBlkBase + jBlkLen * k.val + off < jRunPts := by
  have hk : k.val < blocks := k.isLt
  have hmul : jBlkLen * k.val + jBlkLen ≤ jBlkLen * blocks := by
    have : k.val + 1 ≤ blocks := hk
    calc jBlkLen * k.val + jBlkLen = jBlkLen * (k.val + 1) := by rw [Nat.mul_succ]
      _ ≤ jBlkLen * blocks := Nat.mul_le_mul_left jBlkLen this
  have h1 : jInBase ≤ jBlkBase := by unfold jBlkBase; omega
  have h2 : jOutBase = jBlkBase + jBlkLen * blocks := rfl
  have h3 : jOutBase ≤ jRunPts := by unfold jRunPts; omega
  omega

private theorem jMerkleSched_leaf_at_segM {s₁ s₂ : Fin segments} (hs : s₁ = s₂)
    (nk : Option Dig) (base : ℕ) (p : Fin (2 ^ jTreeDepth (.inl (.segM s₂)))) :
    jMerkleSched (.inl (.segM s₁)) nk base (base + p.val) = .leaf ⟨.inl (.segM s₂), p⟩ := by
  subst hs; exact jMerkleSched_leaf_at (.inl (.segM s₁)) nk base p

/-- Every tree leaf `⟨tid, p⟩` sits at `jTreeBase tid + p.val < jRunPts` in `jRunSchedJ`. -/
theorem jRunSchedJ_leaf_at (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)) :
    jTreeBase tid + p.val < jRunPts ∧ jRunSchedJ (jTreeBase tid + p.val) = .leaf ⟨tid, p⟩ := by
  have hp : p.val < 2 ^ jTreeDepth tid := p.isLt
  have htp : p.val < treePtLen tid := by unfold treePtLen; omega
  have hLtTe : ∀ m, m < jHdrBase → m < jRunPts := fun m hm => by
    unfold jRunPts jOutBase jBlkBase jInBase jSrcBase; omega
  have hLtSrc : ∀ m, m < jInBase → m < jRunPts := fun m hm => by
    unfold jRunPts jOutBase jBlkBase; omega
  have hLtIn : ∀ m, m < jBlkBase → m < jRunPts := fun m hm => by
    unfold jRunPts jOutBase; omega
  have hLtOut : ∀ m, m < jRunPts → jOutBase ≤ m →
      jRunSchedJ m = jOutcSchedJ jOutBase (jOutBase - 3) m := fun m _ hm => by
    unfold jRunSchedJ spliceSchedJ
    have h1 : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
    have h2 : jSrcBase ≤ jInBase := by unfold jInBase; omega
    have h3 : jInBase ≤ jBlkBase := by unfold jBlkBase; omega
    have h4 : jBlkBase ≤ jOutBase := by unfold jOutBase; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have hInAt : ∀ m, jInBase ≤ m → m < jBlkBase →
      jRunSchedJ m = jIncSchedJ jInBase jHdrTipIdx jSrcRootIdx m := fun m hm1 hm2 => by
    unfold jRunSchedJ spliceSchedJ
    have h1 : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
    have h2 : jSrcBase ≤ jInBase := by unfold jInBase; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm2]
  have hBlkAt : ∀ (k : Fin blocks) (off : ℕ), off < jBlkLen →
      jBlkBase + jBlkLen * k.val + off < jRunPts ∧
      ∃ tipK, jRunSchedJ (jBlkBase + jBlkLen * k.val + off) = jBlkSchedJ k (jBlkBase + jBlkLen * k.val) tipK (jBlkBase + jBlkLen * k.val + off) := by
    intro k off hoff
    obtain ⟨h1, h2, h3, h4⟩ := jBlkBase_blk_range k off hoff
    refine ⟨h4, ?_⟩
    have hrun : jRunSchedJ (jBlkBase + jBlkLen * k.val + off) =
        jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3) (jBlkBase + jBlkLen * k.val + off) := by
      unfold jRunSchedJ spliceSchedJ
      have ha : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
      have hb : jSrcBase ≤ jInBase := by unfold jInBase; omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left h3]
    rw [hrun]
    have hch := jBlkChainSchedJ_block_eq blocks 0 (by decide) jBlkBase (jBlkBase - 3) k (Nat.zero_le _) (by simp)
      (jBlkBase + jBlkLen * k.val + off) (by simp) (by simp [Nat.mul_succ]; omega)
    simpa only [Nat.sub_zero] using hch
  cases tid with
  | inl ep =>
    cases ep with
    | te =>
      have hlt : jTeBase + p.val < jHdrBase := by
        unfold jHdrBase jTeLen; omega
      refine ⟨hLtTe _ hlt, ?_⟩
      unfold jTreeBase jRunSchedJ spliceSchedJ; dsimp only
      rw [ite_eq_left hlt]; exact jMerkleSched_leaf_at (.inl .te) _ jTeBase p
    | inA =>
      have hlt : jInBase + 4 + p.val < jBlkBase := by
        unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen; omega
      refine ⟨hLtIn _ hlt, ?_⟩
      rw [show jTreeBase (.inl .inA) = jInBase + 4 from rfl, hInAt _ (by omega) hlt]
      unfold jIncSchedJ jIncSchedGen jIncAMHeadSchedGen spliceSchedJ; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by unfold jIncAMHeadLen; omega),
        ite_eq_left (by omega)]
      exact jMerkleSched_leaf_at (.inl .inA) _ (jInBase + 4) p
    | inH =>
      have hlt : jInBase + 4 + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) + p.val < jBlkBase := by
        unfold jBlkBase jIncLen jIncLenGen jIncSlotsLen; omega
      refine ⟨hLtIn _ hlt, ?_⟩
      rw [show jTreeBase (.inl .inH) = jInBase + 4 + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) from rfl,
        hInAt _ (by omega) hlt]
      unfold jIncSchedJ jIncSchedGen jIncSlotsSchedGen spliceSchedJ; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by unfold jIncSlotsLen; omega),
        ite_eq_left (by omega)]
      exact jMerkleSched_leaf_at (.inl .inH) _ _ p
    | outA =>
      have hlt : jOutBase + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcHeadLen; omega
      refine ⟨hlt, ?_⟩
      rw [show jTreeBase (.inl .outA) = jOutBase from rfl, hLtOut _ hlt (by omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcHeadSchedGen spliceSchedJ; dsimp only
      rw [ite_eq_left (by unfold jOutcHeadLen; omega), ite_eq_left (by omega)]
      exact jMerkleSched_leaf_at (.inl .outA) _ jOutBase p
    | outH =>
      have hlt : jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcSlotsLen; omega
      refine ⟨hlt, ?_⟩
      rw [show jTreeBase (.inl .outH) = jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) from rfl,
        hLtOut _ hlt (by omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcSlotsSchedGen spliceSchedJ; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by unfold jOutcSlotsLen; omega),
        ite_eq_left (by omega)]
      exact jMerkleSched_leaf_at (.inl .outH) _ _ p
    | segM s =>
      by_cases hs0 : s.val = 0
      · have hsEq : s = ⟨0, by decide⟩ := Fin.ext hs0
        subst hsEq
        have hlt : jInBase + 4 + treePtLen (.inl .inA) + p.val < jBlkBase := by
          unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen; omega
        refine ⟨by simpa [jTreeBase] using hLtIn _ hlt, ?_⟩
        rw [show jTreeBase (.inl (.segM ⟨0, by decide⟩)) = jInBase + 4 + treePtLen (.inl .inA) from rfl,
          hInAt _ (by omega) hlt]
        unfold jIncSchedJ jIncSchedGen jIncAMHeadSchedGen spliceSchedJ; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by unfold jIncAMHeadLen; omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        exact jMerkleSched_leaf_at (.inl (.segM ⟨0, by decide⟩)) _ _ p
      · by_cases hsb : s.val ≤ blocks
        · let k : Fin blocks := ⟨s.val - 1, by unfold blocks at hsb ⊢; omega⟩
          have hsEq : s = ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩ :=
            Fin.ext (by dsimp only [k]; omega)
          have hBase : jTreeBase (.inl (.segM s)) = jBlkBase + jBlkLen * k.val + (2 + treePtLen (.inr (.blkA k))) := by
            unfold jTreeBase; dsimp only; rw [ite_eq_right hs0, dite_eq_left hsb]; dsimp only [k]; omega
          have htpM : p.val < treePtLen (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) := by
            have h1 : treePtLen (.inl (.segM s)) = treePtLen (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) := rfl
            omega
          have hoff : 2 + treePtLen (.inr (.blkA k)) + p.val < jBlkLen := by
            rw [← jBlkLen_eq k]; unfold jBlkLenGen jBlkCommitAMLen; omega
          obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (2 + treePtLen (.inr (.blkA k)) + p.val) hoff
          have hidx : jTreeBase (.inl (.segM s)) + p.val = jBlkBase + jBlkLen * k.val + (2 + treePtLen (.inr (.blkA k)) + p.val) := by
            rw [hBase]; omega
          refine ⟨by rw [hidx]; exact hpt, ?_⟩
          rw [hidx, hRun]
          unfold jBlkSchedJ jBlkSchedGen jBlkCommitAMSchedGen spliceSchedJ; dsimp only
          have hcam : 2 + treePtLen (.inr (.blkA k)) + p.val < jBlkCommitAMLen (.inr (.blkA k))
              (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) := by
            unfold jBlkCommitAMLen; omega
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have h1 : jBlkBase + jBlkLen * k.val + (2 + treePtLen (.inr (.blkA k)) + p.val) =
              jBlkBase + jBlkLen * k.val + 2 + treePtLen (.inr (.blkA k)) + p.val := by omega
          rw [h1]
          exact jMerkleSched_leaf_at_segM hsEq.symm jV2StageTag.node (jBlkBase + jBlkLen * k.val + 2 + treePtLen (.inr (.blkA k))) p
        · have hs27 : s = ⟨27, by decide⟩ := Fin.ext (by have hsLt : s.val < 28 := s.isLt; unfold blocks at hsb; dsimp only; omega)
          subst hs27
          have hBase : jTreeBase (.inl (.segM ⟨27, by decide⟩)) = jOutBase + treePtLen (.inl .outA) := by
            unfold jTreeBase; dsimp only; rw [ite_eq_right (by decide), dite_eq_right (by decide)]
          have hlt : jOutBase + treePtLen (.inl .outA) + p.val < jRunPts := by
            unfold jRunPts jOutcLen jOutcLenGen jOutcHeadLen; omega
          refine ⟨by rw [hBase]; exact hlt, ?_⟩
          rw [hBase, hLtOut _ hlt (by omega)]
          unfold jOutcSchedJ jOutcSchedGen jOutcHeadSchedGen spliceSchedJ; dsimp only
          rw [ite_eq_left (by unfold jOutcHeadLen; omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          exact jMerkleSched_leaf_at (.inl (.segM ⟨27, by decide⟩)) _ _ p
  | inr tw =>
    cases tw with
    | jointSrc =>
      have hlt : jSrcBase + p.val < jInBase := by
        unfold jInBase jSrcLen; omega
      refine ⟨hLtSrc _ hlt, ?_⟩
      unfold jTreeBase jRunSchedJ spliceSchedJ; dsimp only
      rw [ite_eq_right (by unfold jSrcBase; omega), ite_eq_right (by omega), ite_eq_left hlt]
      exact jMerkleSched_leaf_at (.inr .jointSrc) _ jSrcBase p
    | blkA k =>
      have hoff : 2 + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; unfold jBlkLenGen jBlkCommitAMLen; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (2 + p.val) hoff
      have hidx : jTreeBase (.inr (.blkA k)) + p.val = jBlkBase + jBlkLen * k.val + (2 + p.val) := by
        unfold jTreeBase; dsimp only; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkCommitAMSchedGen spliceSchedJ; dsimp only
      rw [ite_eq_left (by unfold jBlkCommitAMLen; omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      rw [show jBlkBase + jBlkLen * k.val + (2 + p.val) = jBlkBase + jBlkLen * k.val + 2 + p.val by omega]
      exact jMerkleSched_leaf_at (.inr (.blkA k)) _ _ p
    | blkH k =>
      let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
      have hoff : jBlkCommitAMLen (.inr (.blkA k)) tidM + 10 + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; unfold jBlkLenGen jBlkDrawHLen; dsimp only [tidM]; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (jBlkCommitAMLen (.inr (.blkA k)) tidM + 10 + p.val) hoff
      have hidx : jTreeBase (.inr (.blkH k)) + p.val = jBlkBase + jBlkLen * k.val + (jBlkCommitAMLen (.inr (.blkA k)) tidM + 10 + p.val) := by
        unfold jTreeBase; dsimp only [tidM]; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkDrawHSchedGen spliceSchedJ; dsimp only [tidM]
      rw [ite_eq_right (by omega), ite_eq_left (by unfold jBlkDrawHLen; omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [show jBlkBase + jBlkLen * k.val + (jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + 10 + p.val) =
          jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + 7 + 3 + p.val by omega]
      exact jMerkleSched_leaf_at (.inr (.blkH k)) _ _ p
    | blkW2 k =>
      let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
      let preOff := jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373
      have hoff : preOff + blkTowerW2Off + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; unfold jBlkLenGen blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen blkTowerW2Off
        dsimp only [preOff, tidM]; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (preOff + blkTowerW2Off + p.val) hoff
      have hidx : jTreeBase (.inr (.blkW2 k)) + p.val = jBlkBase + jBlkLen * k.val + (preOff + blkTowerW2Off + p.val) := by
        unfold jTreeBase jBlkBodyBase; dsimp only [preOff, tidM]; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkEndSchedJ blockTowerSchedJ blockTowerSchedGen blockTowerFoldW2SchedJ spliceSchedJ; dsimp only
      have hTowStart : jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373 =
          jBlkBase + jBlkLen * k.val + preOff := by dsimp only [preOff, tidM]; omega
      rw [ite_eq_right (by dsimp only [preOff, tidM]; omega), ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_left (by rw [hTowStart]; unfold blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen blkTowerW2Off; omega)]
      rw [hTowStart]
      rw [ite_eq_right (by unfold blkTowerW2Off; omega),
        ite_eq_right (by unfold blkTowerW2Off; omega),
        ite_eq_left (by unfold blkTowerW2Off; omega),
        ite_eq_right (by unfold blkTowerW2Off; omega),
        ite_eq_left (by unfold blkTowerW2Off; omega)]
      rw [show jBlkBase + jBlkLen * k.val + (preOff + blkTowerW2Off + p.val) =
          jBlkBase + jBlkLen * k.val + preOff + (4 + blkTowerClaims) + 17 +
            2 * (blockFirstGeometry jV1OpeningTranscript 21).k + p.val by
        unfold blkTowerW2Off; omega]
      exact jMerkleSched_leaf_at (.inr (.blkW2 k)) _ _ p
    | blkW3 k =>
      let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
      let preOff := jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373
      let sufOff := blkTowerSuffixOff k + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩
      have hChEq : (blockFirstGeometry jV1OpeningTranscript 21).a.checks = ZK60.J.Blk.shpAV2.checks := rfl
      have hoff : preOff + sufOff + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; dsimp only [preOff, sufOff, tidM]
        unfold jBlkLenGen blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (preOff + sufOff + p.val) hoff
      have hidx : jTreeBase (.inr (.blkW3 k)) + p.val = jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) := by
        unfold jTreeBase jBlkBodyBase; dsimp only [preOff, sufOff, tidM]; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkEndSchedJ blockTowerSchedJ blockTowerSchedGen blockTowerEndSchedJ spliceSchedJ; dsimp only
      have hTowStart : jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373 =
          jBlkBase + jBlkLen * k.val + preOff := by dsimp only [preOff, tidM]; omega
      rw [ite_eq_right (by dsimp only [preOff, tidM]; omega), ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_left (by rw [hTowStart]; dsimp only [sufOff]; unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega)]
      rw [hTowStart]
      have hSufStart : jBlkBase + jBlkLen * k.val + preOff + (4 + blkTowerClaims) + 17 +
          (2 * (blockFirstGeometry jV1OpeningTranscript 21).k + treePtLen (.inr (.blkW2 k))) +
          blockTowerIdxDrawLen (blockFirstGeometry jV1OpeningTranscript 21).a.checks =
          jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k := by
        rw [hChEq]; unfold blkTowerSuffixOff blkTowerFirstTrLen blockTowerIdxDrawLen; omega
      rw [ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; dsimp only [sufOff]; omega),
        ite_eq_left (by rw [hSufStart]; dsimp only [sufOff]; unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega)]
      rw [hSufStart, show jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) =
        jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + p.val by dsimp only [sufOff]; omega]
      exact suffixSchedJ_w3_leaf .blkOpen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) _ _ p
    | blkW4 k =>
      let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
      let preOff := jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373
      let sufOff := blkTowerSuffixOff k + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩
      have hChEq : (blockFirstGeometry jV1OpeningTranscript 21).a.checks = ZK60.J.Blk.shpAV2.checks := rfl
      have hoff : preOff + sufOff + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; dsimp only [preOff, sufOff, tidM]
        unfold jBlkLenGen blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (preOff + sufOff + p.val) hoff
      have hidx : jTreeBase (.inr (.blkW4 k)) + p.val = jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) := by
        unfold jTreeBase jBlkBodyBase; dsimp only [preOff, sufOff, tidM]; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkEndSchedJ blockTowerSchedJ blockTowerSchedGen blockTowerEndSchedJ spliceSchedJ; dsimp only
      have hTowStart : jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373 =
          jBlkBase + jBlkLen * k.val + preOff := by dsimp only [preOff, tidM]; omega
      rw [ite_eq_right (by dsimp only [preOff, tidM]; omega), ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_left (by rw [hTowStart]; dsimp only [sufOff]; unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega)]
      rw [hTowStart]
      have hSufStart : jBlkBase + jBlkLen * k.val + preOff + (4 + blkTowerClaims) + 17 +
          (2 * (blockFirstGeometry jV1OpeningTranscript 21).k + treePtLen (.inr (.blkW2 k))) +
          blockTowerIdxDrawLen (blockFirstGeometry jV1OpeningTranscript 21).a.checks =
          jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k := by
        rw [hChEq]; unfold blkTowerSuffixOff blkTowerFirstTrLen blockTowerIdxDrawLen; omega
      rw [ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; dsimp only [sufOff]; omega),
        ite_eq_left (by rw [hSufStart]; dsimp only [sufOff]; unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega)]
      rw [hSufStart, show jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) =
        jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k +
          laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + p.val by
        dsimp only [sufOff]; omega]
      exact suffixSchedJ_w4_leaf .blkOpen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) _ _ p
    | blkBaseMask k =>
      let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
      let preOff := jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373
      let sufOff := blkTowerSuffixOff k + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
        laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k))
      have hChEq : (blockFirstGeometry jV1OpeningTranscript 21).a.checks = ZK60.J.Blk.shpAV2.checks := rfl
      have hoff : preOff + sufOff + p.val < jBlkLen := by
        rw [← jBlkLen_eq k]; dsimp only [preOff, sufOff, tidM]
        unfold jBlkLenGen blkTowerLen suffixLen baseLineLen; omega
      obtain ⟨hpt, tipK, hRun⟩ := hBlkAt k (preOff + sufOff + p.val) hoff
      have hidx : jTreeBase (.inr (.blkBaseMask k)) + p.val = jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) := by
        unfold jTreeBase jBlkBodyBase; dsimp only [preOff, sufOff, tidM]; omega
      refine ⟨by rw [hidx]; exact hpt, ?_⟩
      rw [hidx, hRun]
      unfold jBlkSchedJ jBlkSchedGen jBlkEndSchedJ blockTowerSchedJ blockTowerSchedGen blockTowerEndSchedJ spliceSchedJ; dsimp only
      have hTowStart : jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) tidM + jBlkDrawHLen (.inr (.blkH k)) + 1373 =
          jBlkBase + jBlkLen * k.val + preOff := by dsimp only [preOff, tidM]; omega
      rw [ite_eq_right (by dsimp only [preOff, tidM]; omega), ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_right (by dsimp only [preOff, tidM]; omega),
        ite_eq_left (by rw [hTowStart]; dsimp only [sufOff]; unfold blkTowerLen suffixLen baseLineLen; omega)]
      rw [hTowStart]
      have hSufStart : jBlkBase + jBlkLen * k.val + preOff + (4 + blkTowerClaims) + 17 +
          (2 * (blockFirstGeometry jV1OpeningTranscript 21).k + treePtLen (.inr (.blkW2 k))) +
          blockTowerIdxDrawLen (blockFirstGeometry jV1OpeningTranscript 21).a.checks =
          jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k := by
        rw [hChEq]; unfold blkTowerSuffixOff blkTowerFirstTrLen blockTowerIdxDrawLen; omega
      rw [ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by dsimp only [sufOff]; unfold blkTowerSuffixOff blkTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; dsimp only [sufOff]; omega),
        ite_eq_left (by rw [hSufStart]; dsimp only [sufOff]; unfold suffixLen baseLineLen; omega)]
      rw [hSufStart, show jBlkBase + jBlkLen * k.val + (preOff + sufOff + p.val) =
        jBlkBase + jBlkLen * k.val + preOff + blkTowerSuffixOff k +
          laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + p.val by
        dsimp only [sufOff]; omega]
      exact suffixSchedJ_mask_leaf .blkOpen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) _ _ p
    | jointW2 =>
      have hlt : jOutOpenBase + 389 + jointTowerW2Off + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcOpenEndLen jOutOpenBase jointTowerLen jointTowerSuffixOff
          jointTowerFirstTrLen jointTowerW2Off; omega
      refine ⟨by simpa [jTreeBase] using hlt, ?_⟩
      rw [show jTreeBase (.inr .jointW2) = jOutOpenBase + 389 + jointTowerW2Off from rfl,
        hLtOut _ hlt (by unfold jOutOpenBase; omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ jointTowerSchedJ jointTowerSchedGen jointTowerFoldW2SchedJ spliceSchedJ; dsimp only
      have hOp : jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + jOutcSlotsLen (.inl .outH) = jOutOpenBase := rfl
      rw [ite_eq_right (by unfold jOutOpenBase; omega), ite_eq_right (by rw [hOp]; omega), hOp,
        ite_eq_right (by omega),
        ite_eq_left (by unfold jointTowerLen jointTowerSuffixOff jointTowerFirstTrLen jointTowerW2Off; omega)]
      rw [ite_eq_right (by unfold jointTowerW2Off; omega),
        ite_eq_right (by unfold jointTowerW2Off; omega),
        ite_eq_left (by unfold jointTowerW2Off; omega),
        ite_eq_right (by unfold jointTowerW2Off; omega),
        ite_eq_left (by unfold jointTowerW2Off; omega)]
      rw [show jOutOpenBase + 389 + jointTowerW2Off + p.val =
          jOutOpenBase + 389 + (jointOuterAbsLen + sites) + 10 + 2 * shield3bOutJointGeo.src.rowVars + p.val by
        unfold jointTowerW2Off; omega]
      exact jMerkleSched_leaf_at (.inr .jointW2) _ _ p
    | jointW3 =>
      let g := shield3bOutJointGeo
      have hlt : jOutOpenBase + 389 + jointTowerSuffixOff + laterRungTreeOff ⟨g.later.w2, g.later.w3⟩ + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcOpenEndLen jOutOpenBase jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff
        dsimp only [g]; omega
      refine ⟨by simpa [jTreeBase, g] using hlt, ?_⟩
      rw [show jTreeBase (.inr .jointW3) = jOutOpenBase + 389 + jointTowerSuffixOff + laterRungTreeOff ⟨g.later.w2, g.later.w3⟩ from rfl,
        hLtOut _ hlt (by unfold jOutOpenBase; omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ jointTowerSchedJ jointTowerSchedGen jointTowerEndSchedJ spliceSchedJ; dsimp only
      have hOp : jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + jOutcSlotsLen (.inl .outH) = jOutOpenBase := rfl
      have hSufStart : jOutOpenBase + 389 + (jointOuterAbsLen + sites) + 10 +
          (2 * g.src.rowVars + treePtLen (.inr .jointW2)) + jointTowerIdxDrawLen g.src.checks =
          jOutOpenBase + 389 + jointTowerSuffixOff := by
        unfold jointTowerSuffixOff jointTowerFirstTrLen; dsimp only [g]; omega
      rw [ite_eq_right (by unfold jOutOpenBase; omega), ite_eq_right (by rw [hOp]; omega), hOp,
        ite_eq_right (by omega),
        ite_eq_left (by unfold jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; dsimp only [g]; omega)]
      rw [ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; omega),
        ite_eq_left (by rw [hSufStart]; unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; dsimp only [g]; omega)]
      rw [hSufStart]
      exact suffixSchedJ_w3_leaf .jointOpen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) _ _ p
    | jointW4 =>
      let g := shield3bOutJointGeo
      have hlt : jOutOpenBase + 389 + jointTowerSuffixOff + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) +
          laterRungTreeOff ⟨g.later.w3, g.later.w4⟩ + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcOpenEndLen jOutOpenBase jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff
        dsimp only [g]; omega
      refine ⟨by simpa [jTreeBase, g] using hlt, ?_⟩
      rw [show jTreeBase (.inr .jointW4) = jOutOpenBase + 389 + jointTowerSuffixOff +
          laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungTreeOff ⟨g.later.w3, g.later.w4⟩ from rfl,
        hLtOut _ hlt (by unfold jOutOpenBase; omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ jointTowerSchedJ jointTowerSchedGen jointTowerEndSchedJ spliceSchedJ; dsimp only
      have hOp : jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + jOutcSlotsLen (.inl .outH) = jOutOpenBase := rfl
      have hSufStart : jOutOpenBase + 389 + (jointOuterAbsLen + sites) + 10 +
          (2 * g.src.rowVars + treePtLen (.inr .jointW2)) + jointTowerIdxDrawLen g.src.checks =
          jOutOpenBase + 389 + jointTowerSuffixOff := by
        unfold jointTowerSuffixOff jointTowerFirstTrLen; dsimp only [g]; omega
      rw [ite_eq_right (by unfold jOutOpenBase; omega), ite_eq_right (by rw [hOp]; omega), hOp,
        ite_eq_right (by omega),
        ite_eq_left (by unfold jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; dsimp only [g]; omega)]
      rw [ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; omega),
        ite_eq_left (by rw [hSufStart]; unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; dsimp only [g]; omega)]
      rw [hSufStart]
      exact suffixSchedJ_w4_leaf .jointOpen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) _ _ p
    | jointBaseMask =>
      let g := shield3bOutJointGeo
      have hlt : jOutOpenBase + 389 + jointTowerSuffixOff + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) +
          laterRungLen ⟨g.later.w3, g.later.w4⟩ (.inr .jointW4) + p.val < jRunPts := by
        unfold jRunPts jOutcLen jOutcLenGen jOutcOpenEndLen jOutOpenBase jointTowerLen suffixLen baseLineLen
        dsimp only [g]; omega
      refine ⟨by simpa [jTreeBase, g] using hlt, ?_⟩
      rw [show jTreeBase (.inr .jointBaseMask) = jOutOpenBase + 389 + jointTowerSuffixOff +
          laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungLen ⟨g.later.w3, g.later.w4⟩ (.inr .jointW4) from rfl,
        hLtOut _ hlt (by unfold jOutOpenBase; omega)]
      unfold jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ jointTowerSchedJ jointTowerSchedGen jointTowerEndSchedJ spliceSchedJ; dsimp only
      have hOp : jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + jOutcSlotsLen (.inl .outH) = jOutOpenBase := rfl
      have hSufStart : jOutOpenBase + 389 + (jointOuterAbsLen + sites) + 10 +
          (2 * g.src.rowVars + treePtLen (.inr .jointW2)) + jointTowerIdxDrawLen g.src.checks =
          jOutOpenBase + 389 + jointTowerSuffixOff := by
        unfold jointTowerSuffixOff jointTowerFirstTrLen; dsimp only [g]; omega
      rw [ite_eq_right (by unfold jOutOpenBase; omega), ite_eq_right (by rw [hOp]; omega), hOp,
        ite_eq_right (by omega),
        ite_eq_left (by unfold jointTowerLen suffixLen baseLineLen; dsimp only [g]; omega)]
      rw [ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by unfold jointTowerSuffixOff jointTowerFirstTrLen; omega),
        ite_eq_right (by rw [hSufStart]; omega),
        ite_eq_left (by rw [hSufStart]; unfold suffixLen baseLineLen; dsimp only [g]; omega)]
      rw [hSufStart]
      exact suffixSchedJ_mask_leaf .jointOpen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) _ _ p

/-- Exact characterization of leaf points in `jRunSchedJ`, given any whole-run `SliceSpecJ` (uses `hleaf_inj`). -/
theorem jRunSchedJ_eq_leaf_iff
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {α : Type} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {nT nL nN : ℕ} {stIn : JTrTag → TrChainState 0} {stOut : JTrTag → TrChainState (0 + jRunPts)}
    {trees : JTreeId → Prop} {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (hspec : SliceSpecJ Lq depS cs p 0 jRunPts nT nL nN stIn stOut trees jRunSchedJ pre post)
    (j : ℕ) (hj : j < jRunPts) (id : JLeafId) :
    jRunSchedJ j = .leaf id ↔ j = jTreeBase id.1 + id.2.val := by
  constructor
  · intro h
    obtain ⟨hlt, hat⟩ := jRunSchedJ_leaf_at id.1 id.2
    by_contra hne
    exact hspec.hleaf_inj j (jTreeBase id.1 + id.2.val) id id (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by omega) h hat hne rfl
  · rintro rfl
    exact (jRunSchedJ_leaf_at id.1 id.2).2

end TreeSchedule

/-! ## 3. Observable `RunStateDetEq` and Stage `IN-C` `ptAt` Determinism -/

section IncDet

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Observable run-state fields determined by the public receipt and `v` (independent of private witness). -/
structure RunStateDetEq (st₁ st₂ : WireRun.RunState Committed) : Prop where
  cursor : st₁.cursor = st₂.cursor
  transcript : st₁.transcript = st₂.transcript
  binding : st₁.binding = st₂.binding
  root : st₁.root = st₂.root
  joint : st₁.joint = st₂.joint
  pairNext : st₁.owner.pairs.next = st₂.owner.pairs.next
  pairsUnread : st₁.owner.pairs.unread.length = st₂.owner.pairs.unread.length
  censusCan : ∀ x ∈ st₁.joint.census, ZK60.J.canonical x.2.value
  srcRoot : st₁.owner.sourceSeal.root = st₂.owner.sourceSeal.root

private theorem emptyCursor_shapeEq {tr : Tr} {p₁ p₂ : ZK60.Lib.SegmentRun.JHonest.LivePairs}
    {c₁ c₂ : ZK60.J.Census} (hp : LivePairsShapeEq p₁ p₂) (hc : c₁ = c₂)
    (hcan : ∀ x ∈ c₁, ZK60.J.canonical x.2.value) :
    CursorShapeEq ⟨[], {}, [], tr, p₁, c₁⟩ ⟨[], {}, [], tr, p₂, c₂⟩ := by
  subst hc
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, ⟨.nil, .nil, .nil, .nil⟩⟩, rfl, rfl, hp, ?_⟩
  induction c₁ with
  | nil => exact .nil
  | cons x xs ih =>
    have hx := hcan x List.mem_cons_self
    exact .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx, hx⟩ (ih fun y hy => hcan y (List.mem_cons_of_mem _ hy))

private theorem censusCan_of_shapeEq {c₁ c₂ : ZK60.J.Census} (h : CensusShapeEq c₁ c₂) :
    ∀ x ∈ c₁, ZK60.J.canonical x.2.value := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hxy _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hxy.2.2.2.2.2.2.1
    · exact ih x hmem

/-- Helper: extract `(col, salt)` equality for an opened column from `encColumns_inj` + provenance. -/
private theorem opened_table_col_eq {T₁ T₂ : Table} {cols₁ cols₂ : List Column} {pos : List ℕ}
    (hpos₁ : cols₁.map Column.j = pos) (hpos₂ : cols₂.map Column.j = pos)
    (hc₁ : ∀ c ∈ cols₁, c.col = T₁.cols c.j ∧ c.salt = T₁.salts c.j)
    (hc₂ : ∀ c ∈ cols₂, c.col = T₂.cols c.j ∧ c.salt = T₂.salts c.j)
    (hinj : ∀ a ∈ cols₁, ∀ b ∈ cols₂, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (p : ℕ) (hp : p ∈ pos) :
    T₁.cols p = T₂.cols p ∧ T₁.salts p = T₂.salts p := by
  have hp1 := hp; rw [← hpos₁] at hp1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp1
  have hp2 := hp; rw [← hpos₂] at hp2; obtain ⟨b, hb, hba⟩ := List.mem_map.mp hp2
  obtain ⟨hca, hsa⟩ := hc₁ a ha
  obtain ⟨hcb, hsb⟩ := hc₂ b hb
  obtain ⟨hcol, hsal⟩ := hinj a ha b hb hba.symm
  rw [hba] at hcb hsb
  exact ⟨hca.symm.trans (hcol.trans hcb), hsa.symm.trans (hsal.trans hsb)⟩

/-- Helper: extract `(mCol, salt)` equality for an opened mask column from `encColumns_inj` + provenance. -/
private theorem opened_mask_col_eq {M₁ M₂ : MTable} {S : ℕ} {cols₁ cols₂ : List Column} {pos : List ℕ}
    (hpos₁ : cols₁.map Column.j = pos) (hpos₂ : cols₂.map Column.j = pos)
    (hc₁ : ∀ c ∈ cols₁, c.col = mCol S (cosetPt (rootFp 12)) M₁ c.j ∧ c.salt = M₁.salts c.j)
    (hc₂ : ∀ c ∈ cols₂, c.col = mCol S (cosetPt (rootFp 12)) M₂ c.j ∧ c.salt = M₂.salts c.j)
    (hinj : ∀ a ∈ cols₁, ∀ b ∈ cols₂, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (p : ℕ) (hp : p ∈ pos) :
    (mTab S (cosetPt (rootFp 12)) M₁).cols p = (mTab S (cosetPt (rootFp 12)) M₂).cols p ∧
    M₁.salts p = M₂.salts p := by
  have hp1 := hp; rw [← hpos₁] at hp1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp1
  have hp2 := hp; rw [← hpos₂] at hp2; obtain ⟨b, hb, hba⟩ := List.mem_map.mp hp2
  obtain ⟨hca, hsa⟩ := hc₁ a ha
  obtain ⟨hcb, hsb⟩ := hc₂ b hb
  obtain ⟨hcol, hsal⟩ := hinj a ha b hb hba.symm
  rw [hba] at hcb hsb
  exact ⟨hca.symm.trans (hcol.trans hcb), hsa.symm.trans (hsal.trans hsb)⟩

private theorem ownedSlotsFixedProg_res_false (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (m s : ℕ) (cur : SlotCursor) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m false s cur).res H v base).1 = none := by
  cases m with
  | zero => rfl
  | succ m' =>
    unfold ownedSlotsFixedProg
    rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base (ownedSlotStepProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha s false cur)]
    have hstep : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s false cur).res H v base).1 = none := by
      unfold ownedSlotStepProg
      dsimp only
      simp only [Bool.false_and]
      rw [PProg.res_andThen H v _ _ (slotFixedLen (atLog P (elog s)) s) base
        (slotProveFixedProg_ptLen Lq hL20 _ (atLog P (elog s)) _ s false _ _ _)]
      rfl
    rw [hstep]; dsimp only
    rw [PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) m') (base + slotFixedLen P s)
      (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m' false (s + 1) _)]
    rfl

private theorem ptLen_cast {Q D α : Type} {p : PProg Q D α} {m n : ℕ} (h : m = n) (hp : p.PtLen m) :
    p.PtLen n := h ▸ hp

private theorem ptAt_andThen_ret_congr {Q D α β γ : Type} (H : Q → D) (v : ℕ → D)
    {p₁ : PProg Q D α} {p₂ : PProg Q D β} {f₁ : α → γ} {f₂ : β → γ}
    {n base j : ℕ} (hp₁ : p₁.PtLen n) (hp₂ : p₂.PtLen n)
    (hL : p₁.ptAt H v base j = p₂.ptAt H v base j) :
    (p₁.andThen fun a => .ret (f₁ a)).ptAt H v base j =
      (p₂.andThen fun b => .ret (f₂ b)).ptAt H v base j :=
  ptAt_andThen_congr H v rfl hp₁ hp₂ rfl rfl (fun _ => hL) (fun _ => rfl)

private theorem mk_prod_ex {α β : Type} (x : α × β) : ∃ a b, x = (a, b) :=
  ⟨x.1, x.2, rfl⟩

private theorem res_andThen_intro {Lq : ℕ} {α β : Type} {H : QB Lq → Dig} {v : ℕ → Dig}
    {p : PProg (QB Lq) Dig α} {k : α → PProg (QB Lq) Dig β} {n off : ℕ} {a : α} {b : β}
    (hp : p.PtLen n) (hres : p.res H v off = a) (hk : (k a).res H v (off + n) = b) :
    (p.andThen k).res H v off = b := by
  rw [PProg.res_andThen H v p k n off hp, hres]; exact hk

private theorem res_andThen_of_eq {Lq : ℕ} {α β : Type} {H : QB Lq → Dig} {v : ℕ → Dig}
    {p : PProg (QB Lq) Dig α} {k : α → PProg (QB Lq) Dig β} {n off : ℕ} {a : α} {b : β}
    (hp : p.PtLen n) (hres : p.res H v off = a)
    (h : (p.andThen k).res H v off = b) :
    (k a).res H v (off + n) = b := by
  rw [PProg.res_andThen H v p k n off hp, hres] at h; exact h

private theorem res_andThen_ex {Lq : ℕ} {α β γ : Type} {H : QB Lq → Dig} {v : ℕ → Dig}
    {p : PProg (QB Lq) Dig (α × β)} {k : α × β → PProg (QB Lq) Dig γ} {n off : ℕ} {c : γ}
    (hp : p.PtLen n) (h : (p.andThen k).res H v off = c) :
    ∃ a b, p.res H v off = (a, b) ∧ (k (a, b)).res H v (off + n) = c := by
  rw [PProg.res_andThen H v p k n off hp] at h
  cases hEq : p.res H v off with
  | mk a b => rw [hEq] at h; exact ⟨a, b, rfl, h⟩

/-- **Stage `IN-C` accepting `ptAt` determinism + next `RunStateDetEq` + opened TE column provenance!** -/
theorem jIncFixedProg_ptAt_det {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (P0 : ShieldInstance)
    (s₁ s₂ : NativeSample) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (hSaltA₁ : ∀ p : Fin (2 ^ 14), s₁.input.a.salts p.val = jLeafSalt cs₁ ⟨.inl .inA, p⟩)
    (hSaltA₂ : ∀ p : Fin (2 ^ 14), s₂.input.a.salts p.val = jLeafSalt cs₂ ⟨.inl .inA, p⟩)
    (hSaltM₁ : ∀ p : Fin (2 ^ 12), s₁.input.m.salts p.val = jLeafSalt cs₁ ⟨.inl (.segM ⟨0, by decide⟩), p⟩)
    (hSaltM₂ : ∀ p : Fin (2 ^ 12), s₂.input.m.salts p.val = jLeafSalt cs₂ ⟨.inl (.segM ⟨0, by decide⟩), p⟩)
    (hSaltH₁ : ∀ ch (p : Fin (2 ^ 14)), (s₁.input.h ch).salts p.val = jLeafSalt cs₁ ⟨.inl .inH, p⟩)
    (hSaltH₂ : ∀ ch (p : Fin (2 ^ 14)), (s₂.input.h ch).salts p.val = jLeafSalt cs₂ ⟨.inl .inH, p⟩)
    (hSaltT₁ : ∀ p : Fin (2 ^ 11), s₁.token.salts p.val = jLeafSalt cs₁ ⟨.inl .te, p⟩)
    (hSaltT₂ : ∀ p : Fin (2 ^ 11), s₂.token.salts p.val = jLeafSalt cs₂ ⟨.inl .te, p⟩)
    (treeTok : MerkleLevels 11)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateDetEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (j : ℕ)
    {st₁' st₂' : WireRun.RunState Committed} {fIn₁ fIn₂ : Frame} {tag₁ tag₂ : Dig} {tr₁' tr₂' : Tr}
    (hr₁ : (jIncFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) s₁ treeTok true before₁).res H v jInBase =
      (some (st₁', fIn₁, tag₁), tr₁'))
    (hr₂ : (jIncFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) s₂ treeTok true before₂).res H v jInBase =
      (some (st₂', fIn₂, tag₂), tr₂'))
    (hfEq : fIn₁ = fIn₂)
    (hVisA : ∀ p : Fin (2 ^ 14), j = jTreeBase (.inl .inA) + p.val → p.val ∈ jOpenedCols v (.inl .inA))
    (hVisM : ∀ p : Fin (2 ^ 12), j = jTreeBase (.inl (.segM ⟨0, by decide⟩)) + p.val → p.val ∈ jOpenedCols v (.inl (.segM ⟨0, by decide⟩)))
    (hVisH : ∀ p : Fin (2 ^ 14), j = jTreeBase (.inl .inH) + p.val → p.val ∈ jOpenedCols v (.inl .inH)) :
    RunStateDetEq st₁' st₂' ∧ tag₁ = tag₂ ∧ tr₁' = tr₂' ∧
    (∀ p : Fin (2 ^ 11), p.val ∈ jOpenedCols v (.inl .te) →
      s₁.token.cols p.val = s₂.token.cols p.val ∧ jLeafSalt cs₁ ⟨.inl .te, p⟩ = jLeafSalt cs₂ ⟨.inl .te, p⟩) ∧
    (jIncFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) s₁ treeTok true before₁).ptAt H v jInBase j =
      (jIncFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) s₂ treeTok true before₂).ptAt H v jInBase j := by
  set C := shieldConfigR lrV2 P0
  have hInStg := shieldConfigR_inc_stgSame P0
  have hGF := inStageGeom_facts P0
  have hSlot1 := algorithmsR_slot_invariants C s₁
  have hSlot2 := algorithmsR_slot_invariants C s₂
  let b1 := jInBase + 4
  let b2 := b1 + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩))
  let b3 := b2 + jIncSlotsLen (.inl .inH)
  have hb3Eq : b3 = jInOpenBase := rfl
  -- Unpack Stage 1: jIncBindProg
  have hBindRes : (jIncBindProg Lq hL20 C before₁).res H v jInBase = (jIncBindProg Lq hL20 C before₂).res H v jInBase := by
    unfold jIncBindProg
    rw [PProg.res_andThen H v _ _ 2 jInBase (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key before₁.transcript),
        PProg.res_andThen H v _ _ 2 jInBase (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key before₂.transcript),
        posTagKeyed_res, posTagKeyed_res,
        PProg.res_andThen H v _ _ 2 (jInBase + 2) (jBindOpsFixedProg_ptLen Lq hL20 _ _ _),
        PProg.res_andThen H v _ _ 2 (jInBase + 2) (jBindOpsFixedProg_ptLen Lq hL20 _ _ _),
        jBindOpsFixedProg_res, jBindOpsFixedProg_res, hbefore.transcript]
  have hBindPt : (jIncBindProg Lq hL20 C before₁).ptAt H v jInBase j = (jIncBindProg Lq hL20 C before₂).ptAt H v jInBase j := by
    unfold jIncBindProg
    refine ptAt_andThen_congr H v rfl
      (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key before₁.transcript)
      (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key before₂.transcript)
      (posTagKeyed_res Lq (by omega) JTrTag.stage.key before₁.transcript H v jInBase).symm
      (posTagKeyed_res Lq (by omega) JTrTag.stage.key before₂.transcript H v jInBase).symm
      (fun _ => by rw [hbefore.transcript]) (fun _ => ?_)
    exact ptAt_andThen_congr H v rfl
      (jBindOpsFixedProg_ptLen Lq hL20 before₁.transcript _ _)
      (jBindOpsFixedProg_ptLen Lq hL20 before₂.transcript _ _)
      (jBindOpsFixedProg_res Lq hL20 before₁.transcript _ _ H v (jInBase + 2)).symm
      (jBindOpsFixedProg_res Lq hL20 before₂.transcript _ _ H v (jInBase + 2)).symm
      (fun _ => jBindOpsFixedProg_ptAt_det Lq hL20 (congrArg Tr.state hbefore.transcript)
        (by rw [hbefore.binding]) hbefore.srcRoot H v (jInBase + 2) j)
      (fun _ => ptAt_ret_congr H v _ _ _ _)
  unfold jIncFixedProg jIncFixedProgGen at hr₁ hr₂
  obtain ⟨ws, tBind, hB, hr₁⟩ := res_andThen_ex (jIncBindProg_ptLen Lq hL20 C before₁) hr₁
  have hB₂ : (jIncBindProg Lq hL20 C before₂).res H v jInBase = (ws, tBind) := hBindRes.symm.trans hB
  have hr₂ := res_andThen_of_eq (jIncBindProg_ptLen Lq hL20 C before₂) hB₂ hr₂
  -- Unpack Stage 2: jIncAMHeadProg (its .res depends ONLY on v and tBind!)
  let tidA : JTreeId := .inl .inA
  let tidM : JTreeId := .inl (.segM ⟨0, by decide⟩)
  obtain ⟨treeA, htreeA⟩ : ∃ x : MerkleLevels 14, x = levelsOfV v (jTreeDepth tidA) b1 := ⟨_, rfl⟩
  obtain ⟨treeM, htreeM⟩ : ∃ x : MerkleLevels 12, x = levelsOfV v (jTreeDepth tidM) (b1 + treePtLen tidA) := ⟨_, rfl⟩
  let ch := (List.range 15).map (fun k => challengeFp2Of (v (b1 + treePtLen tidA + treePtLen tidM + 6 + k)))
  let tCh : Tr := ⟨v (b1 + treePtLen tidA + treePtLen tidM + 6 + 15 - 1),
    tBind.counter + UInt64.ofNat 15, JTrTag.stage.key⟩
  have hAMRes : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample),
      (jIncAMHeadProg Lq hL20 cs tidA tidM C s tBind).res H v b1 =
        (treeA, treeM, ch, tCh) := fun cs s => by
    unfold jIncAMHeadProg
    rw [PProg.res_andThen H v _ _ (treePtLen tidA) b1 (commitTableFixedProg_ptLen Lq hL20 cs tidA s.input.a),
        commitTableFixedProg_res, ← htreeA,
        PProg.res_andThen H v _ _ (treePtLen tidM) (b1 + treePtLen tidA)
          (commitTableFixedProg_ptLen Lq hL20 cs tidM _),
        commitTableFixedProg_res, ← htreeM,
        PProg.res_andThen H v _ _ 6 (b1 + treePtLen tidA + treePtLen tidM)
          (trAbsOpsFixedProg_ptLen Lq hL20 .stage tBind _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ 15 (b1 + treePtLen tidA + treePtLen tidM + 6)
          (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 15 _),
        trChallengeFp2VecKeyed_res]
    have hne15 : (15 : ℕ) ≠ 0 := by decide
    simp only [hne15, ↓reduceIte, PProg.res]
    rfl
  have hAM₁ := hAMRes cs₁ s₁
  have hAM₂ := hAMRes cs₂ s₂
  have hr₁ := res_andThen_of_eq (jIncAMHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ tBind) hAM₁ hr₁
  have hr₂ := res_andThen_of_eq (jIncAMHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ tBind) hAM₂ hr₂
  dsimp only at hr₁ hr₂
  -- Equal active flag for jIncSlotsProg
  have hActEq : (true && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub ch)) =
    (true && decide (before₂.cursor = .inC ∧ before₂.root = none ∧ before₂.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub ch)) := by
    rw [hbefore.cursor, hbefore.root, hbefore.transcript]
  set incAct := true && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
    !incAlphaBad (incCtx C.input.pub ch)
  rw [← hActEq] at hr₂
  -- Unpack Stage 3: jIncSlotsProg
  obtain ⟨treeH, htreeH⟩ : ∃ x : MerkleLevels 14, x = levelsOfV v (jTreeDepth (.inl .inH)) b2 := ⟨_, rfl⟩
  let tH : Tr := ⟨v (b2 + treePtLen (.inl .inH) + 3 - 1), tCh.counter, JTrTag.stage.key⟩
  let head : EndpointSlotHead := ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩
  let cur0₁ := slotStart head before₁.owner.pairs before₁.joint.census
  let cur0₂ := slotStart head before₂.owner.pairs before₂.joint.census
  have hCur0 : CursorDetEq cur0₁ cur0₂ :=
    ⟨rfl, rfl, rfl, rfl, congrArg JRunInterface.JointProgress.census hbefore.joint, hbefore.pairNext⟩
  have hCur0Sh : CursorShapeEq cur0₁ cur0₂ :=
    emptyCursor_shapeEq ⟨hbefore.pairNext, hbefore.pairsUnread⟩
      (congrArg JRunInterface.JointProgress.census hbefore.joint) hbefore.censusCan
  have hSlUnpack : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (bf : WireRun.RunState Committed),
      (jIncSlotsProg Lq hL20 cs (.inl .inH) C s bf incAct treeA.getRoot treeM.getRoot ch tCh).res H v b2 =
        let r := (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) bf.owner.sourceSeal.prepared .inC
          Fp2.zero Fp2.zero Fp2.zero 4 incAct 0 (slotStart head bf.owner.pairs bf.joint.census)).res H v (b2 + treePtLen (.inl .inH) + 3)
        (treeH, head, r.1, r.2) := fun cs s bf => by
    unfold jIncSlotsProg
    rw [PProg.res_andThen H v _ _ (treePtLen (.inl .inH)) b2 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .inH) (s.input.h ch)),
        commitTableFixedProg_res, ← htreeH,
        PProg.res_andThen H v _ _ 3 (b2 + treePtLen (.inl .inH)) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
        trAbsOpsFixedProg_res]
    have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
      rw [slotsFixedLen_of_stgSame (hInStg _)]; exact slotsFixedLen_jIncP0
    rw [PProg.res_andThen H v _ _ 167 (b2 + treePtLen (.inl .inH) + 3)
        (h167 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 incAct 0 _)]
    rfl
  obtain ⟨oSl₁, trSl₁, hOs₁⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) before₁.owner.sourceSeal.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 incAct 0 cur0₁).res H v (b2 + treePtLen (.inl .inH) + 3))
  obtain ⟨oSl₂, trSl₂, hOs₂⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch) before₂.owner.sourceSeal.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 incAct 0 cur0₂).res H v (b2 + treePtLen (.inl .inH) + 3))
  have hSl₁ : (jIncSlotsProg Lq hL20 cs₁ (.inl .inH) C s₁ before₁ incAct treeA.getRoot treeM.getRoot ch tCh).res H v b2 =
      (treeH, head, oSl₁, trSl₁) := by rw [hSlUnpack, hOs₁]
  have hSl₂ : (jIncSlotsProg Lq hL20 cs₂ (.inl .inH) C s₂ before₂ incAct treeA.getRoot treeM.getRoot ch tCh).res H v b2 =
      (treeH, head, oSl₂, trSl₂) := by rw [hSlUnpack, hOs₂]
  have hr₁ := res_andThen_of_eq (jIncSlotsProg_ptLen Lq hL20 cs₁ (.inl .inH) C hInStg s₁ before₁ incAct treeA.getRoot treeM.getRoot ch tCh) hSl₁ hr₁
  have hr₂ := res_andThen_of_eq (jIncSlotsProg_ptLen Lq hL20 cs₂ (.inl .inH) C hInStg s₂ before₂ incAct treeA.getRoot treeM.getRoot ch tCh) hSl₂ hr₂
  dsimp only at hr₁ hr₂
  -- Unpack Stage 4: jIncOpenEndProg
  unfold jIncOpenEndProg at hr₁ hr₂
  dsimp only at hr₁ hr₂
  obtain ⟨oM₁, trM₁, hMAH₁, hr₁⟩ := res_andThen_ex (openMAH_inc_len ▸ openMAHFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hr₁
  obtain ⟨oM₂, trM₂, hMAH₂, hr₂⟩ := res_andThen_ex (openMAH_inc_len ▸ openMAHFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hr₂
  obtain ⟨oT₁, trT₁, hTok₁, hr₁⟩ := res_andThen_ex (tokAudit_len ▸ openingAuditFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _) hr₁
  obtain ⟨oT₂, trT₂, hTok₂, hr₂⟩ := res_andThen_ex (tokAudit_len ▸ openingAuditFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _) hr₂
  have hr₁ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (b3 + 338 + 73)) hr₁
  have hr₂ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (b3 + 338 + 73)) hr₂
  dsimp only [PProg.res, jIncAssemble] at hr₁ hr₂
  cases oSl₁ with | none => cases hr₁ | some pSl₁ =>
  cases oSl₂ with | none => cases hr₂ | some pSl₂ =>
  obtain ⟨sps₁, cur₁'⟩ := pSl₁; obtain ⟨sps₂, cur₂'⟩ := pSl₂
  cases oM₁ with | none => cases hr₁ | some op₁ =>
  cases oM₂ with | none => cases hr₂ | some op₂ =>
  cases oT₁ with | none => cases hr₁ | some cl₁ =>
  cases oT₂ with | none => cases hr₂ | some cl₂ =>
  dsimp only at hr₁ hr₂ hMAH₁ hMAH₂ hTok₁ hTok₂
  have hcM : ∀ (h : MerkleLevels (jTreeDepth (.inl (.segM ⟨0, by decide⟩))) = MerkleLevels 12), cast h treeM = treeM := fun _ => rfl
  have hcA : ∀ (h : MerkleLevels (jTreeDepth (.inl .inA)) = MerkleLevels 14), cast h treeA = treeA := fun _ => rfl
  have hcH : ∀ (h : MerkleLevels (jTreeDepth (.inl .inH)) = MerkleLevels 14), cast h treeH = treeH := fun _ => rfl
  simp only [Option.isSome_some, Bool.true_and] at hMAH₁ hMAH₂ hTok₁ hTok₂
  rw [hcM, hcA, hcH, show b2 + jIncSlotsLen (.inl .inH) = b3 from rfl] at hMAH₁ hMAH₂
  rw [show b2 + jIncSlotsLen (.inl .inH) = b3 from rfl] at hTok₁ hTok₂
  split_ifs at hr₁ with hOutE₁
  case neg => cases hr₁
  split_ifs at hr₂ with hOutE₂
  case neg => cases hr₂
  cases henc₁ : encodeInJPure (jInStageGeom C.input) ⟨none, op₁.core head sps₁, [cl₁]⟩
      before₁.owner.sourceSeal.root before₁.binding ws (posTagOfVJ v (b3 + 338 + 73)) with
  | error _ => rw [henc₁] at hr₁; cases hr₁
  | ok fr₁ =>
    cases henc₂ : encodeInJPure (jInStageGeom C.input) ⟨none, op₂.core head sps₂, [cl₂]⟩
        before₂.owner.sourceSeal.root before₂.binding ws (posTagOfVJ v (b3 + 338 + 73)) with
    | error _ => rw [henc₂] at hr₂; cases hr₂
    | ok fr₂ =>
      rw [henc₁] at hr₁; rw [henc₂] at hr₂
      obtain ⟨hOpt₁, rfl⟩ := Prod.mk.inj hr₁
      obtain ⟨hOpt₂, rfl⟩ := Prod.mk.inj hr₂
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₁)
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₂)
      -- incAct must be true (since ownedSlots returned some)
      have hIncAct : incAct = true := by
        cases h : incAct
        · rw [h] at hOs₁
          have h4 := ownedSlotsFixedProg_res_false Lq hL20 (C.input.bp (incCtx C.input.pub ch))
            (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch)
            before₁.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0₁ H v (b2 + treePtLen (.inl .inH) + 3)
          rw [hOs₁] at h4; cases h4
        · rfl
      -- Get shapes for encodeInJPure_inj from B1StageShape
      have hSlSh := ownedSlotsFixedProg_res_shape hL20
        (C.input.bp (incCtx C.input.pub ch)) (C.input.bp (incCtx C.input.pub ch))
        (blockParamsShapeEq_refl _) (incElog C.input.pub C.input.geo.bLogN) jIncSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch)
        before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
        (fun s hist dr => by generalize (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr = d; cases d with | error _ => trivial | ok df => exact slotDefShapeEq_refl df)
        (hSlot1.1 ch) (hSlot2.1 ch) (hSlot1.2.1 ch) (hSlot2.2.1 ch) (hSlot1.2.2.1 ch) (hSlot2.2.2.1 ch)
        H v 4 0 (b2 + treePtLen (.inl .inH) + 3) incAct hCur0Sh
      rw [hOs₁, hOs₂] at hSlSh; dsimp only at hSlSh
      obtain ⟨_, _, hslLen₁, hslLen₂, hsh₁, hsh₂, hCurSh⟩ := hSlSh
      have hMAHSh := openMAHFixedProg_res_shape hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
        (QLInC.geoA C.input) (QLInC.geoH C.input) (jInStageGeom C.input).g
        (by decide) (by decide) hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.1
        hGF.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        s₁.input.m s₂.input.m s₁.input.a s₂.input.a (s₁.input.h ch) (s₂.input.h ch)
        ⟨hs₁.inARows, hs₂.inARows⟩ ⟨hs₁.inHRows ch, hs₂.inHRows ch⟩
        hs₁.inACols hs₂.inACols (hs₁.inHCols ch) (hs₂.inHCols ch)
        treeM treeM treeA treeA treeH treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim true
        hCurSh H v b3
      rw [hMAH₁, hMAH₂] at hMAHSh; dsimp only at hMAHSh
      obtain ⟨hMTrCtr, _, _, hMSh₁, hMSh₂, hASh₁, hASh₂, hHSh₁, hHSh₂, _, _, _⟩ := hMAHSh
      have hHdrTokEq : tokenEpHdrOk cur₁'.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN =
          tokenEpHdrOk cur₂'.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN :=
        tokenEpHdrOk_of_parts _ _ (zclaimShapeEq_map_parts hCurSh.acc.claims.inp)
      have hTSh := openingAuditFixedProg_res_shape hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
        shdP_epOpenGeom C.input.ed (by decide) (by decide)
        hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        s₁.token s₂.token ⟨hs₁.tokRows, hs₂.tokRows⟩ hs₁.tokCols hs₂.tokCols treeTok treeTok
        true (tokenEpHdrOk cur₁'.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
        (zclaimShapeEq_map_parts hCurSh.acc.claims.inp) trM₁ trM₂ hMTrCtr H v (b3 + 338)
      rw [hTok₁, hHdrTokEq, hTok₂] at hTSh; dsimp only at hTSh
      obtain ⟨_, _, _, hTSh₁, hTSh₂⟩ := hTSh
      have hconOf : ∀ {cols : List Column} {f : ℕ → List Fp} {g : ℕ → Dig},
          (∀ c ∈ cols, c.col = f c.j ∧ c.salt = g c.j) →
          ∀ a ∈ cols, ∀ b ∈ cols, a.j = b.j → a.col = b.col ∧ a.salt = b.salt :=
        fun h a ha b hb hab => by
          obtain ⟨h1, h2⟩ := h a ha; obtain ⟨h3, h4⟩ := h b hb
          rw [h1, h2, h3, h4, hab]; exact ⟨rfl, rfl⟩
      -- Use self-application of openMAHFixedProg_ptAt_det and openingAuditFixedProg_ptAt_det for 1-sided column provenance!
      have hProv1 := openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4 (by decide)
        (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₁.input.m s₁.input.a s₁.input.a (s₁.input.h ch) (s₁.input.h ch)
        treeM treeM treeA treeA treeH treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rfl H v b3
        hMAH₁ hMAH₁ rfl rfl rfl rfl rfl rfl
      have hProv2 := openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4 (by decide)
        (QLInC.geoA C.input) (QLInC.geoH C.input) s₂.input.m s₂.input.m s₂.input.a s₂.input.a (s₂.input.h ch) (s₂.input.h ch)
        treeM treeM treeA treeA treeH treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rfl H v b3
        hMAH₂ hMAH₂ rfl rfl rfl rfl rfl rfl
      have hTProv1 := openingAuditFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 (by decide)
        shdP_epOpenGeom s₁.token s₁.token treeTok treeTok true true _ _ _ _ rfl rfl H v (b3 + 338) hTok₁ hTok₁ rfl rfl
      have hTProv2 := openingAuditFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 (by decide)
        shdP_epOpenGeom s₂.token s₂.token treeTok treeTok true true _ _ _ _ rfl rfl H v (b3 + 338) hTok₂ hTok₂ rfl rfl
      -- Apply encodeInJPure_inj!
      obtain ⟨e0, he0⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨e1, he1⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨e2, he2⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨e3, he3⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hSGT := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (incCtx C.input.pub ch)
      rw [← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hASh₁ hASh₂
      rw [← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hHSh₁ hHSh₂
      obtain ⟨_, _, _, _, hSlotsEq, ⟨hMq, hMp, hMCols⟩, ⟨hAg, hAp, hACols⟩, ⟨hHg, hHp, hHCols⟩, ⟨hTg, hTp, hTCols⟩⟩ :=
        encodeInJPure_inj (jInStageGeom C.input) C.input.ed 6
          hGF.1 hGF.2.1 hGF.2.2.1 hGF.2.2.2.1 hGF.2.2.2.2.1
          (by rw [hGF.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.1])
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
          e0 e1 e2 e3 he0 he1 he2 he3 rfl rfl rfl rfl
          (hslLen₁.trans hSGT.2.2.symm) (hslLen₂.trans hSGT.2.2.symm)
          (slotProofShape_zip_of_idx hSGT.1 hSGT.2.1 hGF.2.2.1 (hslLen₁.trans hSGT.2.2.symm) hsh₁)
          (slotProofShape_zip_of_idx hSGT.1 hSGT.2.1 hGF.2.2.1 (hslLen₂.trans hSGT.2.2.symm) hsh₂)
          hMSh₁ hMSh₂ hASh₁ hASh₂ hHSh₁ hHSh₂ hTSh₁ hTSh₂
          (hconOf hProv1.2.2.2.1) (hconOf hProv2.2.2.2.1)
          (hconOf hProv1.2.2.2.2.2.2.2.1) (hconOf hProv2.2.2.2.2.2.2.2.1)
          (hconOf hProv1.2.2.2.2.2.2.2.2.2.2.2.1) (hconOf hProv2.2.2.2.2.2.2.2.2.2.2.2.1)
          (hconOf hTProv1.2.2.2.1) (hconOf hTProv2.2.2.2.1)
          henc₁ (hfEq ▸ henc₂)
      -- Apply ownedSlotsFixedProg_ptAt_det!
      have hOs₁' : (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) before₁.owner.sourceSeal.prepared .inC
          Fp2.zero Fp2.zero Fp2.zero 4 true 0 cur0₁).res H v (b2 + treePtLen (.inl .inH) + 3) = (some (sps₁, cur₁'), trSl₁) := by
        rw [← hIncAct]; exact hOs₁
      have hOs₂' : (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch) before₂.owner.sourceSeal.prepared .inC
          Fp2.zero Fp2.zero Fp2.zero 4 true 0 cur0₂).res H v (b2 + treePtLen (.inl .inH) + 3) = (some (sps₂, cur₂'), trSl₂) := by
        rw [← hIncAct]; exact hOs₂
      obtain ⟨hCurDet, hTrSlEq, hSlPt⟩ :=
        ownedSlotsFixedProg_ptAt_det Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch)
          before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
          H v 4 0 (b2 + treePtLen (.inl .inH) + 3) hCur0 hOs₁' hOs₂' hSlotsEq
      -- Apply openMAHFixedProg_ptAt_det!
      obtain ⟨hTrMEq, hMpos₁, hMpos₂, hMc₁, hMc₂, hApos₁, hApos₂, hAc₁, hAc₂, hHpos₁, hHpos₂, hHc₁, hHc₂, hMAHPt⟩ :=
        openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4 (by decide)
          (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₂.input.m s₁.input.a s₂.input.a (s₁.input.h ch) (s₂.input.h ch)
          treeM treeM treeA treeA treeH treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim
          hCurDet.tr H v b3 hMAH₁ hMAH₂ hMq hMp hAg hAp hHg hHp
      -- Apply openingAuditFixedProg_ptAt_det for TE!
      obtain ⟨hTrTEq, hTpos₁, hTpos₂, hTc₁, hTc₂, hTokPt⟩ :=
        openingAuditFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 (by decide)
          shdP_epOpenGeom s₁.token s₂.token treeTok treeTok true true _ _ _ _
          (congrArg Tr.state hTrMEq) (congrArg Tr.counter hTrMEq) H v (b3 + 338) hTok₁ hTok₂ hTg hTp
      -- Return RunStateDetEq, tags, trEq, opened TE cols, and whole-stage ptAt equality!
      refine ⟨⟨rfl, hTrTEq, hbefore.binding, congrArg some hbefore.srcRoot,
          by dsimp only [stateAfter]; rw [hCurDet.pairNext, hCurDet.census],
          hCurDet.pairNext, hCurSh.pairs.2, censusCan_of_shapeEq hCurSh.census, hbefore.srcRoot⟩, rfl, hTrTEq, ?_, ?_⟩
      · intro p hp
        unfold jOpenedCols at hp; dsimp only at hp; rw [← hb3Eq] at hp
        obtain ⟨hc, hs⟩ := opened_table_col_eq hTpos₁ hTpos₂ hTc₁ hTc₂ hTCols p.val hp
        rw [hSaltT₁ p, hSaltT₂ p] at hs
        exact ⟨hc, hs⟩
      · unfold jIncFixedProg jIncFixedProgGen
        refine ptAt_andThen_congr H v rfl
          (jIncBindProg_ptLen Lq hL20 C before₁) (jIncBindProg_ptLen Lq hL20 C before₂)
          hB.symm hB₂.symm (fun _ => hBindPt) (fun _ => ?_)
        refine ptAt_andThen_congr H v rfl
          (jIncAMHeadProg_ptLen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ tBind)
          (jIncAMHeadProg_ptLen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ tBind)
          hAM₁.symm hAM₂.symm (fun _ => ?_) (fun _ => ?_)
        · unfold jIncAMHeadProg
          refine ptAt_andThen_congr H v rfl
            (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inA) s₁.input.a)
            (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inA) s₂.input.a)
            (commitTableFixedProg_res Lq hL20 cs₁ (.inl .inA) s₁.input.a H v b1).symm
            (commitTableFixedProg_res Lq hL20 cs₂ (.inl .inA) s₂.input.a H v b1).symm
            (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl .inA) s₁.input.a s₂.input.a H v b1 j fun p hp => by
              have hv := hVisA p hp; unfold jOpenedCols at hv; dsimp only at hv; rw [← hb3Eq] at hv
              obtain ⟨hc, hs⟩ := opened_table_col_eq hApos₁ hApos₂ hAc₁ hAc₂ hACols p.val hv
              rw [hSaltA₁ p, hSaltA₂ p] at hs; exact ⟨hc, hs⟩)
            (fun _ => ?_)
          refine ptAt_andThen_congr H v rfl
            (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl (.segM ⟨0, by decide⟩)) _)
            (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl (.segM ⟨0, by decide⟩)) _)
            (commitTableFixedProg_res Lq hL20 cs₁ (.inl (.segM ⟨0, by decide⟩)) _ H v (b1 + treePtLen (.inl .inA))).symm
            (commitTableFixedProg_res Lq hL20 cs₂ (.inl (.segM ⟨0, by decide⟩)) _ H v (b1 + treePtLen (.inl .inA))).symm
            (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl (.segM ⟨0, by decide⟩)) _ _ H v (b1 + treePtLen (.inl .inA)) j fun p hp => by
              have hv := hVisM p hp; unfold jOpenedCols at hv; dsimp only at hv; rw [← hb3Eq] at hv
              obtain ⟨hc, hs⟩ := opened_mask_col_eq hMpos₁ hMpos₂ hMc₁ hMc₂ hMCols p.val hv
              rw [hSaltM₁ p, hSaltM₂ p] at hs; exact ⟨hc, hs⟩)
            (fun _ => rfl)
        · dsimp only
          rw [← hActEq]
          refine ptAt_andThen_congr H v rfl
            (jIncSlotsProg_ptLen Lq hL20 cs₁ (.inl .inH) C hInStg s₁ before₁ incAct treeA.getRoot treeM.getRoot ch tCh)
            (jIncSlotsProg_ptLen Lq hL20 cs₂ (.inl .inH) C hInStg s₂ before₂ incAct treeA.getRoot treeM.getRoot ch tCh)
            hSl₁.symm hSl₂.symm (fun _ => ?_) (fun _ => ?_)
          · unfold jIncSlotsProg
            refine ptAt_andThen_congr H v rfl
              (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inH) (s₁.input.h ch))
              (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inH) (s₂.input.h ch))
              ((commitTableFixedProg_res Lq hL20 cs₁ (.inl .inH) (s₁.input.h ch) H v b2).trans htreeH.symm).symm
              ((commitTableFixedProg_res Lq hL20 cs₂ (.inl .inH) (s₂.input.h ch) H v b2).trans htreeH.symm).symm
              (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl .inH) (s₁.input.h ch) (s₂.input.h ch) H v b2 j fun p hp => by
                have hv := hVisH p hp; unfold jOpenedCols at hv; dsimp only at hv; rw [← hb3Eq] at hv
                obtain ⟨hc, hs⟩ := opened_table_col_eq hHpos₁ hHpos₂ hHc₁ hHc₂ hHCols p.val hv
                rw [hSaltH₁ ch p, hSaltH₂ ch p] at hs; exact ⟨hc, hs⟩)
              (fun _ => ?_)
            refine ptAt_andThen_congr H v rfl
              (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)
              (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)
              (by rw [trAbsOpsFixedProg_res]; rfl : tH = _)
              (by rw [trAbsOpsFixedProg_res]; rfl : tH = _)
              (fun _ => rfl) (fun _ => ?_)
            have hIncActRaw := hIncAct
            dsimp only [incAct] at hIncActRaw
            rw [hIncAct, hIncActRaw]
            dsimp only [cur0₁, cur0₂, head] at hSlPt
            exact ptAt_andThen_ret_congr H v
              (ownedSlotsFixedProg_ptLen Lq hL20 (C.input.bp (incCtx C.input.pub ch))
                (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch)
                before₁.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 true 0
                (slotStart ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩ before₁.owner.pairs before₁.joint.census))
              (ownedSlotsFixedProg_ptLen Lq hL20 (C.input.bp (incCtx C.input.pub ch))
                (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch)
                before₂.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 true 0
                (slotStart ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩ before₂.owner.pairs before₂.joint.census))
              (hSlPt j)
          · unfold jIncOpenEndProg
            dsimp only
            rw [hcM, hcA, hcH]
            refine ptAt_andThen_congr H v rfl
              (ptLen_cast openMAH_inc_len (openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
              (ptLen_cast openMAH_inc_len (openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
              hMAH₁.symm hMAH₂.symm (fun _ => hMAHPt j) (fun _ => ?_)
            refine ptAt_andThen_congr H v rfl
              (ptLen_cast tokAudit_len (openingAuditFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _))
              (ptLen_cast tokAudit_len (openingAuditFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _))
              hTok₁.symm hTok₂.symm (fun _ => hTokPt j) (fun _ => ?_)
            exact ptAt_andThen_congr H v rfl
              (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
              (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
              (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (b3 + 338 + 73)).symm
              (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (b3 + 338 + 73)).symm
              (fun _ => by rw [hTrTEq]) (fun _ => ptAt_ret_congr H v _ _ _ _)

end IncDet

/-! ## 4. Interior Blocks (`jBlkFixedProg`, `jBlkChainFixedProg`) & Stage `OUT-C` `ptAt` Determinism -/

section BlkAndOutcDet

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Interior Block `k` accepting `ptAt` determinism + next `RunStateDetEq`!** -/
theorem jBlkFixedProg_ptAt_det {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (P0 : ShieldInstance)
    (s₁ s₂ : NativeSample) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂) (k : Fin blocks)
    (hSaltM₁ : ∀ p : Fin (2 ^ 12), (s₁.middle k).mask.salts p.val = jLeafSalt cs₁ ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), p⟩)
    (hSaltM₂ : ∀ p : Fin (2 ^ 12), (s₂.middle k).mask.salts p.val = jLeafSalt cs₂ ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), p⟩)
    (hSaltA₁ : ∀ p : Fin (2 ^ 21), (s₁.middle k).aSalt p.val = jLeafSalt cs₁ ⟨.inr (.blkA k), p⟩)
    (hSaltA₂ : ∀ p : Fin (2 ^ 21), (s₂.middle k).aSalt p.val = jLeafSalt cs₂ ⟨.inr (.blkA k), p⟩)
    (hSaltH₁ : ∀ p : Fin (2 ^ 21), (s₁.middle k).hSalt p.val = jLeafSalt cs₁ ⟨.inr (.blkH k), p⟩)
    (hSaltH₂ : ∀ p : Fin (2 ^ 21), (s₂.middle k).hSalt p.val = jLeafSalt cs₂ ⟨.inr (.blkH k), p⟩)
    (hSalt2₁ : ∀ p : Fin (2 ^ 18), (s₁.middle k).tower.firstSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW2 k), p⟩)
    (hSalt2₂ : ∀ p : Fin (2 ^ 18), (s₂.middle k).tower.firstSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW2 k), p⟩)
    (hSalt3₁ : ∀ p : Fin (2 ^ 15), (s₁.middle k).tower.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW3 k), p⟩)
    (hSalt3₂ : ∀ p : Fin (2 ^ 15), (s₂.middle k).tower.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW3 k), p⟩)
    (hSalt4₁ : ∀ p : Fin (2 ^ 16), (s₁.middle k).tower.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW4 k), p⟩)
    (hSalt4₂ : ∀ p : Fin (2 ^ 16), (s₂.middle k).tower.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW4 k), p⟩)
    (hSaltBM₁ : ∀ p : Fin (2 ^ 16), (s₁.middle k).tower.base.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkBaseMask k), p⟩)
    (hSaltBM₂ : ∀ p : Fin (2 ^ 16), (s₂.middle k).tower.base.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkBaseMask k), p⟩)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateDetEq before₁ before₂)
    (ws : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (j : ℕ)
    {st₁' st₂' : WireRun.RunState Committed} {f₁ f₂ : Frame} {tag₁ tag₂ : Dig} {tr₁' tr₂' : Tr}
    (hr₁ : (jBlkFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) (shieldBad P0) s₁ k true before₁ ws).res H v (jBlkBase + jBlkLen * k.val) =
      (some (st₁', f₁, tag₁), tr₁'))
    (hr₂ : (jBlkFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) (shieldBad P0) s₂ k true before₂ ws).res H v (jBlkBase + jBlkLen * k.val) =
      (some (st₂', f₂, tag₂), tr₂'))
    (hfEq : f₁ = f₂)
    (hVisA : ∀ p : Fin (2 ^ 21), j = jTreeBase (.inr (.blkA k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkA k)))
    (hVisM : ∀ p : Fin (2 ^ 12), j = jTreeBase (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + p.val →
      p.val ∈ jOpenedCols v (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)))
    (hVisH : ∀ p : Fin (2 ^ 21), j = jTreeBase (.inr (.blkH k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkH k)))
    (hVis2 : ∀ p : Fin (2 ^ 18), j = jTreeBase (.inr (.blkW2 k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkW2 k)))
    (hVis3 : ∀ p : Fin (2 ^ 15), j = jTreeBase (.inr (.blkW3 k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkW3 k)))
    (hVis4 : ∀ p : Fin (2 ^ 16), j = jTreeBase (.inr (.blkW4 k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkW4 k)))
    (hVisBM : ∀ p : Fin (2 ^ 16), j = jTreeBase (.inr (.blkBaseMask k)) + p.val → p.val ∈ jOpenedCols v (.inr (.blkBaseMask k))) :
    RunStateDetEq st₁' st₂' ∧ tag₁ = tag₂ ∧ tr₁' = tr₂' ∧
    (jBlkFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) (shieldBad P0) s₁ k true before₁ ws).ptAt H v (jBlkBase + jBlkLen * k.val) j =
      (jBlkFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) (shieldBad P0) s₂ k true before₂ ws).ptAt H v (jBlkBase + jBlkLen * k.val) j := by
  set C := shieldConfigR lrV2 P0
  set bad := shieldBad P0
  have hBlkStg := shieldConfigR_blk_stgSame P0
  have hGF := blkGeom_facts P0 k
  have hSlot1 := algorithmsR_slot_invariants C s₁
  have hSlot2 := algorithmsR_slot_invariants C s₂
  let tidA : JTreeId := .inr (.blkA k)
  let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
  let tidH : JTreeId := .inr (.blkH k)
  let base := jBlkBase + jBlkLen * k.val
  let b1 := base + jBlkCommitAMLen tidA tidM
  let b2 := b1 + jBlkDrawHLen tidH
  let bEnd := b2 + 1373
  have hb2Eq : b2 = jBlkBodyBase k := rfl
  -- Stage 1: jBlkCommitAMProg
  let tStage : Tr := ⟨v (base + 2 - 1), before₁.transcript.counter, JTrTag.stage.key⟩
  obtain ⟨treeA, htreeA⟩ : ∃ x : MerkleLevels (jTreeDepth tidA), x = levelsOfV v (jTreeDepth tidA) (base + 2) := ⟨_, rfl⟩
  obtain ⟨treeM, htreeM⟩ : ∃ x : MerkleLevels 12, x = levelsOfV v (jTreeDepth tidM) (base + 2 + treePtLen tidA) := ⟨_, rfl⟩
  let odA₁ : OracleData := ⟨jBlkFirstGeo.a, treeA.getRoot,
    (physicalRows jBlkFirstGeo.a jBlkFirstGeo.a.maskWords (blkSrcA (s₁.middle k))).map (fun r => encodeCoeffRow jBlkFirstGeo.a r.1 r.2),
    (s₁.middle k).aSalt, merkleLevelsToArrays treeA⟩
  let odA₂ : OracleData := ⟨jBlkFirstGeo.a, treeA.getRoot,
    (physicalRows jBlkFirstGeo.a jBlkFirstGeo.a.maskWords (blkSrcA (s₂.middle k))).map (fun r => encodeCoeffRow jBlkFirstGeo.a r.1 r.2),
    (s₂.middle k).aSalt, merkleLevelsToArrays treeA⟩
  have hOdA₁ : OracleWell jBlkFirstGeo.a odA₁ v (base + 2) := by
    have h := commitTowerTreeFixedProg_res_well Lq hL20 cs₁ tidA jBlkFirstGeo.a rfl jBlkFirstGeo.a.maskWords
      (blkSrcA (s₁.middle k)) (s₁.middle k).aSalt H v (base + 2)
    rw [commitTowerTreeFixedProg_res, ← htreeA] at h; exact h
  have hOdA₂ : OracleWell jBlkFirstGeo.a odA₂ v (base + 2) := by
    have h := commitTowerTreeFixedProg_res_well Lq hL20 cs₂ tidA jBlkFirstGeo.a rfl jBlkFirstGeo.a.maskWords
      (blkSrcA (s₂.middle k)) (s₂.middle k).aSalt H v (base + 2)
    rw [commitTowerTreeFixedProg_res, ← htreeA] at h; exact h
  have hAMRes₁ : (jBlkCommitAMProg Lq hL20 cs₁ tidA tidM C s₁ k before₁).res H v base = (tStage, odA₁, treeM) := by
    unfold jBlkCommitAMProg
    rw [PProg.res_andThen H v _ _ 2 base (trAbsOpsFixedProg_ptLen Lq hL20 .stage before₁.transcript _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ (treePtLen tidA) (base + 2) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidA _ _ _ _),
        commitTowerTreeFixedProg_res, ← htreeA,
        PProg.res_andThen H v _ _ (treePtLen tidM) (base + 2 + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _),
        commitTableFixedProg_res, ← htreeM]
    have hne : jStagePairs k.val (C.blockDigest k.val) ≠ [] := by simp [jStagePairs]
    have hlen2 : (jStagePairs k.val (C.blockDigest k.val)).length = 2 := rfl
    simp only [hne, hlen2, ↓reduceIte, PProg.res]
    rfl
  have hAMRes₂ : (jBlkCommitAMProg Lq hL20 cs₂ tidA tidM C s₂ k before₂).res H v base = (tStage, odA₂, treeM) := by
    unfold jBlkCommitAMProg
    rw [PProg.res_andThen H v _ _ 2 base (trAbsOpsFixedProg_ptLen Lq hL20 .stage before₂.transcript _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ (treePtLen tidA) (base + 2) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidA _ _ _ _),
        commitTowerTreeFixedProg_res, ← htreeA,
        PProg.res_andThen H v _ _ (treePtLen tidM) (base + 2 + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _),
        commitTableFixedProg_res, ← htreeM, ← hbefore.transcript]
    have hne : jStagePairs k.val (C.blockDigest k.val) ≠ [] := by simp [jStagePairs]
    have hlen2 : (jStagePairs k.val (C.blockDigest k.val)).length = 2 := rfl
    simp only [hne, hlen2, ↓reduceIte, PProg.res]
    rfl
  -- Stage 2: jBlkDrawHProg
  let bga := bgaOfList ((List.range 3).map fun i => challengeFp2Of (v (b1 + 7 + i)))
  let tH : Tr := ⟨v (b1 + 7 + 3 + treePtLen tidH + 6 - 1), tStage.counter + UInt64.ofNat 3, JTrTag.stage.key⟩
  obtain ⟨treeH, htreeH⟩ : ∃ x : MerkleLevels (jTreeDepth tidH), x = levelsOfV v (jTreeDepth tidH) (b1 + 7 + 3) := ⟨_, rfl⟩
  let odH₁ : OracleData := ⟨jBlkFirstGeo.h, treeH.getRoot,
    (physicalRows jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s₁.middle k) bga)).map (fun r => encodeCoeffRow jBlkFirstGeo.h r.1 r.2),
    (s₁.middle k).hSalt, merkleLevelsToArrays treeH⟩
  let odH₂ : OracleData := ⟨jBlkFirstGeo.h, treeH.getRoot,
    (physicalRows jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s₂.middle k) bga)).map (fun r => encodeCoeffRow jBlkFirstGeo.h r.1 r.2),
    (s₂.middle k).hSalt, merkleLevelsToArrays treeH⟩
  have hOdH₁ : OracleWell jBlkFirstGeo.h odH₁ v (b1 + 7 + 3) := by
    have h := commitTowerTreeFixedProg_res_well Lq hL20 cs₁ tidH jBlkFirstGeo.h rfl jBlkFirstGeo.uWords
      (blkSrcH (s₁.middle k) bga) (s₁.middle k).hSalt H v (b1 + 7 + 3)
    rw [commitTowerTreeFixedProg_res, ← htreeH] at h; exact h
  have hOdH₂ : OracleWell jBlkFirstGeo.h odH₂ v (b1 + 7 + 3) := by
    have h := commitTowerTreeFixedProg_res_well Lq hL20 cs₂ tidH jBlkFirstGeo.h rfl jBlkFirstGeo.uWords
      (blkSrcH (s₂.middle k) bga) (s₂.middle k).hSalt H v (b1 + 7 + 3)
    rw [commitTowerTreeFixedProg_res, ← htreeH] at h; exact h
  have hDrawRes₁ : (jBlkDrawHProg Lq hL20 cs₁ tidH s₁ k odA₁.root treeM.getRoot tStage).res H v b1 = (bga, odH₁, tH) := by
    unfold jBlkDrawHProg
    rw [PProg.res_andThen H v _ _ 7 b1 (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ 3 (b1 + 7) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _),
        trChallengeFp2VecKeyed_res,
        PProg.res_andThen H v _ _ (treePtLen tidH) (b1 + 7 + 3) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidH _ _ _ _),
        commitTowerTreeFixedProg_res, ← htreeH,
        PProg.res_andThen H v _ _ 6 (b1 + 7 + 3 + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _),
        trAbsOpsFixedProg_res]
    have hneA : jRootAPairs odA₁.root treeM.getRoot ≠ [] := by simp [jRootAPairs]
    have hneH : jRootHPairs treeH.getRoot ≠ [] := by simp [jRootHPairs, srcPairs]
    have hlenH : (jRootHPairs treeH.getRoot).length = 6 := rfl
    have hne3 : (3 : ℕ) ≠ 0 := by decide
    simp only [hneA, hneH, hlenH, hne3, ↓reduceIte, PProg.res]
    rfl
  have hDrawRes₂ : (jBlkDrawHProg Lq hL20 cs₂ tidH s₂ k odA₂.root treeM.getRoot tStage).res H v b1 = (bga, odH₂, tH) := by
    unfold jBlkDrawHProg
    rw [PProg.res_andThen H v _ _ 7 b1 (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ 3 (b1 + 7) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _),
        trChallengeFp2VecKeyed_res,
        PProg.res_andThen H v _ _ (treePtLen tidH) (b1 + 7 + 3) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidH _ _ _ _),
        commitTowerTreeFixedProg_res, ← htreeH,
        PProg.res_andThen H v _ _ 6 (b1 + 7 + 3 + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _),
        trAbsOpsFixedProg_res]
    have hneA : jRootAPairs odA₂.root treeM.getRoot ≠ [] := by simp [jRootAPairs]
    have hneH : jRootHPairs treeH.getRoot ≠ [] := by simp [jRootHPairs, srcPairs]
    have hlenH : (jRootHPairs treeH.getRoot).length = 6 := rfl
    have hne3 : (3 : ℕ) ≠ 0 := by decide
    simp only [hneA, hneH, hlenH, hne3, ↓reduceIte, PProg.res]
    rfl
  unfold jBlkFixedProg jBlkFixedProgGen at hr₁ hr₂
  have hr₁ := res_andThen_of_eq (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k before₁) hAMRes₁ hr₁
  have hr₂ := res_andThen_of_eq (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k before₂) hAMRes₂ hr₂
  dsimp only at hr₁ hr₂
  have hr₁ := res_andThen_of_eq (jBlkDrawHProg_ptLen Lq hL20 cs₁ tidH s₁ k _ _ _) hDrawRes₁ hr₁
  have hr₂ := res_andThen_of_eq (jBlkDrawHProg_ptLen Lq hL20 cs₂ tidH s₂ k _ _ _) hDrawRes₂ hr₂
  dsimp only at hr₁ hr₂
  have hcM : ∀ (h : MerkleLevels (jTreeDepth tidM) = MerkleLevels 12), cast h treeM = treeM := fun _ => rfl
  rw [hcM] at hr₁ hr₂
  have hBlkActEq :
      (true && decide (before₁.cursor = .block k ∧ before₁.root = some before₁.owner.sourceSeal.root) &&
        (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
        (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h bga)).isSome && !bad k bga) =
      (true && decide (before₂.cursor = .block k ∧ before₂.root = some before₂.owner.sourceSeal.root) &&
        (BlockSources.packSource BlockSources.shieldA (s₂.middle k).a).isSome &&
        (BlockSources.packSource BlockSources.shieldH ((s₂.middle k).h bga)).isSome && !bad k bga) := by
    rw [hbefore.cursor, hbefore.root, hbefore.srcRoot, hs₁.blkPackA k, hs₂.blkPackA k, hs₁.blkPackH k bga, hs₂.blkPackH k bga]
  set blkAct := true && decide (before₁.cursor = .block k ∧ before₁.root = some before₁.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h bga)).isSome && !bad k bga
  rw [← hBlkActEq] at hr₂
  -- Stage 3: jBlkBodyProg
  let cur0₁ : SlotCursor := ⟨[], {}, [], tH, before₁.owner.pairs, before₁.joint.census⟩
  let cur0₂ : SlotCursor := ⟨[], {}, [], tH, before₂.owner.pairs, before₂.joint.census⟩
  have hCur0 : CursorDetEq cur0₁ cur0₂ :=
    ⟨rfl, rfl, rfl, rfl, congrArg JRunInterface.JointProgress.census hbefore.joint, hbefore.pairNext⟩
  have hCur0Sh : CursorShapeEq cur0₁ cur0₂ :=
    emptyCursor_shapeEq ⟨hbefore.pairNext, hbefore.pairsUnread⟩
      (congrArg JRunInterface.JointProgress.census hbefore.joint) hbefore.censusCan
  have h1258 : slotsFixedLen (C.middle k) 0 23 = 1258 := by
    rw [slotsFixedLen_of_stgSame (hBlkStg k)]; exact slotsFixedLen_cBlkP
  obtain ⟨oSl₁, trSl₁, hOs₁⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) before₁.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 blkAct 0 cur0₁).res H v b2)
  obtain ⟨oSl₂, trSl₂, hOs₂⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) before₂.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 blkAct 0 cur0₂).res H v b2)
  let cur1₁ : SlotCursor := match (generalizing := false) oSl₁ with | some (_, cur') => cur' | none => ⟨[], {}, [], trSl₁, before₁.owner.pairs, before₁.joint.census⟩
  let cur1₂ : SlotCursor := match (generalizing := false) oSl₂ with | some (_, cur') => cur' | none => ⟨[], {}, [], trSl₂, before₂.owner.pairs, before₂.joint.census⟩
  obtain ⟨mo₁, trM₁, hM₁⟩ := mk_prod_ex ((zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (oSl₁.isSome && decide ((cur1₁.acc.fs ++ cur1₁.acc.hostFs).length = (C.middle k).nFunctionals))
      (s₁.middle k).mask 23 treeM (cur1₁.acc.fs ++ cur1₁.acc.hostFs) cur1₁.tr).res H v (b2 + 1258))
  obtain ⟨mo₂, trM₂, hM₂⟩ := mk_prod_ex ((zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (oSl₂.isSome && decide ((cur1₂.acc.fs ++ cur1₂.acc.hostFs).length = (C.middle k).nFunctionals))
      (s₂.middle k).mask 23 treeM (cur1₂.acc.fs ++ cur1₂.acc.hostFs) cur1₂.tr).res H v (b2 + 1258))
  have hB₁ : (jBlkBodyProg Lq hL20 C s₁ k before₁ blkAct bga treeM tH).res H v b2 = (oSl₁, mo₁, trM₁) := by
    unfold jBlkBodyProg
    refine res_andThen_intro (ptLen_cast h1258 (ownedSlotsFixedProg_ptLen Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
      (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k)
      before₁.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 blkAct 0 cur0₁)) hOs₁ ?_
    dsimp only
    cases oSl₁ <;> (
      dsimp only [cur1₁] at hM₁
      exact res_andThen_intro (ptLen_cast blkMask_len (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _)) hM₁ rfl)
  have hB₂ : (jBlkBodyProg Lq hL20 C s₂ k before₂ blkAct bga treeM tH).res H v b2 = (oSl₂, mo₂, trM₂) := by
    unfold jBlkBodyProg
    refine res_andThen_intro (ptLen_cast h1258 (ownedSlotsFixedProg_ptLen Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
      (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k)
      before₂.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 blkAct 0 cur0₂)) hOs₂ ?_
    dsimp only
    cases oSl₂ <;> (
      dsimp only [cur1₂] at hM₂
      exact res_andThen_intro (ptLen_cast blkMask_len (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _)) hM₂ rfl)
  have hr₁ := res_andThen_of_eq (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₁ k before₁ blkAct bga treeM tH) hB₁ hr₁
  have hr₂ := res_andThen_of_eq (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₂ k before₂ blkAct bga treeM tH) hB₂ hr₂
  dsimp only at hr₁ hr₂
  -- Stage 4: jBlkEndProg
  unfold jBlkEndProg at hr₁ hr₂; dsimp only at hr₁ hr₂
  let ca₁ : Committed := ⟨blkSrcA (s₁.middle k), odA₁⟩
  let ca₂ : Committed := ⟨blkSrcA (s₂.middle k), odA₂⟩
  let ch₁ : Committed := ⟨blkSrcH (s₁.middle k) bga, odH₁⟩
  let ch₂ : Committed := ⟨blkSrcH (s₂.middle k) bga, odH₂⟩
  obtain ⟨tb₁, trT₁, hTow₁, hr₁⟩ := res_andThen_ex (blockTowerFixedProg_ptLen_resIndepH hL20 cs₁ k ca₁ ch₁ _ trM₁ (s₁.middle k).tower).1 hr₁
  obtain ⟨tb₂, trT₂, hTow₂, hr₂⟩ := res_andThen_ex (blockTowerFixedProg_ptLen_resIndepH hL20 cs₂ k ca₂ ch₂ _ trM₂ (s₂.middle k).tower).1 hr₂
  have hr₁ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (bEnd + blkTowerLen k)) hr₁
  have hr₂ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (bEnd + blkTowerLen k)) hr₂
  dsimp only [PProg.res, jBlkAssemble] at hr₁ hr₂
  cases oSl₁ with | none => cases hr₁ | some pSl₁ =>
  cases oSl₂ with | none => cases hr₂ | some pSl₂ =>
  obtain ⟨sps₁, cur₁'⟩ := pSl₁; obtain ⟨sps₂, cur₂'⟩ := pSl₂
  dsimp only at hr₁ hr₂ hTow₁ hTow₂
  let src₁ : ZK60.B6b.TowerExec.BlockSrc :=
    match openingInput BlockSources.mapShieldClaims cur₁'.acc.claims.a (cur₁'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
    | .ok (src0, _, _) => src0 | .error _ => ⟨[], [], false⟩
  let src₂ : ZK60.B6b.TowerExec.BlockSrc :=
    match openingInput BlockSources.mapShieldClaims cur₂'.acc.claims.a (cur₂'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
    | .ok (src0, _, _) => src0 | .error _ => ⟨[], [], false⟩
  have hTow₁ : (blockTowerFixedProg Lq hL20 cs₁ k ca₁ ch₁ src₁ trM₁ (s₁.middle k).tower).res H v bEnd = (tb₁, trT₁) := hTow₁
  have hTow₂ : (blockTowerFixedProg Lq hL20 cs₂ k ca₂ ch₂ src₂ trM₂ (s₂.middle k).tower).res H v bEnd = (tb₂, trT₂) := hTow₂
  split_ifs at hr₁ with hCond₁
  case neg => cases hr₁
  split_ifs at hr₂ with hCond₂
  case neg => cases hr₂
  split at hr₁
  case h_2 => cases hr₁
  case h_1 fr₁ henc₁ =>
    split at hr₂
    case h_2 => cases hr₂
    case h_1 fr₂ henc₂ =>
      obtain ⟨hOpt₁, rfl⟩ := Prod.mk.inj hr₁
      obtain ⟨hOpt₂, rfl⟩ := Prod.mk.inj hr₂
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₁)
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₂)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond₁ hCond₂
      have hBlkActT : blkAct = true := hCond₁.1.1.1.1.1.1
      have hFsLen₁ : (cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals := hCond₁.1.1.2
      have hFsLen₂ : (cur₂'.acc.fs ++ cur₂'.acc.hostFs).length = (C.middle k).nFunctionals := hCond₂.1.1.2
      -- Slot shapes & MaskOpenShape
      have hSlSh := ownedSlotsFixedProg_res_shape hL20
        (C.middle k) (C.middle k) (blockParamsShapeEq_refl _) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
        ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k)
        before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
        (fun s hist dr => by generalize (atLog (C.middle k) (C.middle k).endpointLogN).define s hist dr = d; cases d with | error _ => trivial | ok df => exact slotDefShapeEq_refl df)
        (hSlot1.2.2.2.1 k) (hSlot2.2.2.2.1 k) (hSlot1.2.2.2.2.1 k) (hSlot2.2.2.2.2.1 k)
        (hSlot1.2.2.2.2.2.1 k) (hSlot2.2.2.2.2.2.1 k)
        H v 23 0 b2 blkAct hCur0Sh
      rw [hOs₁, hOs₂] at hSlSh; dsimp only at hSlSh
      obtain ⟨_, _, hslLen₁, hslLen₂, hsh₁, hsh₂, hCurSh⟩ := hSlSh
      have hM₁' : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij true
          (s₁.middle k).mask 23 treeM (cur₁'.acc.fs ++ cur₁'.acc.hostFs) cur₁'.tr).res H v (b2 + 1258) = (mo₁, trM₁) := by
        simpa only [cur1₁, Option.isSome_some, hFsLen₁, decide_true, Bool.and_true] using hM₁
      have hM₂' : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij true
          (s₂.middle k).mask 23 treeM (cur₂'.acc.fs ++ cur₂'.acc.hostFs) cur₂'.tr).res H v (b2 + 1258) = (mo₂, trM₂) := by
        simpa only [cur1₂, Option.isSome_some, hFsLen₂, decide_true, Bool.and_true] using hM₂
      have hMSh₁ := (zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key shdP_U shdP_hbij (C.middle k).geom 23
        hGF.2.2.2.2.1 hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 true
        (s₁.middle k).mask treeM (cur₁'.acc.fs ++ cur₁'.acc.hostFs) cur₁'.tr H v (b2 + 1258))
      rw [hM₁'] at hMSh₁; have hm₁ := hMSh₁.2.2.2 rfl
      have hMSh₂ := (zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key shdP_U shdP_hbij (C.middle k).geom 23
        hGF.2.2.2.2.1 hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 true
        (s₂.middle k).mask treeM (cur₂'.acc.fs ++ cur₂'.acc.hostFs) cur₂'.tr H v (b2 + 1258))
      rw [hM₂'] at hMSh₂; have hm₂ := hMSh₂.2.2.2 rfl
      have hMProv₁ := zkBMaskFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
        (s₁.middle k).mask (s₁.middle k).mask 23 treeM treeM _ _ rfl rfl H v (b2 + 1258) hM₁' hM₁' rfl rfl
      have hMProv₂ := zkBMaskFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
        (s₂.middle k).mask (s₂.middle k).mask 23 treeM treeM _ _ rfl rfl H v (b2 + 1258) hM₂' hM₂' rfl rfl
      have hconOf : ∀ {cols : List Column} {f : ℕ → List Fp} {g : ℕ → Dig},
          (∀ c ∈ cols, c.col = f c.j ∧ c.salt = g c.j) →
          ∀ a ∈ cols, ∀ b ∈ cols, a.j = b.j → a.col = b.col ∧ a.salt = b.salt :=
        fun h a ha b hb hab => by
          obtain ⟨h1, h2⟩ := h a ha; obtain ⟨h3, h4⟩ := h b hb
          rw [h1, h2, h3, h4, hab]; exact ⟨rfl, rfl⟩
      obtain ⟨ext, hext⟩ := hGF.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, hSlotsEq, ⟨hMq, hMp, hMCols⟩, hTowBytesEq⟩ :=
        encodeBlockJPure_inj (C.middle k).geom k ext hGF.2.2.2.1 hext
          (by rw [hGF.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.1])
          (hslLen₁.trans hGF.2.2.1.symm) (hslLen₂.trans hGF.2.2.1.symm)
          (slotProofShape_zip_of_idx hGF.1 hGF.2.1 hGF.2.2.2.1 (hslLen₁.trans hGF.2.2.1.symm) hsh₁)
          (slotProofShape_zip_of_idx hGF.1 hGF.2.1 hGF.2.2.2.1 (hslLen₂.trans hGF.2.2.1.symm) hsh₂)
          hm₁ hm₂ (hconOf hMProv₁.2.2.2.1) (hconOf hMProv₂.2.2.2.1)
          henc₁ (hfEq ▸ henc₂)
      -- ownedSlotsFixedProg_ptAt_det
      have hOs₁' : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
          ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) before₁.owner.sourceSeal.prepared (.block k.val)
          bga.1 bga.2.1 bga.2.2 23 true 0 cur0₁).res H v b2 = (some (sps₁, cur₁'), trSl₁) := by
        rw [← hBlkActT]; exact hOs₁
      have hOs₂' : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
          ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) before₂.owner.sourceSeal.prepared (.block k.val)
          bga.1 bga.2.1 bga.2.2 23 true 0 cur0₂).res H v b2 = (some (sps₂, cur₂'), trSl₂) := by
        rw [← hBlkActT]; exact hOs₂
      obtain ⟨hCurDet, hTrSlEq, hSlPt⟩ :=
        ownedSlotsFixedProg_ptAt_det Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
          ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k)
          before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
          H v 23 0 b2 hCur0 hOs₁' hOs₂' hSlotsEq
      -- zkBMaskFixedProg_ptAt_det
      obtain ⟨hTrMEq, hMpos₁, hMpos₂, hMc₁, hMc₂, hMPt⟩ :=
        zkBMaskFixedProg_ptAt_det Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
          (s₁.middle k).mask (s₂.middle k).mask 23 treeM treeM _ _
          (congrArg Tr.state hCurDet.tr) (congrArg Tr.counter hCurDet.tr) H v (b2 + 1258) hM₁' hM₂' hMq hMp
      -- blockTowerFixedProgGen_ptAt_det!
      have hSrcEq : src₁ = src₂ := by dsimp only [src₁, src₂]; rw [hCurDet.acc]
      have hTow₂' : (blockTowerFixedProgGen Lq hL20 cs₂ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
          ca₂ ch₂ src₁ trM₁ (s₂.middle k).tower).res H v bEnd = (tb₂, trT₂) := by
        rw [hSrcEq, hTrMEq]; exact hTow₂
      obtain ⟨hTrTEq, hAHOpen, hTowPt⟩ :=
        blockTowerFixedProgGen_ptAt_det Lq hL20 cs₁ cs₂ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
          rfl rfl rfl rfl ca₁ ca₂ ch₁ ch₂ (base + 2) (base + 2) (b1 + 7 + 3) (b1 + 7 + 3)
          (hs₁.blkSrcAOk k) (hs₂.blkSrcAOk k) (hs₁.blkSrcHOk k bga) (hs₂.blkSrcHOk k bga)
          src₁ trM₁ (s₁.middle k).tower (s₂.middle k).tower (hs₁.blkCoinsOk k) (hs₂.blkCoinsOk k)
          hSalt2₁ hSalt2₂ hSalt3₁ hSalt3₂ hSalt4₁ hSalt4₂ hSaltBM₁ hSaltBM₂ H v bEnd j
          hOdA₁ hOdA₂ hOdH₁ hOdH₂ rfl rfl hTow₁ hTow₂' hTowBytesEq
          (fun p hp => by
            have hv := hVis2 p (by rw [show jTreeBase (.inr (.blkW2 k)) = bEnd + blkTowerW2Off by unfold jTreeBase; dsimp only [bEnd]; rw [hb2Eq]]; exact hp)
            unfold jOpenedCols at hv; dsimp only at hv
            have hix : bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) + laterRungIdxOff ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) =
                jBlkBodyBase k + 1373 + blkTowerSuffixOff k + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + treePtLen (.inr (.blkW3 k)) + 1 := by
              rw [← hb2Eq]; unfold blkTowerSuffixOff laterRungIdxOff; dsimp only [bEnd]; omega
            rw [hix]; exact hv)
          (fun p hp => by
            have htb : jTreeBase (.inr (.blkW3 k)) = bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ := by
              unfold jTreeBase blkTowerSuffixOff; dsimp only [bEnd]; rw [hb2Eq]; omega
            have hv := hVis3 p (htb.symm ▸ hp)
            unfold jOpenedCols at hv; dsimp only at hv
            have hix : bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                laterRungIdxOff ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) =
                jBlkBodyBase k + 1373 + blkTowerSuffixOff k + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                  laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + treePtLen (.inr (.blkW4 k)) + 1 := by
              rw [← hb2Eq]; unfold blkTowerSuffixOff laterRungIdxOff; dsimp only [bEnd]; omega
            rw [hix]; exact hv)
          (fun p hp => by
            have htb : jTreeBase (.inr (.blkW4 k)) = bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) +
                laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ := by
              unfold jTreeBase blkTowerSuffixOff; dsimp only [bEnd]; rw [hb2Eq]; omega
            have hv := hVis4 p (htb.symm ▸ hp)
            unfold jOpenedCols at hv; dsimp only at hv
            have hix : bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + baseLineIdxOff (.inr (.blkBaseMask k)) =
                jBlkBodyBase k + 1373 + blkTowerSuffixOff k + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                  laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + treePtLen (.inr (.blkBaseMask k)) + 4 + 1 + 2 := by
              rw [← hb2Eq]; unfold blkTowerSuffixOff baseLineIdxOff; dsimp only [bEnd]; omega
            rw [hix]; exact hv)
          (fun p hp => by
            have htb : jTreeBase (.inr (.blkBaseMask k)) = bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) +
                laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) := by
              unfold jTreeBase blkTowerSuffixOff; dsimp only [bEnd]; rw [hb2Eq]; omega
            have hv := hVisBM p (htb.symm ▸ hp)
            unfold jOpenedCols at hv; dsimp only at hv
            have hix : bEnd + blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k)) + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + baseLineIdxOff (.inr (.blkBaseMask k)) =
                jBlkBodyBase k + 1373 + blkTowerSuffixOff k + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) +
                  laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + treePtLen (.inr (.blkBaseMask k)) + 4 + 1 + 2 := by
              rw [← hb2Eq]; unfold blkTowerSuffixOff baseLineIdxOff; dsimp only [bEnd]; omega
            rw [hix]; exact hv)
      -- Assemble RunStateDetEq, tags, trEq, and full block ptAt equality!
      refine ⟨⟨rfl, hTrTEq, hbefore.binding, hbefore.root,
          by dsimp only; rw [hCurDet.pairNext, hCurDet.census],
          hCurDet.pairNext, hCurSh.pairs.2, censusCan_of_shapeEq hCurSh.census, hbefore.srcRoot⟩, rfl, hTrTEq, ?_⟩
      unfold jBlkFixedProg jBlkFixedProgGen
      refine ptAt_andThen_congr H v rfl
        (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k before₁)
        (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k before₂)
        hAMRes₁.symm hAMRes₂.symm (fun _ => ?_) (fun _ => ?_)
      · unfold jBlkCommitAMProg
        refine ptAt_andThen_congr H v rfl
          (trAbsOpsFixedProg_ptLen Lq hL20 .stage before₁.transcript _ _)
          (trAbsOpsFixedProg_ptLen Lq hL20 .stage before₂.transcript _ _)
          (by rw [trAbsOpsFixedProg_res]; rfl : tStage = _)
          (by rw [trAbsOpsFixedProg_res, ← hbefore.transcript]; rfl : tStage = _)
          (fun _ => by rw [hbefore.transcript]) (fun _ => ?_)
        refine ptAt_andThen_congr H v rfl
          (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidA _ _ _ _)
          (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidA _ _ _ _)
          (commitTowerTreeFixedProg_res Lq hL20 cs₁ tidA _ _ _ _ H v (base + 2)).symm
          (commitTowerTreeFixedProg_res Lq hL20 cs₂ tidA _ _ _ _ H v (base + 2)).symm
          (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords _ _ _ _ H v (base + 2) j fun p hp => by
            have hv := hVisA p hp
            unfold jOpenedCols at hv; dsimp only at hv
            rw [← hb2Eq] at hv
            obtain ⟨hwa, hsa, _, _⟩ := hAHOpen p.val hv
            dsimp only [ca₁, ca₂, odA₁, odA₂] at hsa
            rw [hSaltA₁ p, hSaltA₂ p] at hsa; exact ⟨hwa, hsa⟩)
          (fun _ => ?_)
        exact ptAt_andThen_congr H v rfl
          (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _)
          (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _)
          (commitTableFixedProg_res Lq hL20 cs₁ tidM _ H v (base + 2 + treePtLen tidA)).symm
          (commitTableFixedProg_res Lq hL20 cs₂ tidM _ H v (base + 2 + treePtLen tidA)).symm
          (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidM _ _ H v (base + 2 + treePtLen tidA) j fun p hp => by
            have hVisM' := hVisM p (by
              have htb : jTreeBase tidM = base + 2 + treePtLen tidA := by
                unfold jTreeBase; dsimp only [tidM, tidA, base]
                rw [ite_eq_right (by omega), dite_eq_left (by have := k.isLt; omega)]
                simp
              rw [htb]; exact hp)
            have hposM : p.val ∈ idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (b2 + 1258 + 1 + 1 + (2 * 23 + 2) + 1 + i)) := by
              unfold jOpenedCols at hVisM'; dsimp only [tidM] at hVisM'
              rw [dite_eq_right (by omega), dite_eq_left (by have := k.isLt; omega)] at hVisM'
              have hkeq : (⟨k.val + 1 - 1, by have := k.isLt; omega⟩ : Fin blocks) = k := Fin.ext (by simp)
              rw [hkeq, ← hb2Eq] at hVisM'; exact hVisM'
            obtain ⟨hc, hs⟩ := opened_mask_col_eq hMpos₁ hMpos₂ hMc₁ hMc₂ hMCols p.val hposM
            rw [hSaltM₁ p, hSaltM₂ p] at hs; exact ⟨hc, hs⟩)
          (fun _ => ptAt_ret_congr H v _ _ _ _)
      · refine ptAt_andThen_congr H v rfl
          (jBlkDrawHProg_ptLen Lq hL20 cs₁ tidH s₁ k odA₁.root treeM.getRoot tStage)
          (jBlkDrawHProg_ptLen Lq hL20 cs₂ tidH s₂ k odA₂.root treeM.getRoot tStage)
          hDrawRes₁.symm hDrawRes₂.symm (fun _ => ?_) (fun _ => ?_)
        · unfold jBlkDrawHProg
          refine ptAt_andThen_congr H v rfl
            (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _)
            (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _)
            rfl rfl (fun _ => rfl) (fun _ => ?_)
          refine ptAt_andThen_congr H v rfl
            (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _)
            (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _)
            (trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 3 _ (b1 + 7)).symm
            (trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 3 _ (b1 + 7)).symm
            (fun _ => rfl) (fun _ => ?_)
          refine ptAt_andThen_congr H v rfl
            (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidH _ _ _ _)
            (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidH _ _ _ _)
            (commitTowerTreeFixedProg_res Lq hL20 cs₁ tidH _ _ _ _ H v (b1 + 7 + 3)).symm
            (commitTowerTreeFixedProg_res Lq hL20 cs₂ tidH _ _ _ _ H v (b1 + 7 + 3)).symm
            (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidH jBlkFirstGeo.h jBlkFirstGeo.uWords _ _ _ _ H v (b1 + 7 + 3) j fun p hp => by
              have hbp : j = jTreeBase tidH + p.val := by unfold jTreeBase; dsimp only [tidH, b1, base, tidA, tidM]; omega
              have hv := hVisH p hbp
              unfold jOpenedCols at hv; dsimp only at hv
              rw [← hb2Eq] at hv
              obtain ⟨_, _, hwh, hsh⟩ := hAHOpen p.val hv
              dsimp only [ch₁, ch₂, odH₁, odH₂] at hsh
              rw [hSaltH₁ p, hSaltH₂ p] at hsh; exact ⟨hwh, hsh⟩)
            (fun _ => ?_)
          exact ptAt_andThen_congr H v rfl
            (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)
            (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)
            rfl rfl (fun _ => rfl) (fun _ => ptAt_ret_congr H v _ _ _ _)
        · dsimp only
          have hBlkActDef :
              (true && decide (before₁.cursor = .block k ∧ before₁.root = some before₁.owner.sourceSeal.root) &&
                (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
                (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h bga)).isSome && !bad k bga) = blkAct := rfl
          rw [hcM, hBlkActDef, ← hBlkActEq]
          refine ptAt_andThen_congr H v rfl
            (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₁ k before₁ blkAct bga treeM tH)
            (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₂ k before₂ blkAct bga treeM tH)
            hB₁.symm hB₂.symm (fun _ => ?_) (fun _ => ?_)
          · unfold jBlkBodyProg
            rw [hBlkActT]
            dsimp only [cur0₁, cur0₂] at hOs₁' hOs₂' hSlPt
            refine ptAt_andThen_congr H v rfl
              (ptLen_cast h1258 (ownedSlotsFixedProg_ptLen Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
                (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k)
                before₁.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 true 0
                ⟨[], {}, [], tH, before₁.owner.pairs, before₁.joint.census⟩))
              (ptLen_cast h1258 (ownedSlotsFixedProg_ptLen Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
                (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k)
                before₂.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 true 0
                ⟨[], {}, [], tH, before₂.owner.pairs, before₂.joint.census⟩))
              hOs₁'.symm hOs₂'.symm (fun _ => hSlPt j) (fun _ => ?_)
            dsimp only
            have h1 : ((some (sps₁, cur₁')).isSome && decide ((cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals)) = true := by simp [hFsLen₁]
            have h2 : ((some (sps₂, cur₂')).isSome && decide ((cur₂'.acc.fs ++ cur₂'.acc.hostFs).length = (C.middle k).nFunctionals)) = true := by simp [hFsLen₂]
            rw [h1, h2]
            exact ptAt_andThen_ret_congr H v
              (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij true _ 23 _ _ _)
              (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij true _ 23 _ _ _)
              (hMPt j)
          · unfold jBlkEndProg
            dsimp only
            refine ptAt_andThen_congr H v rfl
              (blockTowerFixedProg_ptLen_resIndepH hL20 cs₁ k ca₁ ch₁ _ trM₁ (s₁.middle k).tower).1
              (blockTowerFixedProg_ptLen_resIndepH hL20 cs₂ k ca₂ ch₂ _ trM₂ (s₂.middle k).tower).1
              hTow₁.symm hTow₂.symm
              (fun _ => by
                rw [← hCurDet.acc, ← hTrMEq]
                exact hTowPt) (fun _ => ?_)
            exact ptAt_andThen_congr H v rfl
              (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
              (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
              (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (bEnd + blkTowerLen k)).symm
              (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (bEnd + blkTowerLen k)).symm
              (fun _ => by rw [hTrTEq]) (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- **26-block chain accepting `ptAt` determinism + next `RunStateDetEq`!** -/
theorem jBlkChainFixedProg_ptAt_det {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (P0 : ShieldInstance)
    (s₁ s₂ : NativeSample) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (hSaltM₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 12)), (s₁.middle k).mask.salts p.val = jLeafSalt cs₁ ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), p⟩)
    (hSaltM₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 12)), (s₂.middle k).mask.salts p.val = jLeafSalt cs₂ ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), p⟩)
    (hSaltA₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 21)), (s₁.middle k).aSalt p.val = jLeafSalt cs₁ ⟨.inr (.blkA k), p⟩)
    (hSaltA₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 21)), (s₂.middle k).aSalt p.val = jLeafSalt cs₂ ⟨.inr (.blkA k), p⟩)
    (hSaltH₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 21)), (s₁.middle k).hSalt p.val = jLeafSalt cs₁ ⟨.inr (.blkH k), p⟩)
    (hSaltH₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 21)), (s₂.middle k).hSalt p.val = jLeafSalt cs₂ ⟨.inr (.blkH k), p⟩)
    (hSalt2₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 18)), (s₁.middle k).tower.firstSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW2 k), p⟩)
    (hSalt2₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 18)), (s₂.middle k).tower.firstSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW2 k), p⟩)
    (hSalt3₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 15)), (s₁.middle k).tower.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW3 k), p⟩)
    (hSalt3₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 15)), (s₂.middle k).tower.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW3 k), p⟩)
    (hSalt4₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 16)), (s₁.middle k).tower.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkW4 k), p⟩)
    (hSalt4₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 16)), (s₂.middle k).tower.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkW4 k), p⟩)
    (hSaltBM₁ : ∀ (k : Fin blocks) (p : Fin (2 ^ 16)), (s₁.middle k).tower.base.salts p.val = jLeafSalt cs₁ ⟨.inr (.blkBaseMask k), p⟩)
    (hSaltBM₂ : ∀ (k : Fin blocks) (p : Fin (2 ^ 16)), (s₂.middle k).tower.base.salts p.val = jLeafSalt cs₂ ⟨.inr (.blkBaseMask k), p⟩)
    (H : QB Lq → Dig) (v : ℕ → Dig) (j : ℕ)
    (hVis : ∀ (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)), j = jTreeBase tid + p.val → p.val ∈ jOpenedCols v tid) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks)
      {before₁ before₂ : WireRun.RunState Committed} (_hbefore : RunStateDetEq before₁ before₂)
      (prevTag : Dig)
      {st₁' st₂' : WireRun.RunState Committed} {fs₁ fs₂ : List Frame} {tag₁ tag₂ : Dig} {tr₁' tr₂' : Tr},
      (jBlkChainFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) (shieldBad P0) s₁ start count hbound true before₁ prevTag).res H v (jBlkBase + jBlkLen * start) =
        (some (st₁', fs₁, tag₁), tr₁') →
      (jBlkChainFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) (shieldBad P0) s₂ start count hbound true before₂ prevTag).res H v (jBlkBase + jBlkLen * start) =
        (some (st₂', fs₂, tag₂), tr₂') →
      fs₁ = fs₂ →
      RunStateDetEq st₁' st₂' ∧ tag₁ = tag₂ ∧ tr₁' = tr₂' ∧
      (jBlkChainFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) (shieldBad P0) s₁ start count hbound true before₁ prevTag).ptAt H v (jBlkBase + jBlkLen * start) j =
        (jBlkChainFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) (shieldBad P0) s₂ start count hbound true before₂ prevTag).ptAt H v (jBlkBase + jBlkLen * start) j := by
  intro count
  induction count with
  | zero =>
    intro start hbound before₁ before₂ hbefore prevTag st₁' st₂' fs₁ fs₂ tag₁ tag₂ tr₁' tr₂' hr₁ hr₂ _
    dsimp only [jBlkChainFixedProg, PProg.res] at hr₁ hr₂
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hr₁; obtain ⟨h2, rfl⟩ := Prod.mk.inj hr₂
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    exact ⟨hbefore, rfl, hbefore.transcript, rfl⟩
  | succ m ih =>
    intro start hbound before₁ before₂ hbefore prevTag st₁' st₂' fs₁ fs₂ tag₁ tag₂ tr₁' tr₂' hr₁ hr₂ hfsEq
    let k : Fin blocks := ⟨start, by omega⟩
    let C := shieldConfigR lrV2 P0
    let bad := shieldBad P0
    have hBlkStg := shieldConfigR_blk_stgSame P0
    unfold jBlkChainFixedProg at hr₁ hr₂
    rw [PProg.res_andThen H v _ _ jBlkLen (jBlkBase + jBlkLen * start) (jBlkFixedProg_ptLen Lq hL20 cs₁ C hBlkStg bad s₁ k true before₁ prevTag)] at hr₁
    rw [PProg.res_andThen H v _ _ jBlkLen (jBlkBase + jBlkLen * start) (jBlkFixedProg_ptLen Lq hL20 cs₂ C hBlkStg bad s₂ k true before₂ prevTag)] at hr₂
    cases h1 : (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k true before₁ prevTag).res H v (jBlkBase + jBlkLen * start) with
    | mk o1 t1 =>
      cases h2 : (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k true before₂ prevTag).res H v (jBlkBase + jBlkLen * start) with
      | mk o2 t2 =>
        rw [h1] at hr₁; rw [h2] at hr₂; dsimp only at hr₁ hr₂
        have hstepEq : jBlkBase + jBlkLen * start + jBlkLen = jBlkBase + jBlkLen * (start + 1) := by
          rw [Nat.mul_succ]; omega
        cases o1 with
        | none =>
          rw [PProg.res_andThen H v _ _ (jBlkLen * m) _ (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ (start + 1) m (by omega) false _ _).1] at hr₁
          cases hr₁
        | some p1 =>
          cases o2 with
          | none =>
            rw [PProg.res_andThen H v _ _ (jBlkLen * m) _ (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C hBlkStg bad s₂ (start + 1) m (by omega) false _ _).1] at hr₂
            cases hr₂
          | some p2 =>
            obtain ⟨mid₁, f₁, e₁⟩ := p1; obtain ⟨mid₂, f₂, e₂⟩ := p2
            rw [hstepEq] at hr₁ hr₂
            rw [PProg.res_andThen H v _ _ (jBlkLen * m) (jBlkBase + jBlkLen * (start + 1))
                (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ (start + 1) m (by omega) true mid₁ e₁).1] at hr₁
            rw [PProg.res_andThen H v _ _ (jBlkLen * m) (jBlkBase + jBlkLen * (start + 1))
                (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C hBlkStg bad s₂ (start + 1) m (by omega) true mid₂ e₂).1] at hr₂
            cases htl₁ : (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ (start + 1) m (by omega) true mid₁ e₁).res H v (jBlkBase + jBlkLen * (start + 1)) with
            | mk ot1 tt1 =>
              cases htl₂ : (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ (start + 1) m (by omega) true mid₂ e₂).res H v (jBlkBase + jBlkLen * (start + 1)) with
              | mk ot2 tt2 =>
                rw [htl₁] at hr₁; rw [htl₂] at hr₂; dsimp only [PProg.res, jBlkChainCons] at hr₁ hr₂
                cases ot1 with | none => cases hr₁ | some q1 =>
                cases ot2 with | none => cases hr₂ | some q2 =>
                obtain ⟨fin₁, tl₁, et1⟩ := q1; obtain ⟨fin₂, tl₂, et2⟩ := q2
                obtain ⟨hO1, rfl⟩ := Prod.mk.inj hr₁; obtain ⟨hO2, rfl⟩ := Prod.mk.inj hr₂
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hO1)
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hO2)
                obtain ⟨hfEq, htlEq⟩ := List.cons.inj hfsEq
                obtain ⟨hMid, heEq, _, hBlkPt⟩ :=
                  jBlkFixedProg_ptAt_det hL20 cs₁ cs₂ P0 s₁ s₂ hs₁ hs₂ k
                    (hSaltM₁ k) (hSaltM₂ k) (hSaltA₁ k) (hSaltA₂ k) (hSaltH₁ k) (hSaltH₂ k)
                    (hSalt2₁ k) (hSalt2₂ k) (hSalt3₁ k) (hSalt3₂ k) (hSalt4₁ k) (hSalt4₂ k) (hSaltBM₁ k) (hSaltBM₂ k)
                    hbefore prevTag H v j h1 h2 hfEq
                    (hVis (.inr (.blkA k))) (hVis (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)))
                    (hVis (.inr (.blkH k))) (hVis (.inr (.blkW2 k))) (hVis (.inr (.blkW3 k)))
                    (hVis (.inr (.blkW4 k))) (hVis (.inr (.blkBaseMask k)))
                subst heEq
                obtain ⟨hFin, hTagEq, hTrEq, hChainPt⟩ :=
                  ih (start + 1) (by omega) hMid e₁ htl₁ htl₂ htlEq
                refine ⟨hFin, hTagEq, hTrEq, ?_⟩
                unfold jBlkChainFixedProg
                refine ptAt_andThen_congr H v rfl
                  (jBlkFixedProg_ptLen Lq hL20 cs₁ C hBlkStg bad s₁ k true before₁ prevTag)
                  (jBlkFixedProg_ptLen Lq hL20 cs₂ C hBlkStg bad s₂ k true before₂ prevTag)
                  h1.symm h2.symm (fun _ => hBlkPt) (fun _ => ?_)
                dsimp only
                rw [hstepEq]
                exact ptAt_andThen_congr H v rfl
                  (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ (start + 1) m (by omega) true mid₁ e₁).1
                  (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C hBlkStg bad s₂ (start + 1) m (by omega) true mid₂ e₁).1
                  htl₁.symm htl₂.symm (fun _ => hChainPt) (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- **Stage `OUT-C` accepting `ptAt` determinism + opened `jointSrc` column provenance!** -/
theorem jOutcFixedProg_ptAt_det {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (P0 : ShieldInstance)
    (s₁ s₂ : NativeSample) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (hSaltA₁ : ∀ p : Fin (2 ^ 14), s₁.output.a.salts p.val = jLeafSalt cs₁ ⟨.inl .outA, p⟩)
    (hSaltA₂ : ∀ p : Fin (2 ^ 14), s₂.output.a.salts p.val = jLeafSalt cs₂ ⟨.inl .outA, p⟩)
    (hSaltM₁ : ∀ p : Fin (2 ^ 12), s₁.output.m.salts p.val = jLeafSalt cs₁ ⟨.inl (.segM ⟨27, by decide⟩), p⟩)
    (hSaltM₂ : ∀ p : Fin (2 ^ 12), s₂.output.m.salts p.val = jLeafSalt cs₂ ⟨.inl (.segM ⟨27, by decide⟩), p⟩)
    (hSaltH₁ : ∀ ch (p : Fin (2 ^ 14)), (s₁.output.h ch).salts p.val = jLeafSalt cs₁ ⟨.inl .outH, p⟩)
    (hSaltH₂ : ∀ ch (p : Fin (2 ^ 14)), (s₂.output.h ch).salts p.val = jLeafSalt cs₂ ⟨.inl .outH, p⟩)
    (hSaltSrc₁ : ∀ p : Fin (2 ^ 20), s₁.joint.sourceSalt p.val = jLeafSalt cs₁ ⟨.inr .jointSrc, p⟩)
    (hSaltSrc₂ : ∀ p : Fin (2 ^ 20), s₂.joint.sourceSalt p.val = jLeafSalt cs₂ ⟨.inr .jointSrc, p⟩)
    (hSalt2₁ : ∀ p : Fin (2 ^ 18), s₁.joint.switch.firstSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr .jointW2, p⟩)
    (hSalt2₂ : ∀ p : Fin (2 ^ 18), s₂.joint.switch.firstSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr .jointW2, p⟩)
    (hSalt3₁ : ∀ p : Fin (2 ^ 14), s₁.joint.switch.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr .jointW3, p⟩)
    (hSalt3₂ : ∀ p : Fin (2 ^ 14), s₂.joint.switch.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr .jointW3, p⟩)
    (hSalt4₁ : ∀ p : Fin (2 ^ 15), s₁.joint.switch.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨.inr .jointW4, p⟩)
    (hSalt4₂ : ∀ p : Fin (2 ^ 15), s₂.joint.switch.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨.inr .jointW4, p⟩)
    (hSaltBM₁ : ∀ p : Fin (2 ^ 15), s₁.joint.switch.base.salts p.val = jLeafSalt cs₁ ⟨.inr .jointBaseMask, p⟩)
    (hSaltBM₂ : ∀ p : Fin (2 ^ 15), s₂.joint.switch.base.salts p.val = jLeafSalt cs₂ ⟨.inr .jointBaseMask, p⟩)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateDetEq before₁ before₂)
    (ws : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (j : ℕ)
    (hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source)
    (hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source)
    (hOdSrc₁ : OracleWell shield3bOutJointGeo.src before₁.owner.sourceSeal.source.oracle v jSrcBase)
    (hOdSrc₂ : OracleWell shield3bOutJointGeo.src before₂.owner.sourceSeal.source.oracle v jSrcBase)
    (hSrcRoot₁ : before₁.owner.sourceSeal.source.oracle.root = before₁.owner.sourceSeal.root)
    (hSrcRoot₂ : before₂.owner.sourceSeal.source.oracle.root = before₂.owner.sourceSeal.root)
    (hSrcRows₁ : before₁.owner.sourceSeal.source.oracle.rows =
      (physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source).map
        (fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2))
    (hSrcRows₂ : before₂.owner.sourceSeal.source.oracle.rows =
      (physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source).map
        (fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2))
    (hSrcSalts₁ : before₁.owner.sourceSeal.source.oracle.salts = s₁.joint.sourceSalt)
    (hSrcSalts₂ : before₂.owner.sourceSeal.source.oracle.salts = s₂.joint.sourceSalt)
    {st₁' st₂' : WireRun.RunState Committed} {fOut₁ fOut₂ : Frame} {tag₁ tag₂ : Dig} {tr₁' tr₂' : Tr}
    (hr₁ : (jOutcFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) s₁ true before₁ ws).res H v jOutBase =
      (some (st₁', fOut₁, tag₁), tr₁'))
    (hr₂ : (jOutcFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) s₂ true before₂ ws).res H v jOutBase =
      (some (st₂', fOut₂, tag₂), tr₂'))
    (hfEq : fOut₁ = fOut₂)
    (hVis : ∀ (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)), j = jTreeBase tid + p.val → p.val ∈ jOpenedCols v tid) :
    (∀ p : Fin (2 ^ 20), p.val ∈ jOpenedCols v (.inr .jointSrc) →
      (((physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source).map
          fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2).map fun row => vget row p.val) =
      (((physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source).map
          fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2).map fun row => vget row p.val) ∧
      jLeafSalt cs₁ ⟨.inr .jointSrc, p⟩ = jLeafSalt cs₂ ⟨.inr .jointSrc, p⟩) ∧
    (jOutcFixedProg Lq hL20 cs₁ (shieldConfigR lrV2 P0) s₁ true before₁ ws).ptAt H v jOutBase j =
      (jOutcFixedProg Lq hL20 cs₂ (shieldConfigR lrV2 P0) s₂ true before₂ ws).ptAt H v jOutBase j := by
  set C := shieldConfigR lrV2 P0
  have hOutStg := shieldConfigR_outc_stgSame P0
  have hGF := outStageGeom_facts P0
  have hSlot1 := algorithmsR_slot_invariants C s₁
  have hSlot2 := algorithmsR_slot_invariants C s₂
  let tidA : JTreeId := .inl .outA
  let tidM : JTreeId := .inl (.segM ⟨27, by decide⟩)
  let tidH : JTreeId := .inl .outH
  let b1 := jOutBase + jOutcHeadLen tidA tidM
  let b2 := b1 + jOutcSlotsLen tidH
  have hb2Eq : b2 = jOutOpenBase := rfl
  -- Stage 1: jOutcHeadProg
  obtain ⟨treeA, htreeA⟩ : ∃ x : MerkleLevels 14, x = levelsOfV v (jTreeDepth tidA) jOutBase := ⟨_, rfl⟩
  obtain ⟨treeM, htreeM⟩ : ∃ x : MerkleLevels 12, x = levelsOfV v (jTreeDepth tidM) (jOutBase + treePtLen tidA) := ⟨_, rfl⟩
  let ch := (List.range 2).map fun i => challengeFp2Of (v (jOutBase + treePtLen tidA + treePtLen tidM + 6 + i))
  let tCh : Tr := ⟨v (jOutBase + treePtLen tidA + treePtLen tidM + 6 + 2 - 1),
    before₁.transcript.counter + UInt64.ofNat 2, JTrTag.stage.key⟩
  have hHeadRes : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (bf : WireRun.RunState Committed),
      bf.transcript = before₁.transcript →
      (jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v jOutBase = (treeA, treeM, ch, tCh) := fun cs s bf htr => by
    unfold jOutcHeadProg
    rw [PProg.res_andThen H v _ _ (treePtLen tidA) jOutBase (commitTableFixedProg_ptLen Lq hL20 cs tidA s.output.a),
        commitTableFixedProg_res, ← htreeA,
        PProg.res_andThen H v _ _ (treePtLen tidM) (jOutBase + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _),
        commitTableFixedProg_res, ← htreeM,
        PProg.res_andThen H v _ _ 6 (jOutBase + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage bf.transcript _ _),
        trAbsOpsFixedProg_res,
        PProg.res_andThen H v _ _ 2 (jOutBase + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 2 _),
        trChallengeFp2VecKeyed_res, htr]
    have hne2 : (2 : ℕ) ≠ 0 := by decide
    simp only [hne2, ↓reduceIte, PProg.res]
    rfl
  have hH₁ := hHeadRes cs₁ s₁ before₁ rfl
  have hH₂ := hHeadRes cs₂ s₂ before₂ hbefore.transcript.symm
  unfold jOutcFixedProg jOutcFixedProgGen at hr₁ hr₂
  have hr₁ := res_andThen_of_eq (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ before₁) hH₁ hr₁
  have hr₂ := res_andThen_of_eq (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ before₂) hH₂ hr₂
  dsimp only at hr₁ hr₂
  have hActEq :
      (true && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch) =
      (true && decide (before₂.cursor = .outC ∧ before₂.root = some before₂.owner.sourceSeal.root) && !outcAlphaBad ch) := by
    rw [hbefore.cursor, hbefore.root, hbefore.srcRoot]
  set outAct := true && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch
  rw [← hActEq] at hr₂
  -- Stage 2: jOutcSlotsProg
  obtain ⟨treeH, htreeH⟩ : ∃ x : MerkleLevels 14, x = levelsOfV v (jTreeDepth tidH) b1 := ⟨_, rfl⟩
  let tH : Tr := ⟨v (b1 + treePtLen tidH + 3 - 1), tCh.counter, JTrTag.stage.key⟩
  let head : EndpointSlotHead := ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩
  let cur0₁ := slotStart head before₁.owner.pairs before₁.joint.census
  let cur0₂ := slotStart head before₂.owner.pairs before₂.joint.census
  have hCur0 : CursorDetEq cur0₁ cur0₂ :=
    ⟨rfl, rfl, rfl, rfl, congrArg JRunInterface.JointProgress.census hbefore.joint, hbefore.pairNext⟩
  have hCur0Sh : CursorShapeEq cur0₁ cur0₂ :=
    emptyCursor_shapeEq ⟨hbefore.pairNext, hbefore.pairsUnread⟩
      (congrArg JRunInterface.JointProgress.census hbefore.joint) hbefore.censusCan
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hOutStg]; exact slotsFixedLen_cOutcP
  have hSlUnpack : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (bf : WireRun.RunState Committed),
      (jOutcSlotsProg Lq hL20 cs tidH C s bf outAct treeA.getRoot treeM.getRoot ch tCh).res H v b1 =
        let r := (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) bf.owner.sourceSeal.prepared .outC
          (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 outAct 0
          (slotStart head bf.owner.pairs bf.joint.census)).res H v (b1 + treePtLen tidH + 3)
        (treeH, head, r.1, r.2) := fun cs s bf => by
    unfold jOutcSlotsProg
    rw [PProg.res_andThen H v _ _ (treePtLen tidH) b1 (commitTableFixedProg_ptLen Lq hL20 cs tidH (s.output.h ch)),
        commitTableFixedProg_res, ← htreeH,
        PProg.res_andThen H v _ _ 3 (b1 + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
        trAbsOpsFixedProg_res]
    rw [PProg.res_andThen H v _ _ 290 (b1 + treePtLen tidH + 3)
        (h290 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 outAct 0 _)]
    rfl
  obtain ⟨oSl₁, trSl₁, hOs₁⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) before₁.owner.sourceSeal.prepared .outC
      (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 outAct 0 cur0₁).res H v (b1 + treePtLen tidH + 3))
  obtain ⟨oSl₂, trSl₂, hOs₂⟩ := mk_prod_ex ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂) before₂.owner.sourceSeal.prepared .outC
      (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 outAct 0 cur0₂).res H v (b1 + treePtLen tidH + 3))
  have hSl₁ : (jOutcSlotsProg Lq hL20 cs₁ tidH C s₁ before₁ outAct treeA.getRoot treeM.getRoot ch tCh).res H v b1 =
      (treeH, head, oSl₁, trSl₁) := by rw [hSlUnpack, hOs₁]
  have hSl₂ : (jOutcSlotsProg Lq hL20 cs₂ tidH C s₂ before₂ outAct treeA.getRoot treeM.getRoot ch tCh).res H v b1 =
      (treeH, head, oSl₂, trSl₂) := by rw [hSlUnpack, hOs₂]
  have hr₁ := res_andThen_of_eq (jOutcSlotsProg_ptLen Lq hL20 cs₁ tidH C hOutStg s₁ before₁ outAct treeA.getRoot treeM.getRoot ch tCh) hSl₁ hr₁
  have hr₂ := res_andThen_of_eq (jOutcSlotsProg_ptLen Lq hL20 cs₂ tidH C hOutStg s₂ before₂ outAct treeA.getRoot treeM.getRoot ch tCh) hSl₂ hr₂
  dsimp only at hr₁ hr₂
  -- Stage 3: jOutcOpenEndProg
  unfold jOutcOpenEndProg at hr₁ hr₂; dsimp only at hr₁ hr₂
  obtain ⟨oM₁, trM₁, hMAH₁, hr₁⟩ := res_andThen_ex (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hr₁
  obtain ⟨oM₂, trM₂, hMAH₂, hr₂⟩ := res_andThen_ex (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hr₂
  obtain ⟨tb₁, trT₁, hTow₁, hr₁⟩ := res_andThen_ex (jointTowerFixedProg_ptLen_resIndepH hL20 cs₁ before₁.owner.sourceSeal.source _ trM₁ s₁.joint.switch).1 hr₁
  obtain ⟨tb₂, trT₂, hTow₂, hr₂⟩ := res_andThen_ex (jointTowerFixedProg_ptLen_resIndepH hL20 cs₂ before₂.owner.sourceSeal.source _ trM₂ s₂.joint.switch).1 hr₂
  have hr₁ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (b2 + 389 + jointTowerLen)) hr₁
  have hr₂ := res_andThen_of_eq (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
    (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (b2 + 389 + jointTowerLen)) hr₂
  dsimp only [PProg.res, jOutcAssemble] at hr₁ hr₂
  cases oSl₁ with | none => cases hr₁ | some pSl₁ =>
  cases oSl₂ with | none => cases hr₂ | some pSl₂ =>
  obtain ⟨sps₁, cur₁'⟩ := pSl₁; obtain ⟨sps₂, cur₂'⟩ := pSl₂
  cases oM₁ with | none => cases hr₁ | some op₁ =>
  cases oM₂ with | none => cases hr₂ | some op₂ =>
  dsimp only at hr₁ hr₂ hMAH₁ hMAH₂ hTow₁ hTow₂
  have hcM : ∀ (h : MerkleLevels (jTreeDepth tidM) = MerkleLevels 12), cast h treeM = treeM := fun _ => rfl
  have hcA : ∀ (h : MerkleLevels (jTreeDepth tidA) = MerkleLevels 14), cast h treeA = treeA := fun _ => rfl
  have hcH : ∀ (h : MerkleLevels (jTreeDepth tidH) = MerkleLevels 14), cast h treeH = treeH := fun _ => rfl
  simp only [Option.isSome_some] at hMAH₁ hMAH₂
  rw [hcM, hcA, hcH, show b1 + jOutcSlotsLen tidH = b2 from rfl] at hMAH₁ hMAH₂
  rw [show b1 + jOutcSlotsLen tidH = b2 from rfl] at hTow₁ hTow₂
  let claims₁ : List SiteJ := (match finishCensusProjection ⟨cur₁'.pairs.next, cur₁'.census⟩ with | some c => WideExec.projectWide c | none => none).getD []
  let claims₂ : List SiteJ := (match finishCensusProjection ⟨cur₂'.pairs.next, cur₂'.census⟩ with | some c => WideExec.projectWide c | none => none).getD []
  have hTow₁ : (jointTowerFixedProg Lq hL20 cs₁ before₁.owner.sourceSeal.source claims₁ trM₁ s₁.joint.switch).res H v (b2 + 389) = (tb₁, trT₁) := hTow₁
  have hTow₂ : (jointTowerFixedProg Lq hL20 cs₂ before₂.owner.sourceSeal.source claims₂ trM₂ s₂.joint.switch).res H v (b2 + 389) = (tb₂, trT₂) := hTow₂
  split_ifs at hr₁ with hIf₁
  case neg => cases hr₁
  split_ifs at hr₂ with hIf₂
  case neg => cases hr₂
  cases hv1 : InWire.validateStageWireShape (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) ⟨none, op₁.core head sps₁, []⟩ with
  | error _ => rw [hv1] at hr₁; cases hr₁
  | ok u1 =>
    cases u1; rw [hv1] at hr₁; dsimp only at hr₁
    cases hv2 : InWire.validateStageWireShape (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) ⟨none, op₂.core head sps₂, []⟩ with
    | error _ => rw [hv2] at hr₂; cases hr₂
    | ok u2 =>
      cases u2; rw [hv2] at hr₂; dsimp only at hr₂
      cases hfc1 : finishCensusProjection ⟨cur₁'.pairs.next, cur₁'.census⟩ with | none => rw [hfc1] at hr₁; cases hr₁ | some fc1 =>
      cases hfc2 : finishCensusProjection ⟨cur₂'.pairs.next, cur₂'.census⟩ with | none => rw [hfc2] at hr₂; cases hr₂ | some fc2 =>
      rw [hfc1] at hr₁; rw [hfc2] at hr₂; dsimp only at hr₁ hr₂
      cases hpw1 : WideExec.projectWide fc1 with | none => rw [hpw1] at hr₁; cases hr₁ | some _ =>
      cases hpw2 : WideExec.projectWide fc2 with | none => rw [hpw2] at hr₂; cases hr₂ | some _ =>
      rw [hpw1] at hr₁; rw [hpw2] at hr₂; dsimp only at hr₁ hr₂
      cases henc₁ : encodeJOutPure (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) shield3bOutJointGeo
          ⟨none, op₁.core head sps₁, []⟩ tb₁ before₁.binding ws (posTagOfVJ v (b2 + 389 + jointTowerLen)) with
      | error _ => rw [henc₁] at hr₁; cases hr₁
      | ok fr₁ =>
        cases henc₂ : encodeJOutPure (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) shield3bOutJointGeo
            ⟨none, op₂.core head sps₂, []⟩ tb₂ before₂.binding ws (posTagOfVJ v (b2 + 389 + jointTowerLen)) with
        | error _ => rw [henc₂] at hr₂; cases hr₂
        | ok fr₂ =>
          rw [henc₁] at hr₁; rw [henc₂] at hr₂
          obtain ⟨hOpt₁, rfl⟩ := Prod.mk.inj hr₁; obtain ⟨hOpt₂, rfl⟩ := Prod.mk.inj hr₂
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₁)
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOpt₂)
          have hOutAct : outAct = true := by
            cases h : outAct
            · rw [h] at hOs₁
              have h8 := ownedSlotsFixedProg_res_false Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) before₁.owner.sourceSeal.prepared .outC
                (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 0 cur0₁ H v (b1 + treePtLen tidH + 3)
              rw [hOs₁] at h8; cases h8
            · rfl
          -- Shapes for encodeJOutPure_inj
          have hSlSh := ownedSlotsFixedProg_res_shape hL20
            C.output.bp C.output.bp (blockParamsShapeEq_refl _) (fun _ => C.output.bp.endpointLogN) jOutcSel
            ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂)
            before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .outC
            (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2
            (fun s hist dr => by generalize (atLog C.output.bp C.output.bp.endpointLogN).define s hist dr = d; cases d with | error _ => trivial | ok df => exact slotDefShapeEq_refl df)
            hSlot1.2.2.2.2.2.2.1 hSlot2.2.2.2.2.2.2.1
            hSlot1.2.2.2.2.2.2.2.1 hSlot2.2.2.2.2.2.2.2.1
            hSlot1.2.2.2.2.2.2.2.2 hSlot2.2.2.2.2.2.2.2.2
            H v 8 0 (b1 + treePtLen tidH + 3) outAct hCur0Sh
          rw [hOs₁, hOs₂] at hSlSh; dsimp only at hSlSh
          obtain ⟨_, _, hslLen₁, hslLen₂, hsh₁, hsh₂, hCurSh⟩ := hSlSh
          have hMAHSh := openMAHFixedProg_res_shape hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
            (QLOutC.geoA C.output) (QLOutC.geoH C.output) (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g
            (by decide) (by decide) hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.1
            hGF.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            s₁.output.m s₂.output.m s₁.output.a s₂.output.a (s₁.output.h ch) (s₂.output.h ch)
            ⟨hs₁.outARows, hs₂.outARows⟩ ⟨hs₁.outHRows ch, hs₂.outHRows ch⟩
            hs₁.outACols hs₂.outACols (hs₁.outHCols ch) (hs₂.outHCols ch)
            treeM treeM treeA treeA treeH treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim true
            hCurSh H v b2
          rw [hMAH₁, hMAH₂] at hMAHSh; dsimp only at hMAHSh
          obtain ⟨_, _, _, hMSh₁, hMSh₂, hASh₁, hASh₂, hHSh₁, hHSh₂, _, _, _⟩ := hMAHSh
          have hProv1 := openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 (by decide)
            (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.m s₁.output.a s₁.output.a (s₁.output.h ch) (s₁.output.h ch)
            treeM treeM treeA treeA treeH treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rfl H v b2
            hMAH₁ hMAH₁ rfl rfl rfl rfl rfl rfl
          have hProv2 := openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 (by decide)
            (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.m s₂.output.a s₂.output.a (s₂.output.h ch) (s₂.output.h ch)
            treeM treeM treeA treeA treeH treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rfl H v b2
            hMAH₂ hMAH₂ rfl rfl rfl rfl rfl rfl
          have hconOf : ∀ {cols : List Column} {f : ℕ → List Fp} {g : ℕ → Dig},
              (∀ c ∈ cols, c.col = f c.j ∧ c.salt = g c.j) →
              ∀ a ∈ cols, ∀ b ∈ cols, a.j = b.j → a.col = b.col ∧ a.salt = b.salt :=
            fun h a ha b hb hab => by
              obtain ⟨h1, h2⟩ := h a ha; obtain ⟨h3, h4⟩ := h b hb
              rw [h1, h2, h3, h4, hab]; exact ⟨rfl, rfl⟩
          obtain ⟨e0, he0⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨e1, he1⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨e2, he2⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hSGT := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hASh₁ hASh₂
          rw [← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hHSh₁ hHSh₂
          obtain ⟨_, _, _, hSlotsEq, ⟨hMq, hMp, hMCols⟩, ⟨hAg, hAp, hACols⟩, ⟨hHg, hHp, hHCols⟩, hTowBytesEq⟩ :=
            encodeJOutPure_inj (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) shield3bOutJointGeo
              hGF.1 hGF.2.1 hGF.2.2.1 hGF.2.2.2.1 hGF.2.2.2.2.1
              (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
              e0 e1 e2 he0 he1 he2 rfl rfl rfl rfl
              (hslLen₁.trans hSGT.2.2.symm) (hslLen₂.trans hSGT.2.2.symm)
              (slotProofShape_zip_of_idx hSGT.1 hSGT.2.1 hGF.2.2.1 (hslLen₁.trans hSGT.2.2.symm) hsh₁)
              (slotProofShape_zip_of_idx hSGT.1 hSGT.2.1 hGF.2.2.1 (hslLen₂.trans hSGT.2.2.symm) hsh₂)
              hMSh₁ hMSh₂ hASh₁ hASh₂ hHSh₁ hHSh₂
              (hconOf hProv1.2.2.2.1) (hconOf hProv2.2.2.2.1)
              (hconOf hProv1.2.2.2.2.2.2.2.1) (hconOf hProv2.2.2.2.2.2.2.2.1)
              (hconOf hProv1.2.2.2.2.2.2.2.2.2.2.2.1) (hconOf hProv2.2.2.2.2.2.2.2.2.2.2.2.1)
              henc₁ (hfEq ▸ henc₂)
          -- ownedSlotsFixedProg_ptAt_det
          have hOs₁' : (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
              ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) before₁.owner.sourceSeal.prepared .outC
              (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 true 0 cur0₁).res H v (b1 + treePtLen tidH + 3) = (some (sps₁, cur₁'), trSl₁) := by
            rw [← hOutAct]; exact hOs₁
          have hOs₂' : (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
              ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂) before₂.owner.sourceSeal.prepared .outC
              (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 true 0 cur0₂).res H v (b1 + treePtLen tidH + 3) = (some (sps₂, cur₂'), trSl₂) := by
            rw [← hOutAct]; exact hOs₂
          obtain ⟨hCurDet, hTrSlEq, hSlPt⟩ :=
            ownedSlotsFixedProg_ptAt_det Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
              ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂)
              before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .outC
              (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2
              H v 8 0 (b1 + treePtLen tidH + 3) hCur0 hOs₁' hOs₂' hSlotsEq
          -- openMAHFixedProg_ptAt_det
          obtain ⟨hTrMEq, hMpos₁, hMpos₂, hMc₁, hMc₂, hApos₁, hApos₂, hAc₁, hAc₂, hHpos₁, hHpos₂, hHc₁, hHc₂, hMAHPt⟩ :=
            openMAHFixedProg_ptAt_det Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 (by decide)
              (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₂.output.m s₁.output.a s₂.output.a (s₁.output.h ch) (s₂.output.h ch)
              treeM treeM treeA treeA treeH treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim
              hCurDet.tr H v b2 hMAH₁ hMAH₂ hMq hMp hAg hAp hHg hHp
          -- jointTowerFixedProgGen_ptAt_det!
          have hClaimsEq : claims₁ = claims₂ := by
            dsimp only [claims₁, claims₂]; rw [hCurDet.pairNext, hCurDet.census]
          have hTow₂' : (jointTowerFixedProgGen Lq hL20 cs₂ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
              before₂.owner.sourceSeal.source claims₁ trM₁ s₂.joint.switch).res H v (b2 + 389) = (tb₂, trT₂) := by
            rw [hClaimsEq, hTrMEq]; exact hTow₂
          obtain ⟨hTrTEq, hSrcOpen, hTowPt⟩ :=
            jointTowerFixedProgGen_ptAt_det Lq hL20 cs₁ cs₂ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
              rfl rfl rfl rfl before₁.owner.sourceSeal.source before₂.owner.sourceSeal.source jSrcBase jSrcBase
              hSrcW₁ hSrcW₂ claims₁ trM₁ s₁.joint.switch s₂.joint.switch hs₁.jointCoinsOk hs₂.jointCoinsOk
              hSalt2₁ hSalt2₂ hSalt3₁ hSalt3₂ hSalt4₁ hSalt4₂ hSaltBM₁ hSaltBM₂ H v (b2 + 389) j
              hOdSrc₁ hOdSrc₂ (hSrcRoot₁.trans (hbefore.srcRoot.trans hSrcRoot₂.symm)) hTow₁ hTow₂' hTowBytesEq
              (fun p hp => by
                have hv := hVis (.inr .jointW2) p (by rw [show jTreeBase (.inr .jointW2) = b2 + 389 + jointTowerW2Off by unfold jTreeBase; rw [hb2Eq]]; exact hp)
                unfold jOpenedCols at hv; dsimp only at hv
                have hix : b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungIdxOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) =
                    jOutOpenBase + 389 + jointTowerSuffixOff +
                      laterRungTreeOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ +
                      treePtLen (.inr .jointW3) + 1 := by
                  rw [← hb2Eq]; unfold jointTowerSuffixOff laterRungIdxOff; omega
                rw [hix]; exact hv)
              (fun p hp => by
                have htb : jTreeBase (.inr .jointW3) = b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungTreeOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ := by
                  unfold jTreeBase jointTowerSuffixOff; dsimp only; rw [hb2Eq]; omega
                have hv := hVis (.inr .jointW3) p (htb.symm ▸ hp)
                unfold jOpenedCols at hv; dsimp only at hv
                have hix : b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                    laterRungIdxOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) =
                    jOutOpenBase + 389 + jointTowerSuffixOff +
                      laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                      laterRungTreeOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ +
                      treePtLen (.inr .jointW4) + 1 := by
                  rw [← hb2Eq]; unfold jointTowerSuffixOff laterRungIdxOff; omega
                rw [hix]; exact hv)
              (fun p hp => by
                have htb : jTreeBase (.inr .jointW4) = b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                    laterRungTreeOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ := by
                  unfold jTreeBase jointTowerSuffixOff; dsimp only; rw [hb2Eq]; omega
                have hv := hVis (.inr .jointW4) p (htb.symm ▸ hp)
                unfold jOpenedCols at hv; dsimp only at hv
                have hix : b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) +
                    baseLineIdxOff (.inr .jointBaseMask) =
                    jOutOpenBase + 389 + jointTowerSuffixOff +
                      laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                      laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) +
                      treePtLen (.inr .jointBaseMask) + 4 + 1 + 2 := by
                  rw [← hb2Eq]; unfold jointTowerSuffixOff baseLineIdxOff; omega
                rw [hix]; exact hv)
              (fun p hp => by
                have htb : jTreeBase (.inr .jointBaseMask) = b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) := by
                  unfold jTreeBase jointTowerSuffixOff; dsimp only; rw [hb2Eq]; omega
                have hv := hVis (.inr .jointBaseMask) p (htb.symm ▸ hp)
                unfold jOpenedCols at hv; dsimp only at hv
                have hix : b2 + 389 + jointTowerFirstTrLen + treePtLen (.inr .jointW2) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                    laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) +
                    baseLineIdxOff (.inr .jointBaseMask) =
                    jOutOpenBase + 389 + jointTowerSuffixOff +
                      laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3) +
                      laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4) +
                      treePtLen (.inr .jointBaseMask) + 4 + 1 + 2 := by
                  rw [← hb2Eq]; unfold jointTowerSuffixOff baseLineIdxOff; omega
                rw [hix]; exact hv)
          refine ⟨fun p hp => ?_, ?_⟩
          · obtain ⟨hw, hs⟩ := hSrcOpen p.val (by
              have hEq : b2 + 389 + jointTowerW2Off + treePtLen (.inr .jointW2) + 1 =
                  jOutOpenBase + 389 + (jointOuterAbsLen + sites) + (9 + 1) + 2 * shield3bOutJointGeo.src.rowVars + treePtLen (.inr .jointW2) + 1 := by
                rw [hb2Eq]; unfold jointTowerW2Off; omega
              rw [hEq]; unfold jOpenedCols at hp; dsimp only at hp; exact hp)
            rw [hSrcRows₁, hSrcRows₂] at hw
            rw [hSrcSalts₁, hSrcSalts₂, hSaltSrc₁ p, hSaltSrc₂ p] at hs
            exact ⟨hw, hs⟩
          · unfold jOutcFixedProg jOutcFixedProgGen
            refine ptAt_andThen_congr H v rfl
              (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ before₁)
              (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ before₂)
              hH₁.symm hH₂.symm (fun _ => ?_) (fun _ => ?_)
            · unfold jOutcHeadProg
              refine ptAt_andThen_congr H v rfl
                (commitTableFixedProg_ptLen Lq hL20 cs₁ tidA s₁.output.a)
                (commitTableFixedProg_ptLen Lq hL20 cs₂ tidA s₂.output.a)
                (commitTableFixedProg_res Lq hL20 cs₁ tidA s₁.output.a H v jOutBase).symm
                (commitTableFixedProg_res Lq hL20 cs₂ tidA s₂.output.a H v jOutBase).symm
                (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidA s₁.output.a s₂.output.a H v jOutBase j fun p hp => by
                  have hv := hVis tidA p hp; unfold jOpenedCols at hv; dsimp only [tidA] at hv; rw [← hb2Eq] at hv
                  obtain ⟨hc, hs⟩ := opened_table_col_eq hApos₁ hApos₂ hAc₁ hAc₂ hACols p.val hv
                  rw [hSaltA₁ p, hSaltA₂ p] at hs; exact ⟨hc, hs⟩)
                (fun _ => ?_)
              refine ptAt_andThen_congr H v rfl
                (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _)
                (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _)
                (commitTableFixedProg_res Lq hL20 cs₁ tidM _ H v (jOutBase + treePtLen tidA)).symm
                (commitTableFixedProg_res Lq hL20 cs₂ tidM _ H v (jOutBase + treePtLen tidA)).symm
                (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidM _ _ H v (jOutBase + treePtLen tidA) j fun p hp => by
                  have htb : jTreeBase tidM = jOutBase + treePtLen tidA := by
                    unfold jTreeBase; dsimp only [tidM]; rw [ite_eq_right (by decide), dite_eq_right (by decide)]
                  have hposM : p.val ∈ idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (b2 + 1 + 1 + (2 * 8 + 2) + 1 + i)) := by
                    have hv := hVis tidM p (htb.symm ▸ hp)
                    unfold jOpenedCols at hv; dsimp only [tidM] at hv
                    rw [dite_eq_right (by decide), dite_eq_right (by decide), ← hb2Eq] at hv
                    exact hv
                  obtain ⟨hc, hs⟩ := opened_mask_col_eq hMpos₁ hMpos₂ hMc₁ hMc₂ hMCols p.val hposM
                  rw [hSaltM₁ p, hSaltM₂ p] at hs; exact ⟨hc, hs⟩)
                (fun _ => by rw [hbefore.transcript])
            · dsimp only
              rw [← hActEq]
              refine ptAt_andThen_congr H v rfl
                (jOutcSlotsProg_ptLen Lq hL20 cs₁ tidH C hOutStg s₁ before₁ outAct treeA.getRoot treeM.getRoot ch tCh)
                (jOutcSlotsProg_ptLen Lq hL20 cs₂ tidH C hOutStg s₂ before₂ outAct treeA.getRoot treeM.getRoot ch tCh)
                hSl₁.symm hSl₂.symm (fun _ => ?_) (fun _ => ?_)
              · unfold jOutcSlotsProg
                refine ptAt_andThen_congr H v rfl
                  (commitTableFixedProg_ptLen Lq hL20 cs₁ tidH (s₁.output.h ch))
                  (commitTableFixedProg_ptLen Lq hL20 cs₂ tidH (s₂.output.h ch))
                  ((commitTableFixedProg_res Lq hL20 cs₁ tidH (s₁.output.h ch) H v b1).trans htreeH.symm).symm
                  ((commitTableFixedProg_res Lq hL20 cs₂ tidH (s₂.output.h ch) H v b1).trans htreeH.symm).symm
                  (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidH (s₁.output.h ch) (s₂.output.h ch) H v b1 j fun p hp => by
                    have hv := hVis tidH p hp; unfold jOpenedCols at hv; dsimp only [tidH] at hv; rw [← hb2Eq] at hv
                    obtain ⟨hc, hs⟩ := opened_table_col_eq hHpos₁ hHpos₂ hHc₁ hHc₂ hHCols p.val hv
                    rw [hSaltH₁ ch p, hSaltH₂ ch p] at hs; exact ⟨hc, hs⟩)
                  (fun _ => ?_)
                refine ptAt_andThen_congr H v rfl
                  (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)
                  (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)
                  (by rw [trAbsOpsFixedProg_res]; rfl : tH = _)
                  (by rw [trAbsOpsFixedProg_res]; rfl : tH = _)
                  (fun _ => rfl) (fun _ => ?_)
                have hOutActRaw := hOutAct
                dsimp only [outAct] at hOutActRaw
                rw [hOutAct, hOutActRaw]
                dsimp only [cur0₁, cur0₂, head] at hSlPt
                exact ptAt_andThen_ret_congr H v
                  (ownedSlotsFixedProg_ptLen Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                    ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁) before₁.owner.sourceSeal.prepared .outC
                    (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 true 0
                    (slotStart ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩ before₁.owner.pairs before₁.joint.census))
                  (ownedSlotsFixedProg_ptLen Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
                    ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂) before₂.owner.sourceSeal.prepared .outC
                    (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 true 0
                    (slotStart ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩ before₂.owner.pairs before₂.joint.census))
                  (hSlPt j)
              · unfold jOutcOpenEndProg
                dsimp only
                rw [hcM, hcA, hcH]
                refine ptAt_andThen_congr H v rfl
                  (ptLen_cast openMAH_outc_len (openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
                  (ptLen_cast openMAH_outc_len (openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
                  hMAH₁.symm hMAH₂.symm (fun _ => hMAHPt j) (fun _ => ?_)
                refine ptAt_andThen_congr H v rfl
                  (jointTowerFixedProg_ptLen_resIndepH hL20 cs₁ before₁.owner.sourceSeal.source claims₁ trM₁ s₁.joint.switch).1
                  (jointTowerFixedProg_ptLen_resIndepH hL20 cs₂ before₂.owner.sourceSeal.source claims₂ trM₂ s₂.joint.switch).1
                  hTow₁.symm hTow₂.symm
                  (fun _ => by
                    dsimp only
                    rw [← hCurDet.pairNext, ← hCurDet.census, ← hTrMEq, hfc1]
                    dsimp only
                    rw [hpw1]
                    dsimp only [claims₁] at hTowPt
                    rw [hfc1] at hTowPt
                    dsimp only at hTowPt
                    rw [hpw1] at hTowPt
                    exact hTowPt) (fun _ => ?_)
                exact ptAt_andThen_congr H v rfl
                  (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₁)
                  (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key trT₂)
                  (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₁ H v (b2 + 389 + jointTowerLen)).symm
                  (posTagKeyed_res Lq (by omega) JTrTag.stage.key trT₂ H v (b2 + 389 + jointTowerLen)).symm
                  (fun _ => by rw [hTrTEq]) (fun _ => ptAt_ret_congr H v _ _ _ _)

end BlkAndOutcDet

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

theorem b1StageDet_fixture :
    jTreeBase (.inl .te) = 0 ∧
    jRunSchedJ (jTreeBase (.inl .te)) = .leaf ⟨.inl .te, ⟨0, by decide⟩⟩ ∧
    jRunSchedJ (jTreeBase (.inr .jointSrc)) = .leaf ⟨.inr .jointSrc, ⟨0, by decide⟩⟩ ∧
    jTreeBase (.inl .te) ≠ jTreeBase (.inr .jointSrc) := by
  have h1 := (jRunSchedJ_leaf_at (.inl .te) ⟨0, by decide⟩).2
  have h2 := (jRunSchedJ_leaf_at (.inr .jointSrc) ⟨0, by decide⟩).2
  exact ⟨rfl, by simpa using h1, by simpa using h2, by unfold jTreeBase jTeBase jSrcBase jHdrBase jTeLen jHdrLen treePtLen; decide⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JTreeId
  premises tid := tid = .inl .te
  honestAccepts tid :=
    jTreeBase tid = 0 ∧
    jRunSchedJ (jTreeBase tid) = .leaf ⟨.inl .te, ⟨0, by decide⟩⟩ ∧
    jTreeBase tid ≠ jTreeBase (.inr .jointSrc)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.inl .te, rfl, b1StageDet_fixture.1, b1StageDet_fixture.2.1, b1StageDet_fixture.2.2.2⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (.inr .jointSrc) :=
  fun h => h.2.2 rfl

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1StageDet
