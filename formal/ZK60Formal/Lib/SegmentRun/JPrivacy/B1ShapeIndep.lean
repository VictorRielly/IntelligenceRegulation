/-
Route (b1), D110: whole-run `.res` shape-independence (`jRunFixedProg_isOk_indep`), pure-`v`
acceptance predicate (`jAccepts`), and 194-tree opened-column schedule (`jOpenedCols`) for
Profile J v2.

Composes `B1StageShape` and `B1TowerShape` with pure wire-encoder `.isOk` shape lemmas and the
static `dSampleStatic` invariants to establish:
1. Pure wire-encoder `.isOk` shape invariance (`encStage_split`, `groupPackPure_shape_eq`,
   `packOutPure_shape_eq`, `encodeInJPure_isOk_eq`, `encodeBlockJPure_isOk_eq`,
   `encodeJOutPure_isOk_eq`);
2. Static admissible sample and configuration invariants (`dSampleStatic_invariants`);
3. Stage-by-stage and whole-run `.res` shape independence (`jIncFixedProg_res_shape_indep`,
   `jBlkFixedProg_res_shape_indep`, `jBlkChainFixedProg_res_shape_indep`,
   `jOutcFixedProg_res_shape_indep`, `jRunFixedProg_isOk_indep`);
4. Pure-`v` acceptance (`jAccepts`, `jAccepts_iff`) and 194-tree opened column positions
   (`jOpenedCols`, `jOpenedCols_lt`, `jOpenedCols_ep_length`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageShape
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
import ZK60Formal.Lib.SegmentRun.JHonest.BlkFactsSJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutAttachRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Exec.Link (idxOf)
open ZK60.J.Run hiding jBlkLen
open ZK60.J.Blk (JFrame jSrcAV2 jSrcHV2 shpAV2 shpHV2 laterV2 jLimit jValidates runHeader)
open ZK60.Circuit (GF gP)
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.HonestClassify (SlotData WProver WHonest honestW honestW_honest polySlotData slotN slotD)
open ZK60.B6b.TowerExec (Shp JointGeo SiteJ canon jointWireLen)
open ZK60.ProtocolClassify (StgSame ClsStmt ClsHdrW shdP_U shdP_hbij abLabShape
  shdP_incPub shdP_incV shdP_outcPub shdP_outcV shdP_incLay_nums shdP_outcLay_nums
  shdP_stgDim shdP_epDim rcVerdict)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOk sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInStageGeom jInStageGeom_ok jInWireGeomOk jInWirePrefix
  jInWireLimit inEnvelope validateStageWireShape)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutStageGeom jOutStageGeom_ok jOutWireGeomOk jOutWirePrefix jOutWireLimit
  jOutColumnsLimit shield3bOutJointGeo encodeInstalledJOut)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins JTreeId JEndpointMTreeId jTreeDepth jLeafSalt)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV1OpeningTranscript jV2StageTag jV2StageTranscript)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre eiPost ebPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP cBlkGeom topBlk_geom topBlk_cov)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn
  (ptLen_of_sliceSpecJ jHdrFixedProg_ptLen jBlkChainFixedProg_ptLen_resIndepH
   jOutcFixedProg_ptLen_resIndepH
   blockTowerFixedProg_ptLen_resIndepH jointTowerFixedProg_ptLen_resIndepH
   shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity encFp2s_length trChallengeFp2VecKeyed_res
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity zkBMaskFixedProg_ptLen
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape hiding nonVacuitySpec nonVacuity
open private packCandidate nativeTake sortedUnique from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private columnShape openingShape slotShapeOk from ZK60Formal.Lib.SegmentRun.JHonest.InWire
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. Pure Wire Encoders: Byte Splitting and `.isOk` Shape Invariance -/

section PureWireShape

theorem jTake_append {n : ℕ} {a b : List UInt8} (ha : a.length = n) :
    jTake n (a ++ b) = .ok (a, b) := by
  unfold jTake
  have hle : n ≤ (a ++ b).length := by rw [List.length_append, ha]; omega
  rw [ite_eq_left hle, List.take_left' ha, List.drop_left' ha]

theorem nativeTake_append {n : ℕ} {a b : List UInt8} (ha : a.length = n) :
    nativeTake n (a ++ b) = .ok (a, b) := by
  unfold nativeTake
  rw [rdBytes_enc a b n ha]

private theorem flatMap_dig_toList_length :
    ∀ (ds : List Dig), (ds.flatMap List.Vector.toList).length = ds.length * 32
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, List.length_append, d.toList_length, flatMap_dig_toList_length ds, List.length_cons]
    ring

theorem colCanon_of_lt {c : Column} (h : ∀ w ∈ c.col, w.v < P64) : ColCanon c := by
  intro w hw
  have hlt := h w hw
  have hp : P64.toNat = gP := by decide
  rw [UInt64.lt_iff_toNat_lt, hp] at hlt
  exact hlt

theorem encColumn_length_of_shape {rows depth : ℕ} {c : Column}
    (hc : c.col.length = rows) (hp : c.path.length = depth) :
    (encColumn c).length = 8 + rows * 8 + 32 + depth * 32 := by
  unfold encColumn
  have hl1 : (le64 (UInt64.ofNat c.j)).length = 8 := by simp [le64, leBytes_length]
  have hl2 : (c.col.flatMap Fp.toBytes).length = rows * 8 := by
    rw [flatMap_fp_toBytes_length, hc]; ring
  have hl3 : c.salt.toList.length = 32 := c.salt.toList_length
  have hl4 : (c.path.flatMap List.Vector.toList).length = depth * 32 := by
    rw [flatMap_dig_toList_length, hp]
  simp only [List.length_append, hl1, hl2, hl3, hl4]; omega

theorem flatMap_encColumn_length {count rows depth : ℕ} {cols : List Column}
    (hlen : cols.length = count)
    (hc : ∀ c ∈ cols, c.col.length = rows ∧ c.path.length = depth) :
    (cols.flatMap encColumn).length = count * (8 + rows * 8 + 32 + depth * 32) := by
  induction cols generalizing count with
  | nil => subst hlen; simp
  | cons c rest ih =>
    cases count with
    | zero => cases hlen
    | succ m =>
      have h1 := hc c List.mem_cons_self
      rw [List.flatMap_cons, List.length_append, encColumn_length_of_shape h1.1 h1.2,
        ih (Nat.succ.inj hlen) (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
      ring

theorem flatMap_encFp2s_length {groups vec : ℕ} {vs : List (List Fp2)}
    (hlen : vs.length = groups) (hv : ∀ v ∈ vs, v.length = vec) :
    (vs.flatMap encFp2s).length = groups * (vec * 16) := by
  induction vs generalizing groups with
  | nil => subst hlen; simp
  | cons v rest ih =>
    cases groups with
    | zero => cases hlen
    | succ m =>
      rw [List.flatMap_cons, List.length_append, encFp2s_length, hv v List.mem_cons_self,
        ih (Nat.succ.inj hlen) (fun x hx => hv x (List.mem_cons_of_mem _ hx))]
      ring

theorem encMask_length_of_shape {g : Geom} {m : Block.MaskOpening} {pos : List ℕ}
    (hm : MaskOpenShape g m pos) :
    (encMask m).length = g.maskLen := by
  obtain ⟨hq, hp, hc, -, hall⟩ := hm
  unfold encMask Geom.maskLen
  rw [List.length_append, List.length_append, encFp2s_length, encFp2s_length, hq, hp,
    flatMap_encColumn_length hc (fun c hcm => ⟨(hall c hcm).2.1, (hall c hcm).2.2.1⟩)]
  ring

theorem encHiding_length_of_shape {d : Dim} {groups rows : ℕ} {o : Block.OpeningZk} {pos : List ℕ}
    (ho : OpenZkShape d groups rows o pos) :
    (encHiding o).length = d.openingLen groups rows := by
  obtain ⟨hg, hgv, hp, hc, -, hall⟩ := ho
  unfold encHiding Dim.openingLen
  rw [List.length_append, List.length_append, flatMap_encFp2s_length hg hgv, encFp2s_length, hp,
    flatMap_encColumn_length hc (fun c hcm => ⟨(hall c hcm).2.1, (hall c hcm).2.2.1⟩)]
  ring

theorem flatMap_encSlot_length :
    ∀ (specs : List ((ℕ × ℕ × ℕ) × ℕ)) (sps : List SlotProof) (hlen : sps.length = specs.length),
      (∀ (j : ℕ) (hj : j < sps.length), SlotProofShape (specs[j]'(by omega)) sps[j]) →
      (sps.flatMap encSlot).length = (specs.map slotLen).sum
  | [], [], _, _ => rfl
  | sp :: rs, p :: ps, hlen, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at h0
    have hrest := flatMap_encSlot_length rs ps (Nat.succ.inj hlen) fun j hj =>
      hall (j + 1) (Nat.succ_lt_succ hj)
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      encSlot_length sp p h0.1 h0.2.1 h0.2.2, hrest]
    unfold slotLen; ring
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen

theorem flatMap_encHiding_closes_length :
    ∀ (cs : List (Dim × ℕ × ℕ)) (os : List Block.OpeningZk),
      List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) cs os →
      (os.flatMap encHiding).length = (cs.map fun c => c.1.openingLen c.2.1 c.2.2).sum
  | [], [], .nil => rfl
  | c :: cs, o :: os, .cons ⟨_, ho⟩ hrest => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      encHiding_length_of_shape ho, flatMap_encHiding_closes_length cs os hrest]

private theorem forall₂_getElem_of {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (j : ℕ) (h1 : j < l₁.length) (h2 : j < l₂.length), R l₁[j] l₂[j]
  | [], [], .nil, _, h1, _ => by cases h1
  | _ :: _, _ :: _, .cons hr _, 0, _, _ => hr
  | _ :: _, _ :: _, .cons _ ht, j + 1, h1, h2 =>
    forall₂_getElem_of ht j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem validateStageWireShape_of_shapes (g : StageGeom) (seg : StageSeg)
    (hgt : g.g.slots.length = g.g.terms.length) (hmdom : g.g.maskDom = 2 ^ g.g.maskPath)
    (hslLen : seg.core.slots.length = g.g.slots.length)
    (hslSh : ∀ (j : ℕ) (hj : j < seg.core.slots.length),
      SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg.core.slots[j])
    (hbr : seg.bRoot.isSome = g.hasB)
    {posM posA posH : List ℕ}
    (hM : MaskOpenShape g.g seg.core.maskOpen posM)
    (hA : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg.core.aOpen posA)
    (hH : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg.core.hOpen posH)
    (hCl : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg.closes) :
    validateStageWireShape g seg = .ok () := by
  have hclLen : seg.closes.length = g.closes.length := hCl.length_eq.symm
  have hzipLen : (g.g.slots.zip g.g.terms).length = g.g.slots.length := by simp [hgt]
  have hslAll : ((g.g.slots.zip g.g.terms).zip seg.core.slots).all (fun x => slotShapeOk x.1 x.2) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj1 : j < (g.g.slots.zip g.g.terms).length := by simp at hj; omega
    have hj2 : j < seg.core.slots.length := by simp at hj; omega
    have hsj := hslSh j hj2
    simp only [List.getElem_zip] at hsj ⊢
    unfold slotShapeOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hsj.1, hsj.2.2⟩, fun r hr => hsj.2.1 r hr⟩
  have hopenOk : ∀ (d : Dim) (gr rw_ : ℕ) (o : Block.OpeningZk) (pos : List ℕ),
      OpenZkShape d gr rw_ o pos → openingShape d gr rw_ o = true := by
    intro d gr rw_ o pos ho
    obtain ⟨hg, hgv, hp, hc, -, hall⟩ := ho
    unfold openingShape columnShape
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hg, fun v hv => hgv v hv⟩, hp, hc⟩, fun c hcm =>
      ⟨(hall c hcm).1, (hall c hcm).2.1, (hall c hcm).2.2.1⟩⟩
  have hclAll : (g.closes.zip seg.closes).all (fun x => openingShape x.1.1 x.1.2.1 x.1.2.2 x.2) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj1 : j < g.closes.length := by simp at hj; omega
    have hj2 : j < seg.closes.length := by simp at hj; omega
    simp only [List.getElem_zip]
    obtain ⟨pos, ho⟩ := forall₂_getElem_of hCl j hj1 hj2
    exact hopenOk _ _ _ _ pos ho
  have hmOk : (decide (seg.core.maskOpen.q.length = g.g.maskVec ∧
      seg.core.maskOpen.prox.length = g.g.maskVec ∧
      seg.core.maskOpen.columns.length = g.g.maskChecks) &&
      seg.core.maskOpen.columns.all (columnShape g.g.maskDom g.g.mRows g.g.maskPath)) = true := by
    obtain ⟨hq, hp, hc, -, hall⟩ := hM
    unfold columnShape
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hq, hp, hc⟩, fun c hcm => ⟨hmdom.symm ▸ (hall c hcm).1, (hall c hcm).2.1, (hall c hcm).2.2.1⟩⟩
  unfold validateStageWireShape
  simp only [hslLen, hgt, ne_eq, not_true_eq_false, decide_false, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hslAll, Bool.not_true, hbr, hclLen, hmOk,
    hopenOk _ _ _ _ posA hA, hopenOk _ _ _ _ posH hH, hclAll, Bool.and_self]

/-- Exact byte split and length of `encStage` when `g.hasB = false` (`IN-C` and `OUT-C`). -/
theorem encStage_split (g : StageGeom) (binding start endTag : Dig) (seg : StageSeg)
    (hmag : g.magic.length = 8) (hgt : g.g.slots.length = g.g.terms.length)
    (hhasB : g.hasB = false) (hbr : seg.bRoot = none)
    (hslLen : seg.core.slots.length = g.g.slots.length)
    (hslSh : ∀ (j : ℕ) (hj : j < seg.core.slots.length),
      SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg.core.slots[j])
    {posM posA posH : List ℕ}
    (hM : MaskOpenShape g.g seg.core.maskOpen posM)
    (hA : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg.core.aOpen posA)
    (hH : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg.core.hOpen posH)
    (hCl : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg.closes) :
    let hdr := g.magic ++ binding.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ start.toList
    let body := seg.core.aRoot.toList ++ seg.core.hRoot.toList ++ seg.core.maskRoot.toList ++ seg.core.slots.flatMap encSlot
    let groups := encMask seg.core.maskOpen ++ encHiding seg.core.aOpen ++ encHiding seg.core.hOpen ++ seg.closes.flatMap encHiding
    hdr.length = runHeader ∧
    body.length = 3 * 32 + g.g.slotsLen ∧
    (encStage g binding start seg endTag) = hdr ++ body ++ groups ++ endTag.toList ∧
    (encStage g binding start seg endTag).length = g.len := by
  intro hdr body groups
  have h1 : hdr.length = runHeader := by
    dsimp only [hdr]
    simp only [List.length_append, hmag, binding.toList_length, start.toList_length, le64, leBytes_length, runHeader]
  have h2 : body.length = 3 * 32 + g.g.slotsLen := by
    dsimp only [body]; unfold Geom.slotsLen
    have hsl := flatMap_encSlot_length (g.g.slots.zip g.g.terms) seg.core.slots (by simp [hslLen, hgt]) hslSh
    simp only [List.length_append, seg.core.aRoot.toList_length, seg.core.hRoot.toList_length,
      seg.core.maskRoot.toList_length, hsl]
  have h3 : encStage g binding start seg endTag = hdr ++ body ++ groups ++ endTag.toList := by
    unfold encStage encCore
    rw [hbr]
    dsimp only [encOpt, hdr, body, groups]
    simp only [List.nil_append, List.append_assoc]
  have h4 : (encStage g binding start seg endTag).length = g.len := by
    rw [h3, List.length_append, List.length_append, List.length_append, h1, h2, endTag.toList_length]
    dsimp only [groups]
    rw [List.length_append, List.length_append, List.length_append,
      encMask_length_of_shape hM, encHiding_length_of_shape hA, encHiding_length_of_shape hH,
      flatMap_encHiding_closes_length g.closes seg.closes hCl]
    unfold StageGeom.len runHeader
    rw [hhasB]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  exact ⟨h1, h2, h3, h4⟩

private theorem flatten_length_const (n : ℕ) :
    ∀ (cs : List (List UInt8)), (∀ c ∈ cs, c.length = n) → cs.flatten.length = cs.length * n
  | [], _ => by simp
  | c :: rs, hc => by
    rw [List.flatten_cons, List.length_append, hc c List.mem_cons_self,
      flatten_length_const n rs (fun z hz => hc z (List.mem_cons_of_mem _ hz)), List.length_cons]
    ring

/-- Exact `packCandidate` totality + pure-position length for `cols.flatMap encColumn`. -/
theorem packCandidate_encColumns_ok (D : Columns) (extent : ℕ)
    (hlim : jOutColumnsLimit D.count D.rows D.depth = .ok extent)
    (cols : List Column) (hlen : cols.length = D.count)
    (hwell : ∀ c ∈ cols, c.j < 2 ^ D.depth ∧ c.col.length = D.rows ∧ c.path.length = D.depth) :
    ∃ compact : List UInt8,
      packCandidate D (cols.flatMap encColumn) = .ok compact ∧
      compact.length =
        8 * (cols.map Column.j).length +
        (sortedUnique (cols.map Column.j)).length * (8 * D.rows + 32) +
        32 * frontierCount D.depth (sortedUnique (cols.map Column.j)) := by
  let items := cols.map fun c => (c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path)
  have hflat : cols.flatMap encColumn = items.flatMap encRec := by
    simp only [items, List.flatMap_map]
    exact List.flatMap_congr fun c _ => encColumn_eq_encRec c
  have hws : ∀ x ∈ items, x.1 < 2 ^ D.depth ∧ x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have h := hwell c hc
    exact ⟨h.1, by rw [List.length_append, flatMap_fp_toBytes_length, h.2.1, c.salt.toList_length], h.2.2⟩
  obtain ⟨cL, fr, hcLen, hcMem, -, hfrLen, hpk⟩ :=
    packCandidate_ok_of_items D extent hlim items (by simp [items, hlen]) hws
  have hposEq : items.map Prod.fst = cols.map Column.j := by
    simp [items, List.map_map, Function.comp_def]
  have hposBytes : ((items.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat)).length = 8 * (cols.map Column.j).length := by
    rw [hposEq]
    induction (cols.map Column.j) with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have h8 : (le64 (UInt64.ofNat p)).length = 8 := by simp [le64, leBytes_length]
      dsimp only [Function.comp_apply]; rw [h8]; ring
  refine ⟨_, hflat.symm ▸ hpk, ?_⟩
  rw [List.length_append, List.length_append, hposBytes, flatten_length_const _ cL hcMem, hcLen, hfrLen, hposEq]

private theorem jOutColumnsLimit_val {c r d e : ℕ} (h : jOutColumnsLimit c r d = .ok e) :
    e = c * (8 + r * 8 + 32 + d * 32) := by
  unfold jOutColumnsLimit at h
  dsimp only at h
  split_ifs at h
  cases h
  ring

/-- `groupPackPure` `.isOk` and output byte length depend ONLY on `(d, cols.map Column.j)`. -/
theorem groupPackPure_shape_eq (d : Group) (extent : ℕ)
    (hlim : groupBound d = .ok extent) (hd64 : d.columns.depth ≤ 64) (hpos : 0 < d.columns.count)
    {clear₁ clear₂ : List UInt8} (hcl₁ : clear₁.length = d.clear) (hcl₂ : clear₂.length = d.clear)
    {cols₁ cols₂ : List Column}
    (hl₁ : cols₁.length = d.columns.count) (hl₂ : cols₂.length = d.columns.count)
    (hposEq : cols₁.map Column.j = cols₂.map Column.j)
    (hw₁ : ∀ c ∈ cols₁, c.j < 2 ^ d.columns.depth ∧ c.col.length = d.columns.rows ∧ c.path.length = d.columns.depth ∧ ∀ w ∈ c.col, w.v < P64)
    (hw₂ : ∀ c ∈ cols₂, c.j < 2 ^ d.columns.depth ∧ c.col.length = d.columns.rows ∧ c.path.length = d.columns.depth ∧ ∀ w ∈ c.col, w.v < P64) :
    (groupPackPure d (clear₁ ++ cols₁.flatMap encColumn)).isOk =
      (groupPackPure d (clear₂ ++ cols₂.flatMap encColumn)).isOk ∧
    ∀ b₁ b₂,
      groupPackPure d (clear₁ ++ cols₁.flatMap encColumn) = .ok b₁ →
      groupPackPure d (clear₂ ++ cols₂.flatMap encColumn) = .ok b₂ →
      b₁.length = b₂.length := by
  have hextVal : extent = d.columns.count * (8 + d.columns.rows * 8 + 32 + d.columns.depth * 32) :=
    jOutColumnsLimit_val hlim
  have h64 : 2 ^ d.columns.depth ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hd64
  have hpre : ∀ (clear : List UInt8) (cols : List Column),
      clear.length = d.clear → cols.length = d.columns.count →
      (∀ c ∈ cols, c.j < 2 ^ d.columns.depth ∧ c.col.length = d.columns.rows ∧ c.path.length = d.columns.depth ∧ ∀ w ∈ c.col, w.v < P64) →
      ∃ first, gpPre d (clear ++ cols.flatMap encColumn) = .ok ((clear, cols.flatMap encColumn), first) := by
    intro clear cols hcl hl hw
    cases cols with
    | nil => simp only [List.length_nil] at hl; omega
    | cons c0 cs =>
      have hc0 := hw c0 List.mem_cons_self
      have hlenE : ((c0 :: cs).flatMap encColumn).length = extent := by
        rw [flatMap_encColumn_length hl (fun c hcm => ⟨(hw c hcm).2.1, (hw c hcm).2.2.1⟩), ← hextVal]
      have hrd : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth ((c0 :: cs).flatMap encColumn) =
          .ok (c0, cs.flatMap encColumn) := by
        rw [List.flatMap_cons]
        exact rdColumn_enc d.columns.rows (2 ^ d.columns.depth) d.columns.depth c0
          (colCanon_of_lt hc0.2.2.2) hc0.1 h64 hc0.2.1 hc0.2.2.1 _
      refine ⟨c0, ?_⟩
      unfold gpPre
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hlim, jTake_append hcl, hlenE,
        ne_eq, not_true_eq_false, ↓reduceIte, hrd]
  obtain ⟨f₁, hgp₁⟩ := hpre clear₁ cols₁ hcl₁ hl₁ hw₁
  obtain ⟨f₂, hgp₂⟩ := hpre clear₂ cols₂ hcl₂ hl₂ hw₂
  obtain ⟨pk₁, hpk₁, hlen₁⟩ := packCandidate_encColumns_ok d.columns extent hlim cols₁ hl₁
    (fun c hc => ⟨(hw₁ c hc).1, (hw₁ c hc).2.1, (hw₁ c hc).2.2.1⟩)
  obtain ⟨pk₂, hpk₂, hlen₂⟩ := packCandidate_encColumns_ok d.columns extent hlim cols₂ hl₂
    (fun c hc => ⟨(hw₂ c hc).1, (hw₂ c hc).2.1, (hw₂ c hc).2.2.1⟩)
  have hpkLenEq : pk₁.length = pk₂.length := by rw [hlen₁, hlen₂, hposEq]
  unfold groupPackPure
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgp₁, hgp₂, hpk₁, hpk₂, hpkLenEq]
  split_ifs with hsz
  · exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · refine ⟨rfl, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    rw [← Except.ok.inj hb₁, ← Except.ok.inj hb₂]
    simp only [List.length_append, hcl₁, hcl₂, leBytes_length, hpkLenEq]

def outClearLen (g : StageGeom) : ℕ → ℕ
  | 0 => 2 * g.g.maskVec * 16
  | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
  | 2 => (g.g.hGroups + 1) * g.g.blk.vec * 16
  | _ => 0

/-- `packOutPure` `.isOk` and output byte length depend ONLY on `(g, i, cols.map Column.j)`. -/
theorem packOutPure_shape_eq (g : StageGeom) (i : ℕ) (d : Columns) (extent clearLen : ℕ)
    (hcol : outColumns g i = some d)
    (hlim : jOutColumnsLimit d.count d.rows d.depth = .ok extent)
    (hclr : clearLen = outClearLen g i)
    (hi : i < 3)
    {clear₁ clear₂ : List UInt8} (hcl₁ : clear₁.length = clearLen) (hcl₂ : clear₂.length = clearLen)
    {cols₁ cols₂ : List Column}
    (hl₁ : cols₁.length = d.count) (hl₂ : cols₂.length = d.count)
    (hposEq : cols₁.map Column.j = cols₂.map Column.j)
    (hw₁ : ∀ c ∈ cols₁, c.j < 2 ^ d.depth ∧ c.col.length = d.rows ∧ c.path.length = d.depth)
    (hw₂ : ∀ c ∈ cols₂, c.j < 2 ^ d.depth ∧ c.col.length = d.rows ∧ c.path.length = d.depth) :
    (packOutPure g i (clear₁ ++ cols₁.flatMap encColumn)).isOk =
      (packOutPure g i (clear₂ ++ cols₂.flatMap encColumn)).isOk ∧
    ∀ b₁ b₂,
      packOutPure g i (clear₁ ++ cols₁.flatMap encColumn) = .ok b₁ →
      packOutPure g i (clear₂ ++ cols₂.flatMap encColumn) = .ok b₂ →
      b₁.length = b₂.length := by
  have hextVal : extent = d.count * (8 + d.rows * 8 + 32 + d.depth * 32) :=
    jOutColumnsLimit_val hlim
  have hpre : ∀ (clear : List UInt8) (cols : List Column),
      clear.length = clearLen → cols.length = d.count →
      (∀ c ∈ cols, c.j < 2 ^ d.depth ∧ c.col.length = d.rows ∧ c.path.length = d.depth) →
      poPre g i (clear ++ cols.flatMap encColumn) = .ok (d, clear, cols.flatMap encColumn) := by
    intro clear cols hcl hl hw
    have hlenE : (cols.flatMap encColumn).length = extent := by
      rw [flatMap_encColumn_length hl (fun c hcm => ⟨(hw c hcm).2.1, (hw c hcm).2.2⟩), ← hextVal]
    unfold poPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hcol, hlim]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with hi0 | hi1 | hi2
    · have hcl' : clear.length = 2 * g.g.maskVec * 16 := by rw [hcl, hclr, hi0]; rfl
      rw [hi0]; simp only [nativeTake_append hcl', hlenE, ne_eq, not_true_eq_false, ↓reduceIte]
    · have hcl' : clear.length = (g.g.aGroups + 1) * g.g.blk.vec * 16 := by rw [hcl, hclr, hi1]; rfl
      rw [hi1]; simp only [nativeTake_append hcl', hlenE, ne_eq, not_true_eq_false, ↓reduceIte]
    · have hcl' : clear.length = (g.g.hGroups + 1) * g.g.blk.vec * 16 := by rw [hcl, hclr, hi2]; rfl
      rw [hi2]; simp only [nativeTake_append hcl', hlenE, ne_eq, not_true_eq_false, ↓reduceIte]
  have hpo₁ := hpre clear₁ cols₁ hcl₁ hl₁ hw₁
  have hpo₂ := hpre clear₂ cols₂ hcl₂ hl₂ hw₂
  obtain ⟨pk₁, hpk₁, hlen₁⟩ := packCandidate_encColumns_ok d extent hlim cols₁ hl₁ hw₁
  obtain ⟨pk₂, hpk₂, hlen₂⟩ := packCandidate_encColumns_ok d extent hlim cols₂ hl₂ hw₂
  have hpkLenEq : pk₁.length = pk₂.length := by rw [hlen₁, hlen₂, hposEq]
  unfold packOutPure
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hpo₁, hpo₂, hpk₁, hpk₂, hpkLenEq]
  split_ifs with hsz
  · exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · refine ⟨rfl, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    rw [← Except.ok.inj hb₁, ← Except.ok.inj hb₂]
    simp only [List.length_append, hcl₁, hcl₂, leBytes_length, hpkLenEq]

/-- `packMaskPure` `.isOk` and output byte length depend ONLY on `(g, m.columns.map Column.j)`. -/
theorem packMaskPure_shape_eq (g : Geom) (extent : ℕ)
    (hlim : retainedMaskExtent g = .ok extent)
    {m₁ m₂ : Block.MaskOpening} {pos : List ℕ}
    (hm₁ : MaskOpenShape g m₁ pos) (hm₂ : MaskOpenShape g m₂ pos) :
    (packMaskPure g m₁).isOk = (packMaskPure g m₂).isOk ∧
    ∀ b₁ b₂, packMaskPure g m₁ = .ok b₁ → packMaskPure g m₂ = .ok b₂ → b₁.length = b₂.length := by
  have hextVal : extent = g.maskChecks * (8 + g.mRows * 8 + 32 + g.maskPath * 32) :=
    jOutColumnsLimit_val hlim
  have hl₁ : (m₁.columns.flatMap encColumn).length = extent := by
    rw [flatMap_encColumn_length hm₁.2.2.1 (fun c hc => ⟨(hm₁.2.2.2.2 c hc).2.1, (hm₁.2.2.2.2 c hc).2.2.1⟩), ← hextVal]
  have hl₂ : (m₂.columns.flatMap encColumn).length = extent := by
    rw [flatMap_encColumn_length hm₂.2.2.1 (fun c hc => ⟨(hm₂.2.2.2.2 c hc).2.1, (hm₂.2.2.2.2 c hc).2.2.1⟩), ← hextVal]
  obtain ⟨pk₁, hpk₁, hlen₁⟩ := packCandidate_encColumns_ok (maskColumns g) extent hlim m₁.columns hm₁.2.2.1
    (fun c hc => ⟨(hm₁.2.2.2.2 c hc).1, (hm₁.2.2.2.2 c hc).2.1, (hm₁.2.2.2.2 c hc).2.2.1⟩)
  obtain ⟨pk₂, hpk₂, hlen₂⟩ := packCandidate_encColumns_ok (maskColumns g) extent hlim m₂.columns hm₂.2.2.1
    (fun c hc => ⟨(hm₂.2.2.2.2 c hc).1, (hm₂.2.2.2.2 c hc).2.1, (hm₂.2.2.2.2 c hc).2.2.1⟩)
  have hpkLenEq : pk₁.length = pk₂.length := by rw [hlen₁, hlen₂, hm₁.2.2.2.1, hm₂.2.2.2.1]
  unfold packMaskPure
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hlim, hl₁, hl₂,
    ne_eq, not_true_eq_false, ↓reduceIte, hpk₁, hpk₂, hpkLenEq]
  split_ifs with hsz
  · exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · refine ⟨rfl, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    rw [← Except.ok.inj hb₁, ← Except.ok.inj hb₂]
    simp only [List.length_append, encFp2s_length, hm₁.1, hm₂.1, hm₁.2.1, hm₂.2.1, leBytes_length, hpkLenEq]

/-- Pure `encodeBlockJPure` `.isOk` equality on equal-shape frames with equal tower byte length. -/
theorem encodeBlockJPure_isOk_eq (g : Geom) (k : Fin blocks) (extent : ℕ)
    (hgt : g.slots.length = g.terms.length)
    (hlim : retainedMaskExtent g = .ok extent) (hdom : g.maskDom = 2 ^ g.maskPath)
    (b₁ b₂ s₁ s₂ e₁ e₂ : Dig) {f₁ f₂ : JFrame} {pos : List ℕ}
    (hsl₁ : f₁.slots.length = g.slots.length) (hsl₂ : f₂.slots.length = g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < f₁.slots.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) f₁.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < f₂.slots.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) f₂.slots[j])
    (hm₁ : MaskOpenShape g f₁.maskOpen pos) (hm₂ : MaskOpenShape g f₂.maskOpen pos)
    (htow : f₁.tower.length = f₂.tower.length) :
    (encodeBlockJPure g true k f₁ b₁ s₁ e₁).isOk = (encodeBlockJPure g true k f₂ b₂ s₂ e₂).isOk := by
  have hvalEq : jValidates g blockTowerCap f₁ = jValidates g blockTowerCap f₂ := by
    have hv : ∀ (f : JFrame) (hsl : f.slots.length = g.slots.length),
        (∀ (j : ℕ) (hj : j < f.slots.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) f.slots[j]) →
        MaskOpenShape g f.maskOpen pos →
        jValidates g blockTowerCap f = decide (0 < f.tower.length ∧ f.tower.length ≤ blockTowerCap) := by
      intro f hsl hsh hm
      have hzip : (f.slots.zip (g.slots.zip g.terms)).all (fun p =>
          decide (p.1.rounds.length = p.2.1.1 + p.2.1.2.1) &&
          p.1.rounds.all (fun r => decide (r.length = p.2.1.2.2 + 1)) &&
          decide (p.1.terms.length = p.2.2)) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj1 : j < f.slots.length := by simp only [List.length_zip] at hj; omega
        have hj2 : j < (g.slots.zip g.terms).length := by simp only [List.length_zip, hgt, min_self] at hj ⊢; omega
        have hsj := hsh j hj1
        simp only [List.getElem_zip] at hsj ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨hsj.1, fun r hr => hsj.2.1 r hr⟩, hsj.2.2⟩
      have hmCol : f.maskOpen.columns.all (fun c => decide (c.j < g.maskDom) && decide (c.col.length = g.mRows) && decide (c.path.length = g.maskPath)) = true := by
        apply List.all_eq_true.mpr
        intro c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hdom.symm ▸ (hm.2.2.2.2 c hc).1, (hm.2.2.2.2 c hc).2.1⟩, (hm.2.2.2.2 c hc).2.2.1⟩
      have hne : (!f.tower.isEmpty) = decide (0 < f.tower.length) := by
        cases f.tower <;> simp
      unfold jValidates
      simp only [hsl, hzip, hm.1, hm.2.1, hm.2.2.1, hmCol, hne, decide_true, Bool.true_and]
      cases h1 : decide (0 < f.tower.length) <;> cases h2 : decide (f.tower.length ≤ blockTowerCap) <;> simp_all
    rw [hv f₁ hsl₁ hsh₁ hm₁, hv f₂ hsl₂ hsh₂ hm₂, htow]
  have hslotLenEq : (f₁.slots.flatMap encSlot).length = (f₂.slots.flatMap encSlot).length := by
    rw [flatMap_encSlot_length (g.slots.zip g.terms) f₁.slots (by simp [hsl₁, hgt]) hsh₁,
      flatMap_encSlot_length (g.slots.zip g.terms) f₂.slots (by simp [hsl₂, hgt]) hsh₂]
  obtain ⟨hmOk, hmLen⟩ := packMaskPure_shape_eq g extent hlim hm₁ hm₂
  unfold encodeBlockJPure ebPost
  simp only [Bind.bind, Except.bind, hgt, ne_eq, not_true_eq_false, hvalEq]
  cases hjl : jLimit g blocks (k.val + 1) true blockTowerCap with
  | error _ => rfl
  | ok lim =>
    dsimp only
    split_ifs with hv
    · rfl
    · cases hp₁ : packMaskPure g f₁.maskOpen with
      | error _ =>
        cases hp₂ : packMaskPure g f₂.maskOpen with
        | error _ => rfl
        | ok _ => rw [hp₁, hp₂] at hmOk; cases hmOk
      | ok m₁ =>
        cases hp₂ : packMaskPure g f₂.maskOpen with
        | error _ => rw [hp₁, hp₂] at hmOk; cases hmOk
        | ok m₂ =>
          dsimp only
          have hmL : m₁.length = m₂.length := hmLen m₁ m₂ hp₁ hp₂
          have hbytesLen :
              (ZK60.J.Blk.jMagic ++ b₁.toList ++ le64 (UInt64.ofNat segments) ++ le64 (UInt64.ofNat (k.val + 1)) ++
                s₁.toList ++ f₁.aRoot.toList ++ f₁.hRoot.toList ++ f₁.maskRoot.toList ++
                f₁.slots.flatMap encSlot ++ m₁ ++ leBytes 4 f₁.tower.length ++ f₁.tower ++ e₁.toList).length =
              (ZK60.J.Blk.jMagic ++ b₂.toList ++ le64 (UInt64.ofNat segments) ++ le64 (UInt64.ofNat (k.val + 1)) ++
                s₂.toList ++ f₂.aRoot.toList ++ f₂.hRoot.toList ++ f₂.maskRoot.toList ++
                f₂.slots.flatMap encSlot ++ m₂ ++ leBytes 4 f₂.tower.length ++ f₂.tower ++ e₂.toList).length := by
            simp only [List.length_append, b₁.toList_length, b₂.toList_length, s₁.toList_length, s₂.toList_length,
              f₁.aRoot.toList_length, f₂.aRoot.toList_length, f₁.hRoot.toList_length, f₂.hRoot.toList_length,
              f₁.maskRoot.toList_length, f₂.maskRoot.toList_length, hslotLenEq, hmL, leBytes_length, htow,
              e₁.toList_length, e₂.toList_length]
          rw [hbytesLen]
          split_ifs <;> rfl

/-- Pure `encodeInJPure` `.isOk` equality on equal-shape IN-C segments with identical opened positions. -/
theorem encodeInJPure_isOk_eq (g : StageGeom) (ed : Dim) (epRows : ℕ)
    (hgeom : jInWireGeomOk g = true) (hmag : g.magic.length = 8)
    (hgt : g.g.slots.length = g.g.terms.length) (hhasB : g.hasB = false)
    (hcloses : g.closes = [(ed, 1, epRows)])
    (hmdom : g.g.maskDom = 2 ^ g.g.maskPath) (hbenc : g.g.blk.encCols = 2 ^ g.g.blk.path)
    (heenc : ed.encCols = 2 ^ ed.path)
    (hdM64 : g.g.maskPath ≤ 64) (hdB64 : g.g.blk.path ≤ 64) (hdE64 : ed.path ≤ 64)
    (hposM : 0 < g.g.maskChecks) (hposB : 0 < g.g.blk.checks) (hposE : 0 < ed.checks)
    (e0 e1 e2 e3 : ℕ)
    (hb0 : jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0)
    (hb1 : jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1)
    (hb2 : jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2)
    (hb3 : jOutColumnsLimit ed.checks epRows ed.path = .ok e3)
    (r₁ r₂ b₁ b₂ s₁ s₂ en₁ en₂ : Dig)
    {seg₁ seg₂ : StageSeg} {cl₁ cl₂ : Block.OpeningZk}
    {posM posA posH posT : List ℕ}
    (hbr₁ : seg₁.bRoot = none) (hbr₂ : seg₂.bRoot = none)
    (hcl₁ : seg₁.closes = [cl₁]) (hcl₂ : seg₂.closes = [cl₂])
    (hsl₁ : seg₁.core.slots.length = g.g.slots.length) (hsl₂ : seg₂.core.slots.length = g.g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < seg₁.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₁.core.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < seg₂.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₂.core.slots[j])
    (hM₁ : MaskOpenShape g.g seg₁.core.maskOpen posM) (hM₂ : MaskOpenShape g.g seg₂.core.maskOpen posM)
    (hA₁ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₁.core.aOpen posA)
    (hA₂ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₂.core.aOpen posA)
    (hH₁ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₁.core.hOpen posH)
    (hH₂ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₂.core.hOpen posH)
    (hT₁ : OpenZkShape ed 1 epRows cl₁ posT) (hT₂ : OpenZkShape ed 1 epRows cl₂ posT) :
    (encodeInJPure g seg₁ r₁ b₁ s₁ en₁).isOk = (encodeInJPure g seg₂ r₂ b₂ s₂ en₂).isOk := by
  have hClF₁ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₁.closes := by
    rw [hcloses, hcl₁]; exact .cons ⟨posT, hT₁⟩ .nil
  have hClF₂ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₂.closes := by
    rw [hcloses, hcl₂]; exact .cons ⟨posT, hT₂⟩ .nil
  have hval₁ := validateStageWireShape_of_shapes g seg₁ hgt hmdom hsl₁ hsh₁ (by rw [hbr₁, hhasB]; rfl) hM₁ hA₁ hH₁ hClF₁
  have hval₂ := validateStageWireShape_of_shapes g seg₂ hgt hmdom hsl₂ hsh₂ (by rw [hbr₂, hhasB]; rfl) hM₂ hA₂ hH₂ hClF₂
  obtain ⟨hhL₁, hbL₁, hsp₁, hl₁⟩ := encStage_split g b₁ s₁ en₁ seg₁ hmag hgt hhasB hbr₁ hsl₁ hsh₁ hM₁ hA₁ hH₁ hClF₁
  obtain ⟨hhL₂, hbL₂, hsp₂, hl₂⟩ := encStage_split g b₂ s₂ en₂ seg₂ hmag hgt hhasB hbr₂ hsl₂ hsh₂ hM₂ hA₂ hH₂ hClF₂
  have hpfx : jInWirePrefix g - runHeader = 3 * 32 + g.g.slotsLen := by
    unfold jInWirePrefix; omega
  have hei₁ : eiPre g seg₁ b₁ s₁ en₁ = .ok (
      g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList,
      seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot,
      encMask seg₁.core.maskOpen ++ encHiding seg₁.core.aOpen ++ encHiding seg₁.core.hOpen ++ encHiding cl₁ ++ en₁.toList) := by
    unfold eiPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval₁, hl₁, ne_eq, not_true_eq_false]
    rw [hsp₁, List.append_assoc, List.append_assoc, jTake_append hhL₁, hpfx]
    dsimp only
    rw [jTake_append hbL₁, hcl₁, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hei₂ : eiPre g seg₂ b₂ s₂ en₂ = .ok (
      g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList,
      seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot,
      encMask seg₂.core.maskOpen ++ encHiding seg₂.core.aOpen ++ encHiding seg₂.core.hOpen ++ encHiding cl₂ ++ en₂.toList) := by
    unfold eiPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval₂, hl₂, ne_eq, not_true_eq_false]
    rw [hsp₂, List.append_assoc, List.append_assoc, jTake_append hhL₂, hpfx]
    dsimp only
    rw [jTake_append hbL₂, hcl₂, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  -- Check each group's exact length = clear + extent
  have hlen0 : ∀ m, MaskOpenShape g.g m posM → (encMask m).length = 2 * g.g.maskVec * 16 + e0 := by
    intro m hm; rw [encMask_length_of_shape hm, jOutColumnsLimit_val hb0]; unfold Geom.maskLen; ring
  have hlen1 : ∀ o, OpenZkShape g.g.blk g.g.aGroups g.g.aRows o posA →
      (encHiding o).length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + e1 := by
    intro o ho; rw [encHiding_length_of_shape ho, jOutColumnsLimit_val hb1]; unfold Dim.openingLen; ring
  have hlen2 : ∀ o, OpenZkShape g.g.blk g.g.hGroups g.g.hRows o posH →
      (encHiding o).length = (g.g.hGroups + 1) * g.g.blk.vec * 16 + e2 := by
    intro o ho; rw [encHiding_length_of_shape ho, jOutColumnsLimit_val hb2]; unfold Dim.openingLen; ring
  have hlen3 : ∀ o, OpenZkShape ed 1 epRows o posT →
      (encHiding o).length = (1 + 1) * ed.vec * 16 + e3 := by
    intro o ho; rw [encHiding_length_of_shape ho, jOutColumnsLimit_val hb3]; unfold Dim.openingLen; ring
  have hga3 : groupAt g 3 = some ⟨(1 + 1) * ed.vec * 16, ⟨ed.checks, epRows, ed.path⟩⟩ := by
    unfold groupAt; rw [hcloses]; rfl
  have hgp0 := groupPackPure_shape_eq ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩ e0
    hb0 hdM64 hposM
    (clear₁ := encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox)
    (clear₂ := encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox)
    (by rw [List.length_append, encFp2s_length, encFp2s_length, hM₁.1, hM₁.2.1]; ring)
    (by rw [List.length_append, encFp2s_length, encFp2s_length, hM₂.1, hM₂.2.1]; ring)
    hM₁.2.2.1 hM₂.2.2.1 (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm)
    (fun c hc => ⟨(hM₁.2.2.2.2 c hc).1, (hM₁.2.2.2.2 c hc).2.1, (hM₁.2.2.2.2 c hc).2.2.1, (hM₁.2.2.2.2 c hc).2.2.2⟩)
    (fun c hc => ⟨(hM₂.2.2.2.2 c hc).1, (hM₂.2.2.2.2 c hc).2.1, (hM₂.2.2.2.2 c hc).2.2.1, (hM₂.2.2.2.2 c hc).2.2.2⟩)
  have hgp1 := groupPackPure_shape_eq ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩ e1
    hb1 hdB64 hposB
    (clear₁ := seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec)
    (clear₂ := seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec)
    (by rw [List.length_append, flatMap_encFp2s_length hA₁.1 hA₁.2.1, encFp2s_length, hA₁.2.2.1]; ring)
    (by rw [List.length_append, flatMap_encFp2s_length hA₂.1 hA₂.2.1, encFp2s_length, hA₂.2.2.1]; ring)
    hA₁.2.2.2.1 hA₂.2.2.2.1 (hA₁.2.2.2.2.1.trans hA₂.2.2.2.2.1.symm)
    (fun c hc => ⟨hbenc ▸ (hA₁.2.2.2.2.2 c hc).1, (hA₁.2.2.2.2.2 c hc).2.1, (hA₁.2.2.2.2.2 c hc).2.2.1, (hA₁.2.2.2.2.2 c hc).2.2.2⟩)
    (fun c hc => ⟨hbenc ▸ (hA₂.2.2.2.2.2 c hc).1, (hA₂.2.2.2.2.2 c hc).2.1, (hA₂.2.2.2.2.2 c hc).2.2.1, (hA₂.2.2.2.2.2 c hc).2.2.2⟩)
  have hgp2 := groupPackPure_shape_eq ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩ e2
    hb2 hdB64 hposB
    (clear₁ := seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec)
    (clear₂ := seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec)
    (by rw [List.length_append, flatMap_encFp2s_length hH₁.1 hH₁.2.1, encFp2s_length, hH₁.2.2.1]; ring)
    (by rw [List.length_append, flatMap_encFp2s_length hH₂.1 hH₂.2.1, encFp2s_length, hH₂.2.2.1]; ring)
    hH₁.2.2.2.1 hH₂.2.2.2.1 (hH₁.2.2.2.2.1.trans hH₂.2.2.2.2.1.symm)
    (fun c hc => ⟨hbenc ▸ (hH₁.2.2.2.2.2 c hc).1, (hH₁.2.2.2.2.2 c hc).2.1, (hH₁.2.2.2.2.2 c hc).2.2.1, (hH₁.2.2.2.2.2 c hc).2.2.2⟩)
    (fun c hc => ⟨hbenc ▸ (hH₂.2.2.2.2.2 c hc).1, (hH₂.2.2.2.2.2 c hc).2.1, (hH₂.2.2.2.2.2 c hc).2.2.1, (hH₂.2.2.2.2.2 c hc).2.2.2⟩)
  have hgp3 := groupPackPure_shape_eq ⟨(1 + 1) * ed.vec * 16, ⟨ed.checks, epRows, ed.path⟩⟩ e3
    hb3 hdE64 hposE
    (clear₁ := cl₁.groupVecs.flatMap encFp2s ++ encFp2s cl₁.proxVec)
    (clear₂ := cl₂.groupVecs.flatMap encFp2s ++ encFp2s cl₂.proxVec)
    (by rw [List.length_append, flatMap_encFp2s_length hT₁.1 hT₁.2.1, encFp2s_length, hT₁.2.2.1]; ring)
    (by rw [List.length_append, flatMap_encFp2s_length hT₂.1 hT₂.2.1, encFp2s_length, hT₂.2.2.1]; ring)
    hT₁.2.2.2.1 hT₂.2.2.2.1 (hT₁.2.2.2.2.1.trans hT₂.2.2.2.2.1.symm)
    (fun c hc => ⟨heenc ▸ (hT₁.2.2.2.2.2 c hc).1, (hT₁.2.2.2.2.2 c hc).2.1, (hT₁.2.2.2.2.2 c hc).2.2.1, (hT₁.2.2.2.2.2 c hc).2.2.2⟩)
    (fun c hc => ⟨heenc ▸ (hT₂.2.2.2.2.2 c hc).1, (hT₂.2.2.2.2.2 c hc).2.1, (hT₂.2.2.2.2.2 c hc).2.2.1, (hT₂.2.2.2.2.2 c hc).2.2.2⟩)
  have hencMaskEq : ∀ m, encMask m = (encFp2s m.q ++ encFp2s m.prox) ++ m.columns.flatMap encColumn := fun m => by
    unfold encMask; simp [List.append_assoc]
  have hencHidEq : ∀ o, encHiding o = (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec) ++ o.columns.flatMap encColumn := fun o => by
    unfold encHiding; simp [List.append_assoc]
  unfold encodeInJPure
  rw [hei₁, hei₂]
  simp only [Bind.bind, Except.bind]
  have hwg0₁ : wgPre g 0 (encMask seg₁.core.maskOpen ++ (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)))) =
      .ok (⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩, encMask seg₁.core.maskOpen,
        encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList))) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb0, jTake_append (hlen0 _ hM₁)]
  have hwg0₂ : wgPre g 0 (encMask seg₂.core.maskOpen ++ (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)))) =
      .ok (⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩, encMask seg₂.core.maskOpen,
        encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList))) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb0, jTake_append (hlen0 _ hM₂)]
  have hwg1₁ : wgPre g 1 (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList))) =
      .ok (⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩, encHiding seg₁.core.aOpen,
        encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb1, jTake_append (hlen1 _ hA₁)]
  have hwg1₂ : wgPre g 1 (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList))) =
      .ok (⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩, encHiding seg₂.core.aOpen,
        encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb1, jTake_append (hlen1 _ hA₂)]
  have hwg2₁ : wgPre g 2 (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)) =
      .ok (⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩, encHiding seg₁.core.hOpen,
        encHiding cl₁ ++ en₁.toList) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb2, jTake_append (hlen2 _ hH₁)]
  have hwg2₂ : wgPre g 2 (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)) =
      .ok (⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩, encHiding seg₂.core.hOpen,
        encHiding cl₂ ++ en₂.toList) := by
    unfold wgPre groupAt groupBound
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb2, jTake_append (hlen2 _ hH₂)]
  have hwg3₁ : wgPre g 3 (encHiding cl₁ ++ en₁.toList) =
      .ok (⟨(1 + 1) * ed.vec * 16, ⟨ed.checks, epRows, ed.path⟩⟩, encHiding cl₁, en₁.toList) := by
    unfold wgPre groupBound
    rw [hga3]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb3, jTake_append (hlen3 _ hT₁)]
  have hwg3₂ : wgPre g 3 (encHiding cl₂ ++ en₂.toList) =
      .ok (⟨(1 + 1) * ed.vec * 16, ⟨ed.checks, epRows, ed.path⟩⟩, encHiding cl₂, en₂.toList) := by
    unfold wgPre groupBound
    rw [hga3]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb3, jTake_append (hlen3 _ hT₂)]
  unfold writeGroupsPure
  simp only [Bind.bind, Except.bind, List.append_assoc, hwg0₁, hwg0₂]
  rw [hencMaskEq seg₁.core.maskOpen, hencMaskEq seg₂.core.maskOpen]
  cases hc0₁ : groupPackPure _ ((encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox) ++ seg₁.core.maskOpen.columns.flatMap encColumn) with
  | error _ =>
    cases hc0₂ : groupPackPure _ ((encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox) ++ seg₂.core.maskOpen.columns.flatMap encColumn) with
    | error _ => rfl
    | ok _ => have h := hgp0.1; rw [hc0₁, hc0₂] at h; cases h
  | ok p0₁ =>
    cases hc0₂ : groupPackPure _ ((encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox) ++ seg₂.core.maskOpen.columns.flatMap encColumn) with
    | error _ => have h := hgp0.1; rw [hc0₁, hc0₂] at h; cases h
    | ok p0₂ =>
      dsimp only
      unfold writeGroupsPure
      simp only [Bind.bind, Except.bind, hwg1₁, hwg1₂]
      rw [hencHidEq seg₁.core.aOpen, hencHidEq seg₂.core.aOpen]
      cases hc1₁ : groupPackPure _ ((seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec) ++ seg₁.core.aOpen.columns.flatMap encColumn) with
      | error _ =>
        cases hc1₂ : groupPackPure _ ((seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec) ++ seg₂.core.aOpen.columns.flatMap encColumn) with
        | error _ => rfl
        | ok _ => have h := hgp1.1; rw [hc1₁, hc1₂] at h; cases h
      | ok p1₁ =>
        cases hc1₂ : groupPackPure _ ((seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec) ++ seg₂.core.aOpen.columns.flatMap encColumn) with
        | error _ => have h := hgp1.1; rw [hc1₁, hc1₂] at h; cases h
        | ok p1₂ =>
          dsimp only
          unfold writeGroupsPure
          simp only [Bind.bind, Except.bind, hwg2₁, hwg2₂]
          rw [hencHidEq seg₁.core.hOpen, hencHidEq seg₂.core.hOpen]
          cases hc2₁ : groupPackPure _ ((seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec) ++ seg₁.core.hOpen.columns.flatMap encColumn) with
          | error _ =>
            cases hc2₂ : groupPackPure _ ((seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec) ++ seg₂.core.hOpen.columns.flatMap encColumn) with
            | error _ => rfl
            | ok _ => have h := hgp2.1; rw [hc2₁, hc2₂] at h; cases h
          | ok p2₁ =>
            cases hc2₂ : groupPackPure _ ((seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec) ++ seg₂.core.hOpen.columns.flatMap encColumn) with
            | error _ => have h := hgp2.1; rw [hc2₁, hc2₂] at h; cases h
            | ok p2₂ =>
              dsimp only
              unfold writeGroupsPure
              simp only [Bind.bind, Except.bind, hwg3₁, hwg3₂]
              rw [hencHidEq cl₁, hencHidEq cl₂]
              cases hc3₁ : groupPackPure _ ((cl₁.groupVecs.flatMap encFp2s ++ encFp2s cl₁.proxVec) ++ cl₁.columns.flatMap encColumn) with
              | error _ =>
                cases hc3₂ : groupPackPure _ ((cl₂.groupVecs.flatMap encFp2s ++ encFp2s cl₂.proxVec) ++ cl₂.columns.flatMap encColumn) with
                | error _ => rfl
                | ok _ => have h := hgp3.1; rw [hc3₁, hc3₂] at h; cases h
              | ok p3₁ =>
                cases hc3₂ : groupPackPure _ ((cl₂.groupVecs.flatMap encFp2s ++ encFp2s cl₂.proxVec) ++ cl₂.columns.flatMap encColumn) with
                | error _ => have h := hgp3.1; rw [hc3₁, hc3₂] at h; cases h
                | ok p3₂ =>
                  dsimp only
                  unfold writeGroupsPure
                  simp only [Pure.pure, Except.pure]
                  have hpkLen : (p0₁ ++ (p1₁ ++ (p2₁ ++ (p3₁ ++ [])))).length =
                      (p0₂ ++ (p1₂ ++ (p2₂ ++ (p3₂ ++ [])))).length := by
                    simp only [List.length_append, List.length_nil,
                      hgp0.2 p0₁ p0₂ hc0₁ hc0₂, hgp1.2 p1₁ p1₂ hc1₁ hc1₂,
                      hgp2.2 p2₁ p2₂ hc2₁ hc2₂, hgp3.2 p3₁ p3₂ hc3₁ hc3₂]
                  unfold eiPost
                  have htk1 : jTake 32 en₁.toList = .ok (en₁.toList, []) := by
                    simpa using jTake_append (b := []) en₁.toList_length
                  have htk2 : jTake 32 en₂.toList = .ok (en₂.toList, []) := by
                    simpa using jTake_append (b := []) en₂.toList_length
                  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, htk1, htk2,
                    List.isEmpty_nil, Bool.not_true, Bool.false_or]
                  have hEnvLen :
                      (inEnvelope (g.magic ++ (b₁.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ s₁.toList))))
                        (seg₁.core.aRoot.toList ++ (seg₁.core.hRoot.toList ++ (seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)))
                        (p0₁ ++ (p1₁ ++ (p2₁ ++ (p3₁ ++ [])))) en₁.toList r₁).length =
                      (inEnvelope (g.magic ++ (b₂.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ s₂.toList))))
                        (seg₂.core.aRoot.toList ++ (seg₂.core.hRoot.toList ++ (seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)))
                        (p0₂ ++ (p1₂ ++ (p2₂ ++ (p3₂ ++ [])))) en₂.toList r₂).length := by
                    unfold inEnvelope
                    simp only [List.length_append, List.length_nil] at hhL₁ hhL₂ hbL₁ hbL₂ hpkLen ⊢
                    rw [r₁.toList_length, r₂.toList_length, en₁.toList_length, en₂.toList_length]
                    omega
                  rw [hEnvLen]
                  split_ifs <;> rfl

/-- Pure `encodeJOutPure` `.isOk` equality on equal-shape OUT-C segments with identical opened positions
and equal joint tower byte length. -/
theorem encodeJOutPure_isOk_eq (g : StageGeom) (J : JointGeo)
    (hgeom : jOutWireGeomOk g = true) (hmag : g.magic.length = 8)
    (hgt : g.g.slots.length = g.g.terms.length) (hhasB : g.hasB = false) (hcloses : g.closes = [])
    (_hmdom : g.g.maskDom = 2 ^ g.g.maskPath) (hbenc : g.g.blk.encCols = 2 ^ g.g.blk.path)
    (e0 e1 e2 : ℕ)
    (hb0 : jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0)
    (hb1 : jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1)
    (hb2 : jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2)
    (b₁ b₂ s₁ s₂ en₁ en₂ : Dig)
    {seg₁ seg₂ : StageSeg} {tow₁ tow₂ : List UInt8}
    {posM posA posH : List ℕ}
    (hbr₁ : seg₁.bRoot = none) (hbr₂ : seg₂.bRoot = none)
    (hcl₁ : seg₁.closes = []) (hcl₂ : seg₂.closes = [])
    (hsl₁ : seg₁.core.slots.length = g.g.slots.length) (hsl₂ : seg₂.core.slots.length = g.g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < seg₁.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₁.core.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < seg₂.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₂.core.slots[j])
    (hM₁ : MaskOpenShape g.g seg₁.core.maskOpen posM) (hM₂ : MaskOpenShape g.g seg₂.core.maskOpen posM)
    (hA₁ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₁.core.aOpen posA)
    (hA₂ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₂.core.aOpen posA)
    (hH₁ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₁.core.hOpen posH)
    (hH₂ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₂.core.hOpen posH)
    (htow : tow₁.length = tow₂.length) :
    (encodeJOutPure g J seg₁ tow₁ b₁ s₁ en₁).isOk = (encodeJOutPure g J seg₂ tow₂ b₂ s₂ en₂).isOk := by
  have hClF₁ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₁.closes := by
    rw [hcloses, hcl₁]; exact .nil
  have hClF₂ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₂.closes := by
    rw [hcloses, hcl₂]; exact .nil
  obtain ⟨hhL₁, hbL₁, hsp₁, hl₁⟩ := encStage_split g b₁ s₁ en₁ seg₁ hmag hgt hhasB hbr₁ hsl₁ hsh₁ hM₁ hA₁ hH₁ hClF₁
  obtain ⟨hhL₂, hbL₂, hsp₂, hl₂⟩ := encStage_split g b₂ s₂ en₂ seg₂ hmag hgt hhasB hbr₂ hsl₂ hsh₂ hM₂ hA₂ hH₂ hClF₂
  have hpfxLen₁ : ((g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList) ++
      (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)).length =
      jOutWirePrefix g := by
    rw [List.length_append, hhL₁, hbL₁]; unfold jOutWirePrefix; omega
  have hpfxLen₂ : ((g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList) ++
      (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)).length =
      jOutWirePrefix g := by
    rw [List.length_append, hhL₂, hbL₂]; unfold jOutWirePrefix; omega
  have hpo0 := packOutPure_shape_eq g 0 ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ e0 (2 * g.g.maskVec * 16)
    rfl hb0 rfl (by decide)
    (clear₁ := encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox)
    (clear₂ := encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox)
    (by rw [List.length_append, encFp2s_length, encFp2s_length, hM₁.1, hM₁.2.1]; ring)
    (by rw [List.length_append, encFp2s_length, encFp2s_length, hM₂.1, hM₂.2.1]; ring)
    hM₁.2.2.1 hM₂.2.2.1 (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm)
    (fun c hc => ⟨(hM₁.2.2.2.2 c hc).1, (hM₁.2.2.2.2 c hc).2.1, (hM₁.2.2.2.2 c hc).2.2.1⟩)
    (fun c hc => ⟨(hM₂.2.2.2.2 c hc).1, (hM₂.2.2.2.2 c hc).2.1, (hM₂.2.2.2.2 c hc).2.2.1⟩)
  have hpo1 := packOutPure_shape_eq g 1 ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ e1 ((g.g.aGroups + 1) * g.g.blk.vec * 16)
    rfl hb1 rfl (by decide)
    (clear₁ := seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec)
    (clear₂ := seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec)
    (by rw [List.length_append, flatMap_encFp2s_length hA₁.1 hA₁.2.1, encFp2s_length, hA₁.2.2.1]; ring)
    (by rw [List.length_append, flatMap_encFp2s_length hA₂.1 hA₂.2.1, encFp2s_length, hA₂.2.2.1]; ring)
    hA₁.2.2.2.1 hA₂.2.2.2.1 (hA₁.2.2.2.2.1.trans hA₂.2.2.2.2.1.symm)
    (fun c hc => ⟨hbenc ▸ (hA₁.2.2.2.2.2 c hc).1, (hA₁.2.2.2.2.2 c hc).2.1, (hA₁.2.2.2.2.2 c hc).2.2.1⟩)
    (fun c hc => ⟨hbenc ▸ (hA₂.2.2.2.2.2 c hc).1, (hA₂.2.2.2.2.2 c hc).2.1, (hA₂.2.2.2.2.2 c hc).2.2.1⟩)
  have hpo2 := packOutPure_shape_eq g 2 ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ e2 ((g.g.hGroups + 1) * g.g.blk.vec * 16)
    rfl hb2 rfl (by decide)
    (clear₁ := seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec)
    (clear₂ := seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec)
    (by rw [List.length_append, flatMap_encFp2s_length hH₁.1 hH₁.2.1, encFp2s_length, hH₁.2.2.1]; ring)
    (by rw [List.length_append, flatMap_encFp2s_length hH₂.1 hH₂.2.1, encFp2s_length, hH₂.2.2.1]; ring)
    hH₁.2.2.2.1 hH₂.2.2.2.1 (hH₁.2.2.2.2.1.trans hH₂.2.2.2.2.1.symm)
    (fun c hc => ⟨hbenc ▸ (hH₁.2.2.2.2.2 c hc).1, (hH₁.2.2.2.2.2 c hc).2.1, (hH₁.2.2.2.2.2 c hc).2.2.1⟩)
    (fun c hc => ⟨hbenc ▸ (hH₂.2.2.2.2.2 c hc).1, (hH₂.2.2.2.2.2 c hc).2.1, (hH₂.2.2.2.2.2 c hc).2.2.1⟩)
  have hencMaskEq : ∀ m, encMask m = (encFp2s m.q ++ encFp2s m.prox) ++ m.columns.flatMap encColumn := fun m => by
    unfold encMask; simp [List.append_assoc]
  have hencHidEq : ∀ o, encHiding o = (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec) ++ o.columns.flatMap encColumn := fun o => by
    unfold encHiding; simp [List.append_assoc]
  unfold encodeJOutPure encodeInstalledJOut
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hbr₁, hbr₂, Option.isSome_none, hcl₁, hcl₂, List.isEmpty_nil, Bool.or_self,
    htow, hl₁, hl₂, ne_eq, not_true_eq_false]
  split_ifs with htl
  · rw [hsp₁, hsp₂, hcl₁, hcl₂, List.flatMap_nil, List.append_nil, List.append_nil]
    simp only [List.append_assoc]
    have hre1 : (g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList ++
        (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)) ++
        (encMask seg₁.core.maskOpen ++ (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ en₁.toList))) =
        g.magic ++ (b₁.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ (s₁.toList ++
        (seg₁.core.aRoot.toList ++ (seg₁.core.hRoot.toList ++ (seg₁.core.maskRoot.toList ++ (seg₁.core.slots.flatMap encSlot ++
        (encMask seg₁.core.maskOpen ++ (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ en₁.toList))))))))))) := by
      simp only [List.append_assoc]
    have hre2 : (g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList ++
        (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)) ++
        (encMask seg₂.core.maskOpen ++ (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ en₂.toList))) =
        g.magic ++ (b₂.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ (s₂.toList ++
        (seg₂.core.aRoot.toList ++ (seg₂.core.hRoot.toList ++ (seg₂.core.maskRoot.toList ++ (seg₂.core.slots.flatMap encSlot ++
        (encMask seg₂.core.maskOpen ++ (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ en₂.toList))))))))))) := by
      simp only [List.append_assoc]
    rw [← hre1, ← hre2, jTake_append hpfxLen₁, jTake_append hpfxLen₂]
    dsimp only
    rw [jTake_append (encMask_length_of_shape hM₁), jTake_append (encMask_length_of_shape hM₂)]
    dsimp only
    rw [hencMaskEq seg₁.core.maskOpen, hencMaskEq seg₂.core.maskOpen]
    cases hc0₁ : packOutPure g 0 ((encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox) ++ seg₁.core.maskOpen.columns.flatMap encColumn) with
    | error _ =>
      cases hc0₂ : packOutPure g 0 ((encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox) ++ seg₂.core.maskOpen.columns.flatMap encColumn) with
      | error _ => rfl
      | ok _ => have h := hpo0.1; rw [hc0₁, hc0₂] at h; cases h
    | ok p0₁ =>
      cases hc0₂ : packOutPure g 0 ((encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox) ++ seg₂.core.maskOpen.columns.flatMap encColumn) with
      | error _ => have h := hpo0.1; rw [hc0₁, hc0₂] at h; cases h
      | ok p0₂ =>
        dsimp only
        rw [jTake_append (encHiding_length_of_shape hA₁), jTake_append (encHiding_length_of_shape hA₂)]
        dsimp only
        rw [hencHidEq seg₁.core.aOpen, hencHidEq seg₂.core.aOpen]
        cases hc1₁ : packOutPure g 1 ((seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec) ++ seg₁.core.aOpen.columns.flatMap encColumn) with
        | error _ =>
          cases hc1₂ : packOutPure g 1 ((seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec) ++ seg₂.core.aOpen.columns.flatMap encColumn) with
          | error _ => rfl
          | ok _ => have h := hpo1.1; rw [hc1₁, hc1₂] at h; cases h
        | ok p1₁ =>
          cases hc1₂ : packOutPure g 1 ((seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec) ++ seg₂.core.aOpen.columns.flatMap encColumn) with
          | error _ => have h := hpo1.1; rw [hc1₁, hc1₂] at h; cases h
          | ok p1₂ =>
            dsimp only
            rw [jTake_append (encHiding_length_of_shape hH₁), jTake_append (encHiding_length_of_shape hH₂)]
            dsimp only
            rw [hencHidEq seg₁.core.hOpen, hencHidEq seg₂.core.hOpen]
            cases hc2₁ : packOutPure g 2 ((seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec) ++ seg₁.core.hOpen.columns.flatMap encColumn) with
            | error _ =>
              cases hc2₂ : packOutPure g 2 ((seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec) ++ seg₂.core.hOpen.columns.flatMap encColumn) with
              | error _ => rfl
              | ok _ => have h := hpo2.1; rw [hc2₁, hc2₂] at h; cases h
            | ok p2₁ =>
              cases hc2₂ : packOutPure g 2 ((seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec) ++ seg₂.core.hOpen.columns.flatMap encColumn) with
              | error _ => have h := hpo2.1; rw [hc2₁, hc2₂] at h; cases h
              | ok p2₂ =>
                dsimp only
                have htk1 : jTake 32 en₁.toList = .ok (en₁.toList, []) := by
                  simpa using jTake_append (b := []) en₁.toList_length
                have htk2 : jTake 32 en₂.toList = .ok (en₂.toList, []) := by
                  simpa using jTake_append (b := []) en₂.toList_length
                rw [htk1, htk2]
                simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or]
                have hTotLen :
                    ((g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList ++
                      (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)) ++
                      (p0₁ ++ (p1₁ ++ (p2₁ ++ (tow₁ ++ en₁.toList))))).length =
                    ((g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList ++
                      (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)) ++
                      (p0₂ ++ (p1₂ ++ (p2₂ ++ (tow₂ ++ en₂.toList))))).length := by
                  simp only [List.length_append, hpfxLen₁, hpfxLen₂,
                    hpo0.2 p0₁ p0₂ hc0₁ hc0₂, hpo1.2 p1₁ p1₂ hc1₁ hc1₂, hpo2.2 p2₁ p2₂ hc2₁ hc2₂,
                    htow, en₁.toList_length, en₂.toList_length]
                rw [hTotLen]
                split_ifs <;> rfl
  · rfl

end PureWireShape

/-! ## 2. Static Sample, Slot-Data, and Configuration Invariants -/

section StaticInvariants

theorem table_cols_shape_of_ok {T : Table} {rows nn : ℕ} (hok : TableOk T) (hrows : T.rows.length = rows) :
    ∀ j < nn, (T.cols j).length = rows ∧ ∀ w ∈ T.cols j, w.v < P64 := by
  intro j _
  refine ⟨(hok.2 j).trans hrows, fun w hw => ?_⟩
  have hc := hok.1 j w hw
  have hp : P64.toNat = gP := by decide
  exact UInt64.lt_iff_toNat_lt.mpr (hp.symm ▸ hc)

theorem concreteSlotData_wLenCanon {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (P : BlockParams) (assign : Hist → Cm → Exec.Block.ZClaim → K)
    (select : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) :
    WLenCanon (slotD P s) (slotN P s)
      ((ConcreteSlots.slotData U hbij P assign select plane M pair).strat s hist acc df c) := by
  unfold ConcreteSlots.slotData polySlotData
  dsimp only
  exact wLenCanon_of_whonest U (slotD P s) (slotN P s) _ _ (honestW_honest U hbij (slotD P s) (slotN P s) _)

theorem algorithmsR_slot_invariants (C : NativeConfig) (s : NativeSample) :
    (∀ ch ix pr, DataCanon ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch ix pr)) ∧
    (∀ ch ix pr hist acc df c, WLenCanon (slotD (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN ix)) ix)
      (slotN (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN ix)) ix)
      (((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch ix pr).strat ix hist acc df c)) ∧
    (∀ ch ix pr hist acc df c full, (((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch ix pr).terms ix hist acc df c full).length =
      (df.tabs.filter Tab.isPriv).length) ∧
    (∀ k ix pr, DataCanon ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k ix pr)) ∧
    (∀ k ix pr hist acc df c, WLenCanon (slotD (atLog (C.middle k) (C.middle k).endpointLogN) ix)
      (slotN (atLog (C.middle k) (C.middle k).endpointLogN) ix)
      (((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k ix pr).strat ix hist acc df c)) ∧
    (∀ k ix pr hist acc df c full, (((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k ix pr).terms ix hist acc df c full).length =
      (df.tabs.filter Tab.isPriv).length) ∧
    (∀ ix pr, DataCanon ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s ix pr)) ∧
    (∀ ix pr hist acc df c, WLenCanon (slotD (atLog C.output.bp C.output.bp.endpointLogN) ix)
      (slotN (atLog C.output.bp C.output.bp.endpointLogN) ix)
      (((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s ix pr).strat ix hist acc df c)) ∧
    (∀ ix pr hist acc df c full, (((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s ix pr).terms ix hist acc df c full).length =
      (df.tabs.filter Tab.isPriv).length) := by
  refine ⟨fun _ _ _ => SlotCanonLaw.slotData_canon shdP_U shdP_hbij _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ => concreteSlotData_wLenCanon shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ _ => concreteSlotData_terms_length shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ _ => SlotCanonLaw.slotData_canon shdP_U shdP_hbij _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ => concreteSlotData_wLenCanon shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ _ => concreteSlotData_terms_length shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ => SlotCanonLaw.slotData_canon shdP_U shdP_hbij _ _ _ _ _ _,
    fun _ _ _ _ _ _ => concreteSlotData_wLenCanon shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ => concreteSlotData_terms_length shdP_U shdP_hbij _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- Bundled OUT-C verdict-independence shape equality between two `OutcV` configurations. -/
structure OutcBpShapeEq (V₁ V₂ : OutcV) : Prop where
  bp : BlockParamsShapeEq V₁.bp V₂.bp
  lay : V₁.lay = V₂.lay
  geom : jOutStageGeom V₁.pub V₁.geo.bLogN V₁.blk = jOutStageGeom V₂.pub V₂.geo.bLogN V₂.blk
  geoA : QLOutC.geoA V₁ = QLOutC.geoA V₂
  geoH : QLOutC.geoH V₁ = QLOutC.geoH V₂
  elog : V₁.bp.endpointLogN = V₂.bp.endpointLogN
  defEq : ∀ s hist dr,
    match (atLog V₁.bp V₁.bp.endpointLogN).define s hist dr,
          (atLog V₂.bp V₂.bp.endpointLogN).define s hist dr with
    | .error _, .error _ => True
    | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂
    | _, _ => False

private theorem outcLay_verdict_eq (O₁ O₂ : OutcPub) (bLogN : ℕ)
    (hd : O₁.dPad = O₂.dPad) (hlt : O₁.lt = O₂.lt) :
    outcLay O₁ bLogN = outcLay O₂ bLogN := by
  unfold outcLay outcSched OutcPub.llo OutcPub.ldo OutcPub.ltab OutcPub.dBits
  rw [hd, hlt]

private theorem outcDraws_verdict_eq (O₁ O₂ : OutcPub)
    (hd : O₁.dPad = O₂.dPad) (hlt : O₁.lt = O₂.lt) :
    outcDraws O₁ = outcDraws O₂ := by
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · change O₁.dBits = O₂.dBits; unfold OutcPub.dBits; rw [hd]
  · rfl
  · rfl
  · rfl
  · change O₁.llo + 2 + 1 = O₂.llo + 2 + 1; unfold OutcPub.llo; rw [hlt]
  · change O₁.ldo + 10 + 1 = O₂.ldo + 10 + 1; unfold OutcPub.ldo; rw [hd, hlt]
  · change O₁.ltab + 2 + 1 = O₂.ltab + 2 + 1; unfold OutcPub.ltab; rw [hlt]
  · rfl

private theorem outcV_bp_shapeEq (V₁ V₂ : OutcV)
    (hd : V₁.pub.dPad = V₂.pub.dPad) (hlt : V₁.pub.lt = V₂.pub.lt)
    (hgeo : V₁.geo = V₂.geo) (hblk : V₁.blk = V₂.blk) :
    BlockParamsShapeEq V₁.bp V₂.bp ∧
    V₁.lay = V₂.lay ∧
    jOutStageGeom V₁.pub V₁.geo.bLogN V₁.blk = jOutStageGeom V₂.pub V₂.geo.bLogN V₂.blk ∧
    QLOutC.geoA V₁ = QLOutC.geoA V₂ ∧
    QLOutC.geoH V₁ = QLOutC.geoH V₂ ∧
    V₁.bp.endpointLogN = V₂.bp.endpointLogN := by
  have hlay : V₁.lay = V₂.lay := by
    unfold OutcV.lay; rw [hgeo]; exact outcLay_verdict_eq V₁.pub V₂.pub V₂.geo.bLogN hd hlt
  have hgeom : V₁.geom = V₂.geom := by unfold OutcV.geom; rw [hlay, hblk]
  have hdraws : outcDraws V₁.pub = outcDraws V₂.pub := outcDraws_verdict_eq V₁.pub V₂.pub hd hlt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hlay, ?_, ?_, ?_, ?_⟩
  · unfold OutcV.bp stageBP; dsimp only; rw [hgeom]
  · unfold OutcV.bp stageBP; dsimp only; rw [hgeom]
  · unfold OutcV.bp stageBP; exact hdraws
  · unfold OutcV.bp stageBP; dsimp only; funext s; rw [hlay]
  · unfold OutcV.bp stageBP; dsimp only; rw [hlay]
  · unfold OutcV.bp stageBP; dsimp only; rw [hgeo]
  · unfold jOutStageGeom; rw [hgeo, hblk, outcLay_verdict_eq V₁.pub V₂.pub V₂.geo.bLogN hd hlt]
  · unfold QLOutC.geoA; rw [hlay]
  · unfold QLOutC.geoH; rw [hlay]
  · unfold OutcV.bp stageBP; dsimp only; rw [hgeo]

private theorem shieldConfigR_output_verdict_fields (P₁ P₂ : ShieldInstance)
    (hStmt : P₁.statement = P₂.statement) (hW : P₁.weightsDigest = P₂.weightsDigest)
    (hOutR : P₁.outRow = P₂.outRow) :
    (shieldConfigR lrV2 P₁).output.pub.dPad = (shieldConfigR lrV2 P₂).output.pub.dPad ∧
    (shieldConfigR lrV2 P₁).output.pub.lt = (shieldConfigR lrV2 P₂).output.pub.lt ∧
    (shieldConfigR lrV2 P₁).output.geo = (shieldConfigR lrV2 P₂).output.geo ∧
    (shieldConfigR lrV2 P₁).output.blk = (shieldConfigR lrV2 P₂).output.blk := by
  unfold shieldConfigR LeafRuleExec.shdP_outcVR LeafRuleExec.outcVAtR rcVerdict
  dsimp only
  rw [hStmt, hW, hOutR]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem shieldConfigR_verdict_eq (P₁ P₂ : ShieldInstance)
    (hStmt : P₁.statement = P₂.statement) (hEmb : P₁.embeddingDigest = P₂.embeddingDigest)
    (hEmbF : P₁.embeddingFold = P₂.embeddingFold)
    (hTag : P₁.stageTag = P₂.stageTag) (hInR : P₁.inRow = P₂.inRow)
    (hIoI : P₁.ioIn = P₂.ioIn) (hIoO : P₁.ioOut = P₂.ioOut)
    (hSD : P₁.statementDigest = P₂.statementDigest) (hBD : P₁.blockDigest = P₂.blockDigest)
    (hChk : P₁.checkOpening = P₂.checkOpening) :
    (shieldConfigR lrV2 P₂).statementDigest = (shieldConfigR lrV2 P₁).statementDigest ∧
    (shieldConfigR lrV2 P₂).input = (shieldConfigR lrV2 P₁).input ∧
    (shieldConfigR lrV2 P₂).blockDigest = (shieldConfigR lrV2 P₁).blockDigest ∧
    (shieldConfigR lrV2 P₂).middle = (shieldConfigR lrV2 P₁).middle := by
  unfold shieldConfigR NativeWiring.shieldConfig
  dsimp only
  rw [hStmt, hEmb, hEmbF, hTag, hInR, hIoI, hIoO, hSD, hBD, hChk]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem shieldBad_verdict_eq (P₁ P₂ : ShieldInstance) (hStmt : P₁.statement = P₂.statement) :
    shieldBad P₂ = shieldBad P₁ := by
  unfold shieldBad; rw [hStmt]

theorem outcBp_verdict_shapeEq {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (v₁ v₂ : ℕ) :
    OutcBpShapeEq (shieldConfigR lrV2 (dInstStatic cfg v₁)).output
      (shieldConfigR lrV2 (dInstStatic cfg v₂)).output := by
  have hof := shieldConfigR_output_verdict_fields (dInstStatic cfg v₁) (dInstStatic cfg v₂) rfl rfl rfl
  obtain ⟨hbp, hlay, hgeom, hga, hgh, helog⟩ := outcV_bp_shapeEq
    (shieldConfigR lrV2 (dInstStatic cfg v₁)).output
    (shieldConfigR lrV2 (dInstStatic cfg v₂)).output hof.1 hof.2.1 hof.2.2.1 hof.2.2.2
  refine ⟨hbp, hlay, hgeom, hga, hgh, helog, fun s hist dr => ?_⟩
  exact outcDefine_verdict_shapeEq
    (rcVerdict (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) v₁)
    (rcVerdict (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) v₂)
    (ProtocolClassify.shdP_outcGeo cfg.P₀.outRow)
    rfl s hist dr

/-- Bundled static shape invariants of `dSampleStatic` at any admissible input and coin tuple. -/
structure SampleShapeInv (s : NativeSample) : Prop where
  inARows : s.input.a.rows.length = 41
  inACols : ∀ j < shdP_stgPrm.nn, (s.input.a.cols j).length = 41 ∧ ∀ w ∈ s.input.a.cols j, w.v < P64
  inHRows : ∀ ch, (s.input.h ch).rows.length = 76
  inHCols : ∀ ch, ∀ j < shdP_stgPrm.nn, ((s.input.h ch).cols j).length = 76 ∧ ∀ w ∈ (s.input.h ch).cols j, w.v < P64
  tokRows : s.token.rows.length = 6
  tokCols : ∀ j < shdP_epPrm.nn, (s.token.cols j).length = 6 ∧ ∀ w ∈ s.token.cols j, w.v < P64
  outARows : s.output.a.rows.length = 76
  outACols : ∀ j < shdP_stgPrm.nn, (s.output.a.cols j).length = 76 ∧ ∀ w ∈ s.output.a.cols j, w.v < P64
  outHRows : ∀ ch, (s.output.h ch).rows.length = 38
  outHCols : ∀ ch, ∀ j < shdP_stgPrm.nn, ((s.output.h ch).cols j).length = 38 ∧ ∀ w ∈ (s.output.h ch).cols j, w.v < P64
  jointSrcOk : sourceRowsOk shield3bOutJointGeo.src
    ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩ = true
  jointCoinsOk : TowerCoinsOk shield3bOutJointGeo.src shield3bOutJointGeo.later s.joint.switch
  blkPackA : ∀ k : Fin blocks, (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome = true
  blkPackH : ∀ k : Fin blocks, ∀ bga, (BlockSources.packSource BlockSources.shieldH ((s.middle k).h bga)).isSome = true
  blkSrcAOk : ∀ k : Fin blocks, sourceRowsOk jBlkFirstGeo.a (blkSrcA (s.middle k)) = true
  blkSrcHOk : ∀ k : Fin blocks, ∀ bga, sourceRowsOkWith jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s.middle k) bga) = true
  blkCoinsOk : ∀ k : Fin blocks, TowerCoinsOk (unionShape jBlkFirstGeo) laterV2 (s.middle k).tower

private theorem commitRowsWithR_some_ok (lr : LeafRuleExec.LeafRule) (H : HIn → Dig)
    (tags : B6b.TowerExec.Role → MTag)
    (s : Shp) (uW : ℕ) (rows : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (h : LeafRuleProver.commitRowsWithR lr H tags s uW rows salts = some o) :
    sourceRowsOkWith s uW rows = true := by
  unfold LeafRuleProver.commitRowsWithR at h
  by_contra hf
  have hbf : sourceRowsOkWith s uW rows = false := Bool.eq_false_iff.mpr hf
  rw [hbf] at h
  simp only [Bool.false_eq_true, false_and, guard, ↓reduceIte, Bind.bind, Option.bind] at h
  cases h

theorem dSampleStatic_invariants {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    SampleShapeInv (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) := by
  let G0 : QB Lq → Dig := fun _ => zeroDig
  have hsEq := dSampleStatic_eq_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x G0 cs
  rw [hsEq]
  let P := dInstS Lq hL20 R cfg x.1 (verdictOf x) G0 cs
  have hStmt : P.statement = R := cfg.hStmt₀
  obtain ⟨tInA, tInH, tTok, tOutA, tOutH⟩ := InstalledPremises.fromAdmissible_tables P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) x.1 (hStmt.symm ▸ hvOf x)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨rInA, rInH, rTok, rOutA, rOutH⟩ := HonestSampleData.fromAdmissible_rows P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) x.1 (hStmt.symm ▸ hvOf x)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨hIA, hIH, hIT⟩ := HonestSampleData.inV_rows P
  obtain ⟨hOA, hOH⟩ := HonestSampleData.outV_rows P
  have hInAR : (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).input.a.rows.length = 41 :=
    rInA.trans hIA
  have hInHR : ∀ ch, ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).input.h ch).rows.length = 76 :=
    fun ch => (rInH ch).trans hIH
  have hTokR : (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).token.rows.length = 6 :=
    rTok.trans hIT
  have hOutAR : (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).output.a.rows.length = 76 :=
    rOutA.trans hOA
  have hOutHR : ∀ ch, ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).output.h ch).rows.length = 38 :=
    fun ch => (rOutH ch).trans hOH
  have hJC := dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs
  have hJSrc : sourceRowsOk shield3bOutJointGeo.src
      ⟨((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).prepared.filled
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).unusedJoint).map Fp2.fromBase,
       (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).joint.sourcePads.map Fp2.fromBase,
       (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).joint.sourceU⟩ = true :=
    CommitTotal.jointSourceRowsOk _ hJC
  have hJCo : TowerCoinsOk shield3bOutJointGeo.src shield3bOutJointGeo.later
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).joint.switch :=
    OutAttachRJ.dSampleS_jointTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs
  have hBlkPack : ∀ (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2),
      ∃ pa ph, BlockSources.packSource BlockSources.shieldA
          ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k).a = some pa ∧
        BlockSources.packSource BlockSources.shieldH
          (((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k).h bga) = some ph ∧
        sourceRowsOk jBlkFirstGeo.a (blkSrcA ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k)) = true ∧
        sourceRowsOkWith jBlkFirstGeo.h jBlkFirstGeo.uWords
          (blkSrcH ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k) bga) = true := by
    intro k bga
    obtain ⟨ca, ch, hca, hch⟩ :=
      BlkFactsSJ.dSampleS_blockCommitR lrV2 Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs k bga
    unfold TowerOkR.blockSourceAR LeafRuleRun.nwCommitAR LeafRuleProver.commitAR LeafRuleProver.commitSourceR
      LeafRuleProver.commitRowsR at hca
    unfold TowerOkR.blockSourceHR LeafRuleRun.nwCommitHR LeafRuleProver.commitHR at hch
    cases hpa : BlockSources.packSource BlockSources.shieldA _ with
    | none => rw [hpa] at hca; cases hca
    | some pa =>
      cases hph : BlockSources.packSource BlockSources.shieldH _ with
      | none => rw [hph] at hch; cases hch
      | some ph =>
        rw [hpa] at hca; rw [hph] at hch
        simp only [Bind.bind, Option.bind, Option.map_eq_some_iff] at hca hch
        obtain ⟨oa, hoa, _⟩ := hca
        obtain ⟨oh, hoh, _⟩ := hch
        have hga : (blockFirstGeometry (shieldConfigR lrV2 P).blockKey (shieldConfigR lrV2 P).nttLog).a = jBlkFirstGeo.a := by
          rw [EndpointWireReadbackI.blockFirstGeometry_eq]; rfl
        have hgh : (blockFirstGeometry (shieldConfigR lrV2 P).blockKey (shieldConfigR lrV2 P).nttLog).h = jBlkFirstGeo.h := by
          rw [EndpointWireReadbackI.blockFirstGeometry_eq]; rfl
        have hgu : (blockFirstGeometry (shieldConfigR lrV2 P).blockKey (shieldConfigR lrV2 P).nttLog).uWords = jBlkFirstGeo.uWords := rfl
        have hokA : sourceRowsOk jBlkFirstGeo.a (blkSrcA ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k)) = true := by
          unfold blkSrcA; rw [hpa, Option.getD_some, ← hga]
          exact commitRowsWithR_some_ok _ _ _ _ _ _ _ oa hoa
        have hokH : sourceRowsOkWith jBlkFirstGeo.h jBlkFirstGeo.uWords
            (blkSrcH ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k) bga) = true := by
          unfold blkSrcH; rw [hph, Option.getD_some, ← hgh, ← hgu]
          exact commitRowsWithR_some_ok _ _ _ _ _ _ _ oh hoh
        exact ⟨pa, ph, rfl, rfl, hokA, hokH⟩
  have hBlkCo : ∀ k : Fin blocks, TowerCoinsOk (unionShape jBlkFirstGeo) laterV2
      ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs).middle k).tower := by
    intro k
    have hc := BlkFactsSJ.dSampleS_blkTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase x.1 (verdictOf x) (hvOf x) G0 cs k
    exact hc
  exact ⟨hInAR, table_cols_shape_of_ok tInA hInAR, hInHR, fun ch => table_cols_shape_of_ok (tInH ch) (hInHR ch),
    hTokR, table_cols_shape_of_ok tTok hTokR, hOutAR, table_cols_shape_of_ok tOutA hOutAR,
    hOutHR, fun ch => table_cols_shape_of_ok (tOutH ch) (hOutHR ch), hJSrc, hJCo,
    fun k => by obtain ⟨pa, -, hpa, -, -, -⟩ := hBlkPack k (Fp2.zero, Fp2.zero, Fp2.zero); rw [hpa]; rfl,
    fun k bga => by obtain ⟨-, ph, -, hph, -, -⟩ := hBlkPack k bga; rw [hph]; rfl,
    fun k => by obtain ⟨-, -, -, -, hokA, -⟩ := hBlkPack k (Fp2.zero, Fp2.zero, Fp2.zero); exact hokA,
    fun k bga => by obtain ⟨-, -, -, -, -, hokH⟩ := hBlkPack k bga; exact hokH, hBlkCo⟩

end StaticInvariants

/-! ## 3. Stage-by-Stage and Whole-Run `.res` Shape Independence -/

section StageIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem ptLen_andThen_retS {Q D α β : Type} {p : PProg Q D α} {f : α → β} {n : ℕ}
    (hp : p.PtLen n) : (p.andThen fun a => .ret (f a)).PtLen n :=
  (Nat.add_zero n) ▸ PProg.PtLen.andThen hp fun _ => rfl

private theorem commitTableFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table) :
    (commitTableFixedProg Lq hL20 cs tid T).PtLen (treePtLen tid) :=
  saltedMerkleFixedProg_ptLen Lq (by omega) jV2StageTag (jTreeDepth tid) _ _ _

private theorem jBindOpsFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (t : Tr) (sd root : Dig) :
    (jBindOpsFixedProg Lq hL20 t sd root).PtLen 2 :=
  PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t labJStmt _ sd.toList) fun t1 =>
    trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t1 labJRoot _ root.toList

private theorem jBindOpsFixedProg_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (t : Tr) (sd root : Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (jBindOpsFixedProg Lq hL20 t sd root).res H v base = ⟨v (base + 1), t.counter, JTrTag.stage.key⟩ := by
  unfold jBindOpsFixedProg
  rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t labJStmt _ sd.toList)]
  rw [trAbsorbKeyed_res Lq hL20 JTrTag.stage.key t labJStmt _ sd.toList H v base]
  rw [trAbsorbKeyed_res Lq hL20 JTrTag.stage.key _ labJRoot _ root.toList H v (base + 1)]

private theorem jIncBindProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (C : NativeConfig)
    (before : WireRun.RunState Committed) :
    (jIncBindProg Lq hL20 C before).PtLen 4 := by
  unfold jIncBindProg
  exact PProg.PtLen.andThen (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key before.transcript) fun _ =>
    ptLen_andThen_retS (jBindOpsFixedProg_ptLen Lq hL20 before.transcript _ _)

private theorem jIncAMHeadProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (tBind : Tr) :
    (jIncAMHeadProg Lq hL20 cs tidA tidM C s tBind).PtLen (jIncAMHeadLen tidA tidM) := by
  unfold jIncAMHeadProg jIncAMHeadLen
  rw [show treePtLen tidA + treePtLen tidM + 21 = treePtLen tidA + (treePtLen tidM + (6 + 15)) by omega]
  exact PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidA s.input.a) fun _ =>
    PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidM _) fun _ =>
      PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage tBind _ _) fun _ =>
        ptLen_andThen_retS (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 15 _)

private theorem jIncSlotsProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) :
    (jIncSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).PtLen (jIncSlotsLen tidH) := by
  unfold jIncSlotsProg jIncSlotsLen
  rw [show treePtLen tidH + 3 + 167 = treePtLen tidH + (3 + 167) by omega]
  have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  exact PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidH _) fun _ =>
    PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _) fun _ =>
      ptLen_andThen_retS (h167 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 active 0 _)

private theorem jBlkCommitAMProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) :
    (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).PtLen (jBlkCommitAMLen tidA tidM) := by
  unfold jBlkCommitAMProg jBlkCommitAMLen
  rw [show 2 + treePtLen tidA + treePtLen tidM = 2 + (treePtLen tidA + treePtLen tidM) by omega]
  exact PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage before.transcript _ _) fun _ =>
    PProg.PtLen.andThen (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidA _ _ _ _) fun _ =>
      ptLen_andThen_retS (commitTableFixedProg_ptLen Lq hL20 cs tidM _)

private theorem jBlkDrawHProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (s : NativeSample) (k : Fin blocks) (ar mr : Dig) (tStage : Tr) :
    (jBlkDrawHProg Lq hL20 cs tidH s k ar mr tStage).PtLen (jBlkDrawHLen tidH) := by
  unfold jBlkDrawHProg jBlkDrawHLen
  rw [show 7 + 3 + treePtLen tidH + 6 = 7 + (3 + (treePtLen tidH + 6)) by omega]
  exact PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _) fun _ =>
    PProg.PtLen.andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _) fun _ =>
      PProg.PtLen.andThen (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidH _ _ _ _) fun _ =>
        ptLen_andThen_retS (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)

private theorem jBlkBodyProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (bga : Fp2 × Fp2 × Fp2) (treeM : MerkleLevels 12) (tH : Tr) :
    (jBlkBodyProg Lq hL20 C s k before active bga treeM tH).PtLen 1373 := by
  unfold jBlkBodyProg
  have h1258 : slotsFixedLen (C.middle k) 0 23 = 1258 := by
    rw [slotsFixedLen_of_stgSame (hStg k)]; exact slotsFixedLen_cBlkP
  have h115 : zkBMaskFixedLen 23 = 115 := blkMask_len
  rw [show (1373 : ℕ) = 1258 + 115 by decide]
  exact PProg.PtLen.andThen (h1258 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 23 active 0 _) fun _ =>
    ptLen_andThen_retS (h115 ▸ HonestShield.zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _)

private theorem jOutcHeadProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) :
    (jOutcHeadProg Lq hL20 cs tidA tidM C s before).PtLen (jOutcHeadLen tidA tidM) := by
  unfold jOutcHeadProg jOutcHeadLen
  rw [show treePtLen tidA + treePtLen tidM + 8 = treePtLen tidA + (treePtLen tidM + (6 + 2)) by omega]
  exact PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidA _) fun _ =>
    PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidM _) fun _ =>
      PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage before.transcript _ _) fun _ =>
        ptLen_andThen_retS (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 2 _)

private theorem jOutcSlotsProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) :
    (jOutcSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).PtLen (jOutcSlotsLen tidH) := by
  unfold jOutcSlotsProg jOutcSlotsLen
  rw [show treePtLen tidH + 3 + 290 = treePtLen tidH + (3 + 290) by omega]
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  exact PProg.PtLen.andThen (commitTableFixedProg_ptLen Lq hL20 cs tidH _) fun _ =>
    PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _) fun _ =>
      ptLen_andThen_retS (h290 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 active 0 _)

theorem jBlkFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    (jBlkFixedProg Lq hL20 cs C bad s k active before wireStart).PtLen jBlkLen :=
  ptLen_of_sliceSpecJ (jBlkSliceSpecJ hL20 [] []
    (le_trans (by decide : (startMsg []).length ≤ 2 ^ 20) hL20)
    (le_trans (by decide : 48 + abLabShape.length + [].length ≤ 2 ^ 20) hL20)
    cs C hStg bad s k active before wireStart 1 (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl)

private theorem pathsDepth_ok_of_shape (label : String) (depth : ℕ) :
    ∀ (idx : ℕ) (cols : List Column), (∀ c ∈ cols, c.path.length = depth) →
      pathsDepth label depth idx cols = .ok ()
  | _, [], _ => rfl
  | idx, c :: cs, h => by
    unfold pathsDepth
    rw [h c List.mem_cons_self]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact pathsDepth_ok_of_shape label depth (idx + 1) cs fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem finishCensusProjection_shapeEq {p₁ p₂ : JRunInterface.JointProgress}
    (hnp : p₁.nextPair = p₂.nextPair) (hc : CensusShapeEq p₁.census p₂.census) :
    (finishCensusProjection p₁).isSome = (finishCensusProjection p₂).isSome ∧
    ∀ c₁ c₂, finishCensusProjection p₁ = some c₁ → finishCensusProjection p₂ = some c₂ →
      CensusShapeEq c₁ c₂ := by
  have hlen : p₁.census.length = p₂.census.length := hc.length_eq
  unfold finishCensusProjection censusFinish
  rw [hnp, hlen]
  split_ifs
  · exact ⟨rfl, fun c₁ c₂ h1 h2 => by cases h1; cases h2; exact hc⟩
  · exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · exact ⟨rfl, fun _ _ h _ => by cases h⟩

private theorem projectWide_shapeEq {c₁ c₂ : Census} (hc : CensusShapeEq c₁ c₂) :
    (WideExec.projectWide c₁).isSome = (WideExec.projectWide c₂).isSome := by
  have hlen : c₁.length = c₂.length := hc.length_eq
  have hidx : WideExec.censusIsIndexed c₁ = WideExec.censusIsIndexed c₂ := by
    have haux : ∀ (a b : Census), CensusShapeEq a b →
        ∀ (k : ℕ), (a.zipIdx k).all (fun q => decide (SiteClaimOk q.2 q.1.1 q.1.2)) =
          (b.zipIdx k).all (fun q => decide (SiteClaimOk q.2 q.1.1 q.1.2)) := by
      intro a b hab
      induction hab with
      | nil => intro _; rfl
      | cons h1 _ ih =>
        intro k
        simp only [List.zipIdx_cons, List.all_cons, h1.1, ih (k + 1)]
        congr 1
        exact decide_eq_decide.mpr (siteClaimOk_of_shapeEq h1.2)
    exact haux c₁ c₂ hc 0
  unfold WideExec.projectWide
  rw [hlen, hidx]
  split_ifs <;> rfl

private theorem exists_ok_of_isOk {α β : Type} {x : Except α β} (h : x.isOk = true) :
    ∃ v, x = .ok v := by
  cases x with
  | error _ => cases h
  | ok v => exact ⟨v, rfl⟩

private abbrev InStageGeomFacts (V : IncV) : Prop :=
  let g := jInStageGeom V
  jInWireGeomOk g = true ∧ g.magic.length = 8 ∧ g.g.slots.length = g.g.terms.length ∧
  g.hasB = false ∧ g.closes = [(V.ed, 1, 6)] ∧
  g.g.maskVec = 2 * mMsg ∧ g.g.maskChecks = mQ ∧ g.g.maskDom = 2 ^ 12 ∧ g.g.maskPath = 12 ∧ g.g.mRows = 2 * 4 + 4 ∧
  g.g.blk.vec = shdP_stgPrm.n + shdP_stgPrm.qPad ∧ g.g.blk.checks = shdP_stgPrm.nQ ∧
  g.g.blk.encCols = shdP_stgPrm.nn ∧ g.g.blk.path = 14 ∧ g.g.aGroups = 3 ∧ g.g.aRows = 41 ∧
  g.g.hGroups = 4 ∧ g.g.hRows = 76 ∧
  V.ed.vec = shdP_epPrm.n + shdP_epPrm.qPad ∧ V.ed.checks = shdP_epPrm.nQ ∧
  V.ed.encCols = shdP_epPrm.nn ∧ V.ed.path = 11 ∧
  (∃ e0, jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0) ∧
  (∃ e1, jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1) ∧
  (∃ e2, jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2) ∧
  (∃ e3, jOutColumnsLimit V.ed.checks 6 V.ed.path = .ok e3) ∧
  ∀ cx, (V.bp cx).geom.slots = g.g.slots ∧ (V.bp cx).geom.terms = g.g.terms ∧ g.g.slots.length = 4

private theorem inStageGeom_facts (P : ShieldInstance) :
    InStageGeomFacts (shieldConfigR lrV2 P).input := by
  let V := (shieldConfigR lrV2 P).input
  let g := jInStageGeom V
  have hnums := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  have hns : V.lay.ns = 4 := rfl
  have haR : V.lay.aRows = 41 := hnums.1
  have hhR : V.lay.hRows = 76 := hnums.2.1
  have hslotsLen : g.g.slots.length = 4 := by
    show (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.length = 4
    rw [hnums.2.2.2]; rfl
  have htermsLen : g.g.terms.length = 4 := by
    show (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomTerms.length = 4
    simp [Lay.geomTerms, incLay, incSched]
  refine ⟨jInStageGeom_ok V, rfl, hslotsLen.trans htermsLen.symm, rfl, rfl,
    rfl, rfl, rfl, rfl, by show 2 * V.lay.ns + 4 = 2 * 4 + 4; rw [hns],
    rfl, rfl, rfl, rfl, rfl, haR, rfl, hhR, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, hslotsLen⟩⟩
  · show ∃ e0, jOutColumnsLimit mQ (2 * V.lay.ns + 4) 12 = .ok e0
    rw [hns]; exact exists_ok_of_isOk (by decide)
  · show ∃ e1, jOutColumnsLimit 256 V.lay.aRows 14 = .ok e1
    rw [haR]; exact exists_ok_of_isOk (by decide)
  · show ∃ e2, jOutColumnsLimit 256 V.lay.hRows 14 = .ok e2
    rw [hhR]; exact exists_ok_of_isOk (by decide)
  · show ∃ e3, jOutColumnsLimit shdP_epPrm.nQ 6 11 = .ok e3
    exact exists_ok_of_isOk (by decide)

private abbrev BlkGeomFacts (bp : BlockParams) : Prop :=
  let g := bp.geom
  g.slots = bp.geom.slots ∧ g.terms = bp.geom.terms ∧ g.slots.length = 23 ∧ g.slots.length = g.terms.length ∧
  g.maskVec = 2 * mMsg ∧ g.maskChecks = mQ ∧ g.maskDom = 2 ^ 12 ∧ g.maskPath = 12 ∧ g.mRows = 2 * 23 + 4 ∧
  (∃ e0, retainedMaskExtent g = .ok e0) ∧ bp.maskPath = 12

private theorem blkGeom_facts (P : ShieldInstance) (k : Fin blocks) :
    BlkGeomFacts ((shieldConfigR lrV2 P).middle k) := by
  have hgeom : ((shieldConfigR lrV2 P).middle k).geom = cBlkGeom :=
    topBlk_geom lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  have hmp : ((shieldConfigR lrV2 P).middle k).maskPath = 12 := by
    obtain ⟨Ly, Pb, h⟩ := topBlk_cov lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
    show (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.jPkR lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).maskPath = 12
    rw [h]; rfl
  dsimp only [BlkGeomFacts]
  refine ⟨rfl, rfl, by rw [hgeom]; decide, by rw [hgeom]; decide,
    by rw [hgeom]; decide, by rw [hgeom]; decide, by rw [hgeom]; decide,
    by rw [hgeom]; decide, by rw [hgeom]; decide, ?_, hmp⟩
  rw [hgeom]
  exact exists_ok_of_isOk (by decide)

private abbrev OutStageGeomFacts (V : OutcV) : Prop :=
  let g := jOutStageGeom V.pub V.geo.bLogN V.blk
  jOutWireGeomOk g = true ∧ g.magic.length = 8 ∧ g.g.slots.length = g.g.terms.length ∧
  g.hasB = false ∧ g.closes = [] ∧
  g.g.maskVec = 2 * mMsg ∧ g.g.maskChecks = mQ ∧ g.g.maskDom = 2 ^ 12 ∧ g.g.maskPath = 12 ∧ g.g.mRows = 2 * 8 + 4 ∧
  g.g.blk.vec = shdP_stgPrm.n + shdP_stgPrm.qPad ∧ g.g.blk.checks = shdP_stgPrm.nQ ∧
  g.g.blk.encCols = shdP_stgPrm.nn ∧ g.g.blk.path = 14 ∧ g.g.aGroups = 16 ∧ g.g.aRows = 76 ∧
  g.g.hGroups = 5 ∧ g.g.hRows = 38 ∧
  (∃ e0, jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0) ∧
  (∃ e1, jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1) ∧
  (∃ e2, jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2) ∧
  V.bp.geom.slots = g.g.slots ∧ V.bp.geom.terms = g.g.terms ∧ g.g.slots.length = 8

private theorem outStageGeom_facts (P : ShieldInstance) :
    OutStageGeomFacts (shieldConfigR lrV2 P).output := by
  let V := (shieldConfigR lrV2 P).output
  let g := jOutStageGeom V.pub V.geo.bLogN V.blk
  have hnums := shdP_outcLay_nums P.statement P.weightsDigest
  have hns : V.lay.ns = 8 := rfl
  have haR : V.lay.aRows = 76 := hnums.1
  have hhR : V.lay.hRows = 38 := hnums.2.1
  have hslotsLen : g.g.slots.length = 8 := by
    show (outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).geomSlots.length = 8
    have heq : outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14 =
        outcLay (shdP_outcPub P.statement P.weightsDigest) 14 := rfl
    rw [heq, hnums.2.2.2]; rfl
  have htermsLen : g.g.terms.length = 8 := by
    show (outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).geomTerms.length = 8
    simp [Lay.geomTerms, outcLay, outcSched]
  refine ⟨jOutStageGeom_ok _ _ _, rfl, hslotsLen.trans htermsLen.symm, rfl, rfl,
    rfl, rfl, rfl, rfl, by show 2 * V.lay.ns + 4 = 2 * 8 + 4; rw [hns],
    rfl, rfl, rfl, rfl, rfl, haR, rfl, hhR, ?_, ?_, ?_, rfl, rfl, hslotsLen⟩
  · show ∃ e0, jOutColumnsLimit mQ (2 * V.lay.ns + 4) 12 = .ok e0
    rw [hns]; exact exists_ok_of_isOk (by decide)
  · show ∃ e1, jOutColumnsLimit 256 V.lay.aRows 14 = .ok e1
    rw [haR]; exact exists_ok_of_isOk (by decide)
  · show ∃ e2, jOutColumnsLimit 256 V.lay.hRows 14 = .ok e2
    rw [hhR]; exact exists_ok_of_isOk (by decide)

private theorem andThen_congr {Q D α β : Type} {p₁ p₂ : PProg Q D α} {k₁ k₂ : α → PProg Q D β}
    (hp : p₁ = p₂) (hk : ∀ a, k₁ a = k₂ a) : p₁.andThen k₁ = p₂.andThen k₂ := by
  subst hp; exact congrArg (PProg.andThen p₁) (funext hk)

private theorem jIncFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hSD : C₁.statementDigest = C₂.statementDigest) (hIn : C₁.input = C₂.input)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed) :
    jIncFixedProg Lq hL20 cs C₁ s treeTok active before =
      jIncFixedProg Lq hL20 cs C₂ s treeTok active before := by
  rcases C₁ with ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  rcases C₂ with ⟨inp₂, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  dsimp only at hSD hIn; subst hSD hIn
  let C₁ : NativeConfig := ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  let C₂ : NativeConfig := ⟨inp₁, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₁, bd₂⟩
  have hBind : jIncBindProg Lq hL20 C₁ before = jIncBindProg Lq hL20 C₂ before := by
    unfold jIncBindProg; dsimp only [C₁, C₂]
  have hAM : ∀ t, jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C₁ s t =
      jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C₂ s t := fun _ => by
    unfold jIncAMHeadProg; dsimp only [C₁, C₂]
  have hSlotFn : (algorithmsR lrV2 C₁ shdP_U shdP_hbij).inSlot s =
      (algorithmsR lrV2 C₂ shdP_U shdP_hbij).inSlot s := rfl
  have hSlots : ∀ act rA rM ch tCh,
      jIncSlotsProg Lq hL20 cs (.inl .inH) C₁ s before act rA rM ch tCh =
      jIncSlotsProg Lq hL20 cs (.inl .inH) C₂ s before act rA rM ch tCh := fun _ _ _ _ _ => by
    unfold jIncSlotsProg; dsimp only [C₁, C₂]; rw [hSlotFn]
  have hAss : ∀ tB ws et hd rSl rM rT trE,
      jIncAssemble C₁ before tB ws et hd rSl rM rT trE =
      jIncAssemble C₂ before tB ws et hd rSl rM rT trE := fun _ _ _ _ _ _ _ _ => by
    unfold jIncAssemble; dsimp only [C₁, C₂]
  have hEnd : ∀ tA tH tM ws tB ch hd rSl trSl,
      jIncOpenEndProg Lq hL20 C₁ s before treeTok tA tH tM ws tB ch hd rSl trSl =
      jIncOpenEndProg Lq hL20 C₂ s before treeTok tA tH tM ws tB ch hd rSl trSl := fun _ _ _ _ _ _ _ _ _ => by
    unfold jIncOpenEndProg
    refine andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr rfl fun _ => congrArg PProg.ret (hAss _ _ _ _ _ _ _ _)
  show jIncFixedProg Lq hL20 cs C₁ s treeTok active before =
    jIncFixedProg Lq hL20 cs C₂ s treeTok active before
  unfold jIncFixedProg jIncFixedProgGen
  exact andThen_congr hBind fun _ =>
    andThen_congr (hAM _) fun _ =>
    andThen_congr (hSlots _ _ _ _ _) fun _ => hEnd _ _ _ _ _ _ _ _ _

private theorem algorithmsR_blockSlot_nf (C : NativeConfig) (s : NativeSample) (k : Fin blocks) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k =
      fun _ => ConcreteSlots.slotData shdP_U shdP_hbij (atLog (C.middle k) (C.middle k).endpointLogN)
        (readBlock shdP_U (s.middle k)) (ZK60.J.Blk.selected k.val)
        (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask := rfl

private theorem jBlkFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hBD : C₁.blockDigest = C₂.blockDigest) (hMid : C₁.middle = C₂.middle)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    jBlkFixedProg Lq hL20 cs C₁ bad s k active before wireStart =
      jBlkFixedProg Lq hL20 cs C₂ bad s k active before wireStart := by
  rcases C₁ with ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  rcases C₂ with ⟨inp₂, out₂, mid₂, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₂⟩
  dsimp only at hBD hMid; subst hBD hMid
  let C₁ : NativeConfig := ⟨inp₁, out₁, mid₁, H₁, stg₁, tow₁, bk₁, jk₁, nl₁, tr₁, sd₁, bd₁⟩
  let C₂ : NativeConfig := ⟨inp₂, out₂, mid₁, H₂, stg₂, tow₂, bk₂, jk₂, nl₂, tr₂, sd₂, bd₁⟩
  have hAM : jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C₁ s k before =
      jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C₂ s k before := by
    unfold jBlkCommitAMProg; dsimp only [C₁, C₂]
  have hBody : ∀ act bga tM tr0,
      jBlkBodyProg Lq hL20 C₁ s k before act bga tM tr0 =
      jBlkBodyProg Lq hL20 C₂ s k before act bga tM tr0 := fun _ _ _ _ => by
    unfold jBlkBodyProg
    rw [algorithmsR_blockSlot_nf C₁, algorithmsR_blockSlot_nf C₂]
  have hAss : ∀ blkAct et aR hR mR rSl mO tow trE,
      jBlkAssemble C₁ k blkAct before wireStart et aR hR mR rSl mO tow trE =
      jBlkAssemble C₂ k blkAct before wireStart et aR hR mR rSl mO tow trE := fun _ _ _ _ _ _ _ _ _ => by
    unfold jBlkAssemble; dsimp only [C₁, C₂]
  have hEnd : ∀ act ca ch mR rSl mO trM,
      jBlkEndProg Lq hL20 cs C₁ s k act before wireStart ca ch mR rSl mO trM =
      jBlkEndProg Lq hL20 cs C₂ s k act before wireStart ca ch mR rSl mO trM := fun _ _ _ _ _ _ _ => by
    unfold jBlkEndProg
    refine andThen_congr (by dsimp only [C₁, C₂]) fun _ =>
      andThen_congr rfl fun _ => congrArg PProg.ret (hAss _ _ _ _ _ _ _ _ _)
  show jBlkFixedProg Lq hL20 cs C₁ bad s k active before wireStart =
    jBlkFixedProg Lq hL20 cs C₂ bad s k active before wireStart
  unfold jBlkFixedProg jBlkFixedProgGen
  exact andThen_congr hAM fun _ =>
    andThen_congr rfl fun _ =>
    andThen_congr (hBody _ _ _ _) fun _ => hEnd _ _ _ _ _ _ _

private theorem jBlkChainFixedProg_congr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C₁ C₂ : NativeConfig)
    (hBD : C₁.blockDigest = C₂.blockDigest) (hMid : C₁.middle = C₂.middle)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
      (before : WireRun.RunState Committed) (wireStart : Dig),
      jBlkChainFixedProg Lq hL20 cs C₁ bad s start count hbound active before wireStart =
        jBlkChainFixedProg Lq hL20 cs C₂ bad s start count hbound active before wireStart
  | 0, _, _, _, _, _ => rfl
  | m + 1, start, hbound, active, before, wireStart => by
    unfold jBlkChainFixedProg
    refine andThen_congr (jBlkFixedProg_congr hL20 cs C₁ C₂ hBD hMid bad s ⟨start, by omega⟩ active before wireStart) fun r1 => ?_
    cases r1.1 with
    | none =>
      exact andThen_congr (jBlkChainFixedProg_congr hL20 cs C₁ C₂ hBD hMid bad s m (start + 1) (by omega) false
        { before with transcript := r1.2 } wireStart) fun _ => rfl
    | some p =>
      exact andThen_congr (jBlkChainFixedProg_congr hL20 cs C₁ C₂ hBD hMid bad s m (start + 1) (by omega) true
        p.1 p.2.2) fun _ => rfl

private theorem ownedSlotsFixedProg_res_shape_elog {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (P₁ P₂ : BlockParams) (hBP : BlockParamsShapeEq P₁ P₂)
    (elog₁ elog₂ : ℕ → ℕ) (helog : elog₁ = elog₂) (sel : ℕ → Option Lane)
    (D₁ : (s : ℕ) → Fp2 → SlotData (atLog P₁ (elog₁ s)))
    (D₂ : (s : ℕ) → Fp2 → SlotData (atLog P₂ (elog₂ s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (hdef : ∀ s hist dr, match (atLog P₁ (elog₁ s)).define s hist dr, (atLog P₂ (elog₂ s)).define s hist dr with
      | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False)
    (hCan₁ : ∀ s pr, DataCanon (D₁ s pr)) (hCan₂ : ∀ s pr, DataCanon (D₂ s pr))
    (hW₁ : ∀ s pr hist acc df c, WLenCanon (slotD (atLog P₁ (elog₁ s)) s) (slotN (atLog P₁ (elog₁ s)) s) ((D₁ s pr).strat s hist acc df c))
    (hW₂ : ∀ s pr hist acc df c, WLenCanon (slotD (atLog P₂ (elog₂ s)) s) (slotN (atLog P₂ (elog₂ s)) s) ((D₂ s pr).strat s hist acc df c))
    (hTL₁ : ∀ s pr hist acc df c full, ((D₁ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (hTL₂ : ∀ s pr hist acc df c full, ((D₂ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (H : QB Lq → Dig) (v : ℕ → Dig)
    (m s base : ℕ) (active : Bool) {cur₁ cur₂ : SlotCursor} (hcur : CursorShapeEq cur₁ cur₂) :
    let r₁ := (ownedSlotsFixedProg Lq hL20 P₁ elog₁ sel D₁ prep₁ stage beta gamma alpha m active s cur₁).res H v base
    let r₂ := (ownedSlotsFixedProg Lq hL20 P₂ elog₂ sel D₂ prep₂ stage beta gamma alpha m active s cur₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
    match r₁.1, r₂.1 with
    | none, none => True
    | some (sps₁, cur₁'), some (sps₂, cur₂') =>
        sps₁.length = m ∧ sps₂.length = m ∧
        (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape P₁ (s + j), slotTerms P₁ (s + j)) sps₁[j]) ∧
        (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape P₂ (s + j), slotTerms P₂ (s + j)) sps₂[j]) ∧
        CursorShapeEq cur₁' cur₂'
    | _, _ => False := by
  subst helog
  exact ownedSlotsFixedProg_res_shape hL20 P₁ P₂ hBP elog₁ sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha
    hdef hCan₁ hCan₂ hW₁ hW₂ hTL₁ hTL₂ H v m s base active hcur

private theorem slotProofShape_zip_of_idx {g : Geom} {P : BlockParams} {sps : List SlotProof}
    (hs : P.geom.slots = g.slots) (ht : P.geom.terms = g.terms) (hgt : g.slots.length = g.terms.length)
    (hlen : sps.length = g.slots.length)
    (h : ∀ (j : ℕ) (hj : j < sps.length), SlotProofShape (slotShape P (0 + j), slotTerms P (0 + j)) sps[j]) :
    ∀ (j : ℕ) (hj : j < sps.length), SlotProofShape ((g.slots.zip g.terms)[j]'(by simp [hgt]; omega)) sps[j] := by
  intro j hj
  have h1 := h j hj
  have hj1 : j < g.slots.length := by omega
  have hj2 : j < g.terms.length := by omega
  have heq : (g.slots.zip g.terms)[j]'(by simp [hgt]; omega) = (slotShape P (0 + j), slotTerms P (0 + j)) := by
    simp only [List.getElem_zip, slotShape, slotTerms, Nat.zero_add, hs, ht, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.getD_some]
  rwa [heq]

private theorem res_andThen_of {Q D α β : Type} (H : Q → D) (v : ℕ → D)
    {p : PProg Q D α} {f : α → PProg Q D β} {n base : ℕ}
    (hpt : p.PtLen n) {a : α} (ha : p.res H v base = a) :
    (p.andThen f).res H v base = (f a).res H v (base + n) := by
  rw [PProg.res_andThen H v p f n base hpt, ha]

private theorem jIncFixedProgGen_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (rBind : Dig × Tr) (hrBind : rBind = (jIncBindProg Lq hL20 C before).res H v base)
    (rAM : MerkleLevels (jTreeDepth tidA) × MerkleLevels (jTreeDepth tidM) × List Fp2 × Tr)
    (hrAM : rAM = (jIncAMHeadProg Lq hL20 cs tidA tidM C s rBind.2).res H v (base + 4))
    (rSl : MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : rSl = (jIncSlotsProg Lq hL20 cs tidH C s before
      (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
        !incAlphaBad (incCtx C.input.pub rAM.2.2.1))
      rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H v (base + 4 + jIncAMHeadLen tidA tidM)) :
    (jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok active before).res H v base =
      (jIncOpenEndProg Lq hL20 C s before treeTok
        (cast (congrArg MerkleLevels hdA) rAM.1)
        (cast (congrArg MerkleLevels hdH) rSl.1)
        (cast (congrArg MerkleLevels hdM) rAM.2.1)
        rBind.1 rBind.2 rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2).res H v (base + 4 + jIncAMHeadLen tidA tidM + jIncSlotsLen tidH) := by
  unfold jIncFixedProgGen
  rw [res_andThen_of H v (jIncBindProg_ptLen Lq hL20 C before) hrBind.symm]
  rw [res_andThen_of H v (jIncAMHeadProg_ptLen Lq hL20 cs tidA tidM C s _) hrAM.symm]
  rw [res_andThen_of H v (jIncSlotsProg_ptLen Lq hL20 cs tidH C hStg s before _ _ _ _ _) hrSl.symm]

private theorem jIncOpenEndProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeTok : MerkleLevels 11) (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (wireStart : Dig) (tBind : Tr) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (bOpen : ℕ)
    (cur1 : SlotCursor)
    (hcur1 : cur1 = match rSl with | some (_, cur') => cur' | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl })
    (rMAH : Option OwnedEndpoints.Opened × Tr)
    (hrMAH : rMAH = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
      treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.isSome cur1).res H v bOpen)
    (rTok : Option Exec.Block.OpeningZk × Tr)
    (hrTok : rTok = (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
      shdP_epOpenGeom s.token treeTok (rSl.isSome && rMAH.1.isSome)
      (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
      cur1.acc.claims.inp rMAH.2).res H v (bOpen + 338))
    (endTag : Dig)
    (hendTag : endTag = (posTagKeyed Lq (by omega) JTrTag.stage.key rTok.2).res H v (bOpen + 338 + 73)) :
    (jIncOpenEndProg Lq hL20 C s before treeTok treeA treeH treeM wireStart tBind ch head rSl trSl).res H v bOpen =
      jIncAssemble C before tBind wireStart endTag head rSl rMAH.1 rTok.1 rTok.2 := by
  cases rSl with
  | none =>
    dsimp only at hcur1
    subst hcur1
    unfold jIncOpenEndProg
    dsimp only at hrMAH hrTok ⊢
    rw [res_andThen_of H v (openMAH_inc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
    rw [res_andThen_of H v (tokAudit_len ▸ B1StageShape.openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 _ _ _ _ _ _ _) hrTok.symm]
    rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
    rfl
  | some p =>
    obtain ⟨sps, cur'⟩ := p
    dsimp only at hcur1
    subst hcur1
    unfold jIncOpenEndProg
    dsimp only at hrMAH hrTok ⊢
    rw [res_andThen_of H v (openMAH_inc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
    rw [res_andThen_of H v (tokAudit_len ▸ B1StageShape.openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 _ _ _ _ _ _ _) hrTok.symm]
    rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
    rfl

private theorem jIncAssemble_shape_indep (C : NativeConfig) (hGF : InStageGeomFacts C.input) (ch : List Fp2)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (tB₁ tB₂ : Tr) (ws₁ ws₂ et₁ et₂ : Dig) (hd₁ hd₂ : EndpointSlotHead)
    (rSl₁ rSl₂ : Option (List SlotProof × SlotCursor))
    (rM₁ rM₂ : Option OwnedEndpoints.Opened)
    (rT₁ rT₂ : Option Exec.Block.OpeningZk)
    (trE₁ trE₂ : Tr) (posM posA posH posT : List ℕ)
    (hSlEq : rSl₁.isSome = rSl₂.isSome)
    (hSlSome : ∀ sps₁ cur₁' sps₂ cur₂', rSl₁ = some (sps₁, cur₁') → rSl₂ = some (sps₂, cur₂') →
      sps₁.length = 4 ∧ sps₂.length = 4 ∧
      (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
        slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₁[j]) ∧
      (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
        slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₂[j]) ∧
      CursorShapeEq cur₁' cur₂')
    (hMAHEq : rM₁.isSome = rM₂.isSome)
    (hMAHSome : ∀ o₁ o₂, rM₁ = some o₁ → rM₂ = some o₂ →
      MaskOpenShape (jInStageGeom C.input).g o₁.maskProof posM ∧
      MaskOpenShape (jInStageGeom C.input).g o₂.maskProof posM ∧
      OpenZkShape (jInStageGeom C.input).g.blk 3 41 o₁.aProof posA ∧
      OpenZkShape (jInStageGeom C.input).g.blk 3 41 o₂.aProof posA ∧
      OpenZkShape (jInStageGeom C.input).g.blk 4 76 o₁.hProof posH ∧
      OpenZkShape (jInStageGeom C.input).g.blk 4 76 o₂.hProof posH ∧
      o₁.afterH.counter = o₂.afterH.counter ∧ o₁.afterH.key = JTrTag.stage.key ∧ o₂.afterH.key = JTrTag.stage.key)
    (htrCtr : trE₁.counter = trE₂.counter) (htrK₁ : trE₁.key = JTrTag.stage.key) (htrK₂ : trE₂.key = JTrTag.stage.key)
    (hTokEq : rT₁.isSome = rT₂.isSome)
    (hTokSome : ∀ cl₁ cl₂, rT₁ = some cl₁ → rT₂ = some cl₂ →
      OpenZkShape C.input.ed 1 6 cl₁ posT ∧ OpenZkShape C.input.ed 1 6 cl₂ posT) :
    let out₁ := jIncAssemble C before₁ tB₁ ws₁ et₁ hd₁ rSl₁ rM₁ rT₁ trE₁
    let out₂ := jIncAssemble C before₂ tB₂ ws₂ et₂ hd₂ rSl₂ rM₂ rT₂ trE₂
    out₁.2.counter = out₂.2.counter ∧ out₁.2.key = JTrTag.stage.key ∧ out₂.2.key = JTrTag.stage.key ∧
    out₁.1.isSome = out₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      out₁.1 = some (st₁', f₁, e₁) → out₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  have hAsSnd : ∀ (bf : WireRun.RunState Committed) (tB : Tr) (ws et : Dig) (hd : EndpointSlotHead)
      (rSl : Option (List SlotProof × SlotCursor)) (rM : Option OwnedEndpoints.Opened) (rT : Option Exec.Block.OpeningZk) (trE : Tr),
      (jIncAssemble C bf tB ws et hd rSl rM rT trE).2 = trE := by
    intro bf tB ws et hd rSl rM rT trE
    unfold jIncAssemble
    cases rSl with | none => rfl | some p =>
    cases rM with | none => rfl | some o =>
    cases rT with | none => rfl | some cl =>
    dsimp only; split_ifs
    · cases encodeInJPure _ _ _ _ _ _ <;> rfl
    · rfl
  refine ⟨by rw [hAsSnd, hAsSnd]; exact htrCtr, by rw [hAsSnd]; exact htrK₁, by rw [hAsSnd]; exact htrK₂, ?_⟩
  unfold jIncAssemble
  cases hr1 : rSl₁ <;> cases hr2 : rSl₂
  · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
  · simp [hr1, hr2] at hSlEq
  · simp [hr1, hr2] at hSlEq
  · rename_i p1 p2
    obtain ⟨sps₁, cur₁'⟩ := p1
    obtain ⟨sps₂, cur₂'⟩ := p2
    have hSl := hSlSome sps₁ cur₁' sps₂ cur₂' hr1 hr2
    cases hm1 : rM₁ <;> cases hm2 : rM₂
    · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
    · simp [hm1, hm2] at hMAHEq
    · simp [hm1, hm2] at hMAHEq
    · rename_i o1 o2
      have hMAH := hMAHSome o1 o2 hm1 hm2
      cases ht1 : rT₁ <;> cases ht2 : rT₂
      · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
      · simp [ht1, ht2] at hTokEq
      · simp [ht1, ht2] at hTokEq
      · rename_i cl1 cl2
        have ht := hTokSome cl1 cl2 ht1 ht2
        dsimp only
        have houtEmp : cur₁'.acc.claims.out.isEmpty = cur₂'.acc.claims.out.isEmpty :=
          zclaimShapeEq_isEmpty hSl.2.2.2.2.acc.claims.out
        rw [houtEmp]
        split_ifs with hemp
        · obtain ⟨e0, he0⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨e1, he1⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨e2, he2⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨e3, he3⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hbpF := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (incCtx C.input.pub ch)
          have hEncOk := encodeInJPure_isOk_eq (jInStageGeom C.input) C.input.ed 6
            hGF.1 hGF.2.1 hGF.2.2.1 hGF.2.2.2.1 hGF.2.2.2.2.1
            (by rw [hGF.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.1])
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
            e0 e1 e2 e3 he0 he1 he2 he3
            before₁.owner.sourceSeal.root before₂.owner.sourceSeal.root
            before₁.binding before₂.binding ws₁ ws₂ et₁ et₂
            (seg₁ := ⟨none, o1.core hd₁ sps₁, [cl1]⟩)
            (seg₂ := ⟨none, o2.core hd₂ sps₂, [cl2]⟩)
            rfl rfl rfl rfl (hSl.1.trans hbpF.2.2.symm) (hSl.2.1.trans hbpF.2.2.symm)
            (slotProofShape_zip_of_idx hbpF.1 hbpF.2.1 hGF.2.2.1 (hSl.1.trans hbpF.2.2.symm) hSl.2.2.1)
            (slotProofShape_zip_of_idx hbpF.1 hbpF.2.1 hGF.2.2.1 (hSl.2.1.trans hbpF.2.2.symm) hSl.2.2.2.1)
            hMAH.1 hMAH.2.1
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.1)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.1)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.1)
            (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.2.1)
            ht.1 ht.2
          cases he1' : encodeInJPure (jInStageGeom C.input) ⟨none, o1.core hd₁ sps₁, [cl1]⟩ before₁.owner.sourceSeal.root before₁.binding ws₁ et₁ with
          | error _ =>
            cases he2' : encodeInJPure (jInStageGeom C.input) ⟨none, o2.core hd₂ sps₂, [cl2]⟩ before₂.owner.sourceSeal.root before₂.binding ws₂ et₂ with
            | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
            | ok _ => rw [he1', he2'] at hEncOk; cases hEncOk
          | ok fr1 =>
            cases he2' : encodeInJPure (jInStageGeom C.input) ⟨none, o2.core hd₂ sps₂, [cl2]⟩ before₂.owner.sourceSeal.root before₂.binding ws₂ et₂ with
            | error _ => rw [he1', he2'] at hEncOk; cases hEncOk
            | ok fr2 =>
              refine ⟨rfl, fun st₁' f₁ e₁ st₂' f₂ e₂ h1' h2' => ?_⟩
              cases h1'; cases h2'
              exact ⟨⟨rfl, htrCtr, htrK₁.trans htrK₂.symm, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, hSl.2.2.2.2.pairs.1,
                hSl.2.2.2.2.census, hSl.2.2.2.2.pairs, hbefore.msgLen, hbefore.pairLen⟩, rfl, rfl⟩
        · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩

private theorem jIncFixedProgGen_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hGF : InStageGeomFacts C.input)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (treeTok₁ treeTok₂ : MerkleLevels 11) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (jIncFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C s₁ treeTok₁ active before₁).res H v base
    let r₂ := (jIncFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C s₂ treeTok₂ active before₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  suffices ∀ out₁ out₂ : JStageOut,
      out₁ = (jIncFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C s₁ treeTok₁ active before₁).res H v base →
      out₂ = (jIncFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C s₂ treeTok₂ active before₂).res H v base →
      out₁.2.counter = out₂.2.counter ∧ out₁.2.key = JTrTag.stage.key ∧ out₂.2.key = JTrTag.stage.key ∧
      out₁.1.isSome = out₂.1.isSome ∧
      ∀ st₁' f₁ e₁ st₂' f₂ e₂,
        out₁.1 = some (st₁', f₁, e₁) → out₂.1 = some (st₂', f₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal by
    exact this _ _ rfl rfl
  intro out₁ out₂ hout₁ hout₂
  obtain ⟨rBind₁, hrBind₁⟩ : ∃ x, x = (jIncBindProg Lq hL20 C before₁).res H v base := ⟨_, rfl⟩
  obtain ⟨rBind₂, hrBind₂⟩ : ∃ x, x = (jIncBindProg Lq hL20 C before₂).res H v base := ⟨_, rfl⟩
  have hBindCtr : rBind₁.2.counter = rBind₂.2.counter ∧ rBind₁.2.key = JTrTag.stage.key ∧ rBind₂.2.key = JTrTag.stage.key := by
    have hb : ∀ (bf : WireRun.RunState Committed),
        ((jIncBindProg Lq hL20 C bf).res H v base).2.counter = bf.transcript.counter ∧
        ((jIncBindProg Lq hL20 C bf).res H v base).2.key = JTrTag.stage.key := by
      intro bf
      unfold jIncBindProg
      rw [PProg.res_andThen H v _ _ 2 base (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key bf.transcript)]
      rw [PProg.res_andThen H v _ _ 2 (base + 2) (jBindOpsFixedProg_ptLen Lq hL20 bf.transcript _ _)]
      rw [jBindOpsFixedProg_res Lq hL20 bf.transcript _ _ H v (base + 2)]
      exact ⟨rfl, rfl⟩
    have hb1 := hb before₁; rw [← hrBind₁] at hb1
    have hb2 := hb before₂; rw [← hrBind₂] at hb2
    exact ⟨hb1.1.trans (hbefore.ctr.trans hb2.1.symm), hb1.2, hb2.2⟩
  obtain ⟨rAM₁, hrAM₁⟩ : ∃ x, x = (jIncAMHeadProg Lq hL20 cs₁ tidA tidM C s₁ rBind₁.2).res H v (base + 4) := ⟨_, rfl⟩
  obtain ⟨rAM₂, hrAM₂⟩ : ∃ x, x = (jIncAMHeadProg Lq hL20 cs₂ tidA tidM C s₂ rBind₂.2).res H v (base + 4) := ⟨_, rfl⟩
  have hAM : rAM₁.2.2.1 = rAM₂.2.2.1 ∧ rAM₁.2.2.2.counter = rAM₂.2.2.2.counter ∧
      rAM₁.2.2.2.key = JTrTag.stage.key ∧ rAM₂.2.2.2.key = JTrTag.stage.key := by
    have ha : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (tb : Tr),
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.1 =
          (List.range 15).map (fun j => challengeFp2Of (v (base + 4 + treePtLen tidA + treePtLen tidM + 6 + j))) ∧
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.2.counter = tb.counter + UInt64.ofNat 15 ∧
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.2.key = JTrTag.stage.key := by
      intro cs s tb
      unfold jIncAMHeadProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidA) (base + 4) (commitTableFixedProg_ptLen Lq hL20 cs tidA _)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + 4 + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _)]
      rw [PProg.res_andThen H v _ _ 6 (base + 4 + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tb _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v tb _ _ (base + 4 + treePtLen tidA + treePtLen tidM)]
      rw [PProg.res_andThen H v _ _ 15 (base + 4 + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 15 _)]
      rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 15 _ (base + 4 + treePtLen tidA + treePtLen tidM + 6)]
      have hne : ∀ ar mr, incHeadPairs C.input ar mr ≠ [] := fun _ _ => by simp [incHeadPairs]
      have h15 : (15 : ℕ) ≠ 0 := by decide
      simp only [PProg.res, hne, h15, ↓reduceIte, and_self]
    have h1 := ha cs₁ s₁ rBind₁.2; rw [← hrAM₁] at h1
    have h2 := ha cs₂ s₂ rBind₂.2; rw [← hrAM₂] at h2
    exact ⟨h1.1.trans h2.1.symm, by rw [h1.2.1, h2.2.1, hBindCtr.1], h1.2.2, h2.2.2⟩
  have hActEq :
      (active && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
        !incAlphaBad (incCtx C.input.pub rAM₁.2.2.1)) =
      (active && decide (before₂.cursor = .inC ∧ before₂.root = none ∧ before₂.transcript.key.isSome = true) &&
        !incAlphaBad (incCtx C.input.pub rAM₂.2.2.1)) := by
    have hroot : (before₁.root = none) ↔ (before₂.root = none) := by
      have hs := hbefore.rootIsSome
      cases hr1 : before₁.root <;> cases hr2 : before₂.root <;> rw [hr1, hr2] at hs <;> simp at hs ⊢
    rw [hbefore.cursor, hbefore.key, hAM.1]
    simp only [hroot]
  set ch := rAM₁.2.2.1
  set bSl := base + 4 + jIncAMHeadLen tidA tidM
  set slAct := active && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
    !incAlphaBad (incCtx C.input.pub ch)
  obtain ⟨rSl₁, hrSl₁⟩ : ∃ x, x = (jIncSlotsProg Lq hL20 cs₁ tidH C s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2).res H v bSl := ⟨_, rfl⟩
  obtain ⟨rSl₂, hrSl₂⟩ : ∃ x, x = (jIncSlotsProg Lq hL20 cs₂ tidH C s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2).res H v bSl := ⟨_, rfl⟩
  rw [jIncFixedProgGen_res_eq hL20 cs₁ tidA tidM tidH hdA hdM hdH C hStg s₁ treeTok₁ active before₁ H v base rBind₁ hrBind₁ rAM₁ hrAM₁ rSl₁ hrSl₁] at hout₁
  rw [jIncFixedProgGen_res_eq hL20 cs₂ tidA tidM tidH hdA hdM hdH C hStg s₂ treeTok₂ active before₂ H v base rBind₂ hrBind₂ rAM₂ hrAM₂ rSl₂ (by rw [← hActEq, ← hAM.1]; exact hrSl₂)] at hout₂
  have hSl : rSl₁.2.2.2.counter = rSl₂.2.2.2.counter ∧ rSl₁.2.2.2.key = rSl₂.2.2.2.key ∧
      match rSl₁.2.2.1, rSl₂.2.2.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = 4 ∧ sps₂.length = 4 ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
            slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
            slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂'
      | _, _ => False := by
    have hinv₁ := algorithmsR_slot_invariants C s₁
    have hinv₂ := algorithmsR_slot_invariants C s₂
    have heval : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample)
        (bf : WireRun.RunState Committed) (act : Bool) (ar mr : Dig) (ch' : List Fp2) (tCh : Tr),
        (jIncSlotsProg Lq hL20 cs tidH C s bf act ar mr ch' tCh).res H v bSl =
          let treeH := (commitTableFixedProg Lq hL20 cs tidH (s.input.h ch')).res H v bSl
          let tH := (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)
          let rOw := (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch'))
            (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch')
            bf.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 act 0
            (slotStart ⟨ar, mr, treeH.getRoot, ch', tH⟩ bf.owner.pairs bf.joint.census)).res H v (bSl + treePtLen tidH + 3)
          (treeH, ⟨ar, mr, treeH.getRoot, ch', tH⟩, rOw.1, rOw.2) := by
      intro cs s bf act ar mr ch' tCh
      unfold jIncSlotsProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs tidH _)]
      rw [PProg.res_andThen H v _ _ 3 (bSl + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)]
      have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch')) 0 4 = 167 := by
        rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
      rw [PProg.res_andThen H v _ _ 167 (bSl + treePtLen tidH + 3)
        (h167 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 act 0 _)]
      rfl
    have he1 := heval cs₁ s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2
    have he2 := heval cs₂ s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2
    rw [hrSl₁, hrSl₂, he1, he2]
    dsimp only
    have htHctr :
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter =
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key := by
      rw [trAbsOpsFixedProg_res, trAbsOpsFixedProg_res]
      have hne : ∀ (r : Dig) (a b : ℕ), rootAbsPairs labH r a b ≠ [] := fun _ _ _ => by simp [rootAbsPairs]
      simp only [hne, ↓reduceIte, hAM.2.1, and_self]
    have hcur0 : CursorShapeEq
        (slotStart ⟨rAM₁.1.getRoot, rAM₁.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₁.owner.pairs before₁.joint.census)
        (slotStart ⟨rAM₂.1.getRoot, rAM₂.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₂.owner.pairs before₂.joint.census) :=
      ⟨rfl, accShapeEq_empty, htHctr.1, htHctr.2.1.trans htHctr.2.2.symm, hbefore.pairs, hbefore.census⟩
    have hdef : ∀ s hist dr,
        match (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr,
              (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr with
        | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False := by
      intro s hist dr
      cases (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr with
      | error _ => trivial
      | ok df => exact slotDefShapeEq_refl df
    exact ownedSlotsFixedProg_res_shape hL20
      (C.input.bp (incCtx C.input.pub ch)) (C.input.bp (incCtx C.input.pub ch))
      (blockParamsShapeEq_refl _) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch)
      before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
      hdef (hinv₁.1 ch) (hinv₂.1 ch) (hinv₁.2.1 ch) (hinv₂.2.1 ch) (hinv₁.2.2.1 ch) (hinv₂.2.2.1 ch)
      H v 4 0 (bSl + treePtLen tidH + 3) slAct hcur0
  set bOpen := bSl + jIncSlotsLen tidH
  set tA₁ : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM₁.1
  set tA₂ : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM₂.1
  set tH₁ : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl₁.1
  set tH₂ : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl₂.1
  set tM₁ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₁.2.1
  set tM₂ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₂.2.1
  obtain ⟨cur1₁, hcur1₁⟩ : ∃ x : SlotCursor, x = match rSl₁.2.2.1 with
    | some (_, cur') => cur' | none => { slotStart rSl₁.2.1 before₁.owner.pairs before₁.joint.census with tr := rSl₁.2.2.2 } := ⟨_, rfl⟩
  obtain ⟨cur1₂, hcur1₂⟩ : ∃ x : SlotCursor, x = match rSl₂.2.2.1 with
    | some (_, cur') => cur' | none => { slotStart rSl₂.2.1 before₂.owner.pairs before₂.joint.census with tr := rSl₂.2.2.2 } := ⟨_, rfl⟩
  have hcur1 : CursorShapeEq cur1₁ cur1₂ ∧ rSl₁.2.2.1.isSome = rSl₂.2.2.1.isSome := by
    have h := hSl.2.2
    rw [hcur1₁, hcur1₂]
    cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1
    · exact ⟨⟨rfl, accShapeEq_empty, hSl.1, hSl.2.1, hbefore.pairs, hbefore.census⟩, rfl⟩
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact ⟨h.2.2.2.2, rfl⟩
  obtain ⟨rMAH₁, hrMAH₁⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₁.input.a (s₁.input.h ch) tM₁ tA₁ tH₁
    C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl₁.2.2.1.isSome cur1₁).res H v bOpen := ⟨_, rfl⟩
  obtain ⟨rMAH₂, hrMAH₂⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) s₂.input.m s₂.input.a (s₂.input.h ch) tM₂ tA₂ tH₂
    C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl₁.2.2.1.isSome cur1₂).res H v bOpen := ⟨_, rfl⟩
  have hMAH := openMAHFixedProg_res_shape hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) (jInStageGeom C.input).g (by decide) (by decide)
    hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.1
    hGF.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    s₁.input.m s₂.input.m s₁.input.a s₂.input.a (s₁.input.h ch) (s₂.input.h ch)
    ⟨hs₁.inARows, hs₂.inARows⟩ ⟨hs₁.inHRows ch, hs₂.inHRows ch⟩
    hs₁.inACols hs₂.inACols (hs₁.inHCols ch) (hs₂.inHCols ch)
    tM₁ tM₂ tA₁ tA₂ tH₁ tH₂
    C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl₁.2.2.1.isSome hcur1.1 H v bOpen
  dsimp only at hMAH
  rw [← hrMAH₁, ← hrMAH₂] at hMAH
  have hrMAHIsSome : rMAH₁.1.isSome = rMAH₂.1.isSome := by
    have hm := hMAH.2.2.2
    cases h1 : rMAH₁.1 <;> cases h2 : rMAH₂.1 <;> simp [h1, h2] at hm ⊢
  have hTokParts := zclaimShapeEq_map_parts hcur1.1.acc.claims.inp
  have hTokHdr := tokenEpHdrOk_of_parts C.input.geo.epDataRows C.input.pub.epN hTokParts
  obtain ⟨rTok₁, hrTok₁⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom
    s₁.token treeTok₁ (rSl₁.2.2.1.isSome && rMAH₁.1.isSome)
    (tokenEpHdrOk cur1₁.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN) cur1₁.acc.claims.inp rMAH₁.2).res H v (bOpen + 338) := ⟨_, rfl⟩
  obtain ⟨rTok₂, hrTok₂⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom
    s₂.token treeTok₂ (rSl₁.2.2.1.isSome && rMAH₁.1.isSome)
    (tokenEpHdrOk cur1₁.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN) cur1₂.acc.claims.inp rMAH₂.2).res H v (bOpen + 338) := ⟨_, rfl⟩
  have hTok := openingAuditFixedProg_res_shape hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom C.input.ed
    (by decide) (by decide)
    hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    s₁.token s₂.token ⟨hs₁.tokRows, hs₂.tokRows⟩ hs₁.tokCols hs₂.tokCols treeTok₁ treeTok₂
    (rSl₁.2.2.1.isSome && rMAH₁.1.isSome)
    (tokenEpHdrOk cur1₁.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
    hTokParts rMAH₁.2 rMAH₂.2 hMAH.1 H v (bOpen + 338)
  dsimp only at hTok
  rw [← hrTok₁, ← hrTok₂] at hTok
  obtain ⟨et₁, het₁⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTok₁.2).res H v (bOpen + 338 + 73) := ⟨_, rfl⟩
  obtain ⟨et₂, het₂⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTok₂.2).res H v (bOpen + 338 + 73) := ⟨_, rfl⟩
  rw [jIncOpenEndProg_res_eq hL20 C s₁ before₁ treeTok₁ tA₁ tH₁ tM₁ rBind₁.1 rBind₁.2 ch rSl₁.2.1 rSl₁.2.2.1 rSl₁.2.2.2
    H v bOpen cur1₁ hcur1₁ rMAH₁ hrMAH₁ rTok₁ hrTok₁ et₁ het₁] at hout₁
  rw [jIncOpenEndProg_res_eq hL20 C s₂ before₂ treeTok₂ tA₂ tH₂ tM₂ rBind₂.1 rBind₂.2 rAM₂.2.2.1 rSl₂.2.1 rSl₂.2.2.1 rSl₂.2.2.2
    H v bOpen cur1₂ hcur1₂ rMAH₂ (by rw [← hAM.1, ← hcur1.2]; exact hrMAH₂)
    rTok₂ (by rw [← hcur1.2, ← hrMAHIsSome, ← hTokHdr]; exact hrTok₂) et₂ het₂] at hout₂
  rw [hout₁, hout₂]
  exact jIncAssemble_shape_indep C hGF ch hbefore rBind₁.2 rBind₂.2 rBind₁.1 rBind₂.1 et₁ et₂ rSl₁.2.1 rSl₂.2.1
    rSl₁.2.2.1 rSl₂.2.2.1 rMAH₁.1 rMAH₂.1 rTok₁.1 rTok₂.1 rTok₁.2 rTok₂.2 _ _ _ _
    (by have h := hSl.2.2; cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1 <;> simp [h1, h2] at h ⊢)
    (by intro s1 c1 s2 c2 h1 h2; have h := hSl.2.2; rw [h1, h2] at h; exact h)
    (by have h := hMAH.2.2.2; cases h1 : rMAH₁.1 <;> cases h2 : rMAH₂.1 <;> simp [h1, h2] at h ⊢)
    (by intro o1 o2 h1 h2; have h := hMAH.2.2.2; rw [h1, h2] at h; exact h)
    hTok.1 hTok.2.1 hTok.2.2.1
    (by have h := hTok.2.2.2; cases h1 : rTok₁.1 <;> cases h2 : rTok₂.1 <;> simp [h1, h2] at h ⊢)
    (by intro cl1 cl2 h1 h2; have h := hTok.2.2.2; rw [h1, h2] at h; exact h)

/-- Stage `IN-C` `.res` shape-independence across any two admissible samples/coins. -/
private theorem jIncFixedProg_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hGF : InStageGeomFacts C.input)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (treeTok₁ treeTok₂ : MerkleLevels 11) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok₁ active before₁).res H v base
    let r₂ := (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok₂ active before₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal :=
  jIncFixedProgGen_res_shape_indep_C hL20 (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) rfl rfl rfl
    C hStg hGF cs₁ cs₂ hs₁ hs₂ treeTok₁ treeTok₂ active hbefore H v base

theorem jIncFixedProg_res_shape_indep {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (v₁ v₂ : ℕ) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (treeTok₁ treeTok₂ : MerkleLevels 11) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let C₁ := shieldConfigR lrV2 (dInstStatic cfg v₁)
    let C₂ := shieldConfigR lrV2 (dInstStatic cfg v₂)
    let r₁ := (jIncFixedProg Lq hL20 cs₁ C₁ s₁ treeTok₁ active before₁).res H v base
    let r₂ := (jIncFixedProg Lq hL20 cs₂ C₂ s₂ treeTok₂ active before₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  intro C₁ C₂
  dsimp only
  have hCfgEq := shieldConfigR_verdict_eq (dInstStatic cfg v₁) (dInstStatic cfg v₂)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [jIncFixedProg_congr hL20 cs₂ C₂ C₁ hCfgEq.1 hCfgEq.2.1 s₂ treeTok₂ active before₂]
  exact jIncFixedProg_res_shape_indep_C hL20 C₁
    (shieldConfigR_inc_stgSame (dInstStatic cfg v₁))
    (inStageGeom_facts (dInstStatic cfg v₁))
    cs₁ cs₂ hs₁ hs₂ treeTok₁ treeTok₂ active hbefore H v base

private theorem jBlkFixedProgGen_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (rAM : Tr × OracleData × MerkleLevels (jTreeDepth tidM))
    (hrAM : rAM = (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).res H v base)
    (rH : (Fp2 × Fp2 × Fp2) × OracleData × Tr)
    (hrH : rH = (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H v (base + jBlkCommitAMLen tidA tidM))
    (blkAct : Bool)
    (hblkAct : blkAct = (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1))
    (rB : Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr)
    (hrB : rB = (jBlkBodyProg Lq hL20 C s k before blkAct rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H v (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH)) :
    (jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before ws).res H v base =
      (jBlkEndProg Lq hL20 cs C s k blkAct before ws
        ⟨blkSrcA (s.middle k), rAM.2.1⟩ ⟨blkSrcH (s.middle k) rH.1, rH.2.1⟩
        rAM.2.2.getRoot rB.1 rB.2.1 rB.2.2).res H v (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373) := by
  unfold jBlkFixedProgGen
  rw [res_andThen_of H v (jBlkCommitAMProg_ptLen Lq hL20 cs tidA tidM C s k before) hrAM.symm]
  rw [res_andThen_of H v (jBlkDrawHProg_ptLen Lq hL20 cs tidH s k _ _ _) hrH.symm]
  dsimp only
  rw [← hblkAct]
  rw [res_andThen_of H v (jBlkBodyProg_ptLen Lq hL20 C hStg s k before _ _ _ _) hrB.symm]

private theorem jBlkEndProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (blkAct : Bool)
    (before : WireRun.RunState Committed) (ws : Dig)
    (ca ch : Committed) (mRoot : Dig) (rSl : Option (List SlotProof × SlotCursor))
    (maskOpen : Block.MaskOpening) (afterMask : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (bEnd : ℕ)
    (src : ZK60.B6b.TowerExec.BlockSrc)
    (hsrc : src = match rSl with
      | none => ⟨[], [], false⟩
      | some (_, cur') =>
        match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
            (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
        | .ok (src0, _, _) => src0
        | .error _ => ⟨[], [], false⟩)
    (rTow : List UInt8 × Tr)
    (hrTow : rTow = (blockTowerFixedProg Lq hL20 cs k ca ch src afterMask (s.middle k).tower).res H v bEnd)
    (endTag : Dig)
    (hendTag : endTag = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).res H v (bEnd + blkTowerLen k)) :
    (jBlkEndProg Lq hL20 cs C s k blkAct before ws ca ch mRoot rSl maskOpen afterMask).res H v bEnd =
      jBlkAssemble C k blkAct before ws endTag ca.oracle.root ch.oracle.root mRoot rSl maskOpen rTow.1 rTow.2 := by
  cases rSl with
  | none =>
    dsimp only at hsrc; subst hsrc
    unfold jBlkEndProg; dsimp only at hrTow ⊢
    rw [res_andThen_of H v (blockTowerFixedProg_ptLen_resIndepH hL20 cs k _ _ _ _ _).1 hrTow.symm]
    rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
    rfl
  | some p =>
    obtain ⟨sps, cur'⟩ := p
    dsimp only at hsrc
    cases hop : openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
        (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
    | error e =>
      rw [hop] at hsrc; dsimp only at hsrc; subst hsrc
      unfold jBlkEndProg; dsimp only at hrTow ⊢; rw [hop]; dsimp only
      rw [res_andThen_of H v (blockTowerFixedProg_ptLen_resIndepH hL20 cs k _ _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl
    | ok res =>
      obtain ⟨src0, a1, a2⟩ := res
      rw [hop] at hsrc; dsimp only at hsrc; subst hsrc
      unfold jBlkEndProg; dsimp only at hrTow ⊢; rw [hop]; dsimp only
      rw [res_andThen_of H v (blockTowerFixedProg_ptLen_resIndepH hL20 cs k _ _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl

private theorem jBlkAssemble_shape_indep (C : NativeConfig) (k : Fin blocks) (hGF : BlkGeomFacts (C.middle k))
    (blkAct : Bool) {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ et₁ et₂ aR₁ aR₂ hR₁ hR₂ mR₁ mR₂ : Dig)
    (rSl₁ rSl₂ : Option (List SlotProof × SlotCursor))
    (mo₁ mo₂ : Block.MaskOpening) (tb₁ tb₂ : List UInt8) (trE₁ trE₂ : Tr) (posM : List ℕ)
    (hbEq : rSl₁.isSome = rSl₂.isSome)
    (hbSome : ∀ sps₁ cur₁' sps₂ cur₂', rSl₁ = some (sps₁, cur₁') → rSl₂ = some (sps₂, cur₂') →
      sps₁.length = 23 ∧ sps₂.length = 23 ∧
      (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape (C.middle k) (0 + j), slotTerms (C.middle k) (0 + j)) sps₁[j]) ∧
      (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape (C.middle k) (0 + j), slotTerms (C.middle k) (0 + j)) sps₂[j]) ∧
      CursorShapeEq cur₁' cur₂' ∧
      ((cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals →
        MaskOpenShape (C.middle k).geom mo₁ posM ∧ MaskOpenShape (C.middle k).geom mo₂ posM))
    (htb : tb₁.length = tb₂.length)
    (htrCtr : trE₁.counter = trE₂.counter) (htrK₁ : trE₁.key = JTrTag.stage.key) (htrK₂ : trE₂.key = JTrTag.stage.key) :
    let out₁ := jBlkAssemble C k blkAct before₁ ws₁ et₁ aR₁ hR₁ mR₁ rSl₁ mo₁ tb₁ trE₁
    let out₂ := jBlkAssemble C k blkAct before₂ ws₂ et₂ aR₂ hR₂ mR₂ rSl₂ mo₂ tb₂ trE₂
    out₁.2.counter = out₂.2.counter ∧ out₁.2.key = JTrTag.stage.key ∧ out₂.2.key = JTrTag.stage.key ∧
    out₁.1.isSome = out₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      out₁.1 = some (st₁', f₁, e₁) → out₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  have hAsSnd : ∀ (act : Bool) (bf : WireRun.RunState Committed) (ws en aR hR mR : Dig)
      (rSl : Option (List SlotProof × SlotCursor)) (mo : Block.MaskOpening) (tb : List UInt8) (trE : Tr),
      (jBlkAssemble C k act bf ws en aR hR mR rSl mo tb trE).2 = trE := by
    intro act bf ws en aR hR mR rSl mo tb trE
    unfold jBlkAssemble
    cases rSl with
    | none => rfl
    | some _ =>
      dsimp only
      split_ifs
      · cases encodeBlockJPure _ _ _ _ _ _ _ <;> rfl
      · rfl
  refine ⟨by rw [hAsSnd, hAsSnd]; exact htrCtr, by rw [hAsSnd]; exact htrK₁, by rw [hAsSnd]; exact htrK₂, ?_⟩
  unfold jBlkAssemble
  cases hr1 : rSl₁ <;> cases hr2 : rSl₂
  · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
  · simp [hr1, hr2] at hbEq
  · simp [hr1, hr2] at hbEq
  · rename_i p1 p2
    obtain ⟨sps₁, cur₁'⟩ := p1
    obtain ⟨sps₂, cur₂'⟩ := p2
    have hb := hbSome sps₁ cur₁' sps₂ cur₂' hr1 hr2
    dsimp only
    have hfsEq : decide ((cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals) =
        decide ((cur₂'.acc.fs ++ cur₂'.acc.hostFs).length = (C.middle k).nFunctionals) := by
      simp only [List.length_append, hb.2.2.2.2.1.acc.fs, hb.2.2.2.2.1.acc.hostFs]
    have hinpEq := zclaimShapeEq_isEmpty hb.2.2.2.2.1.acc.claims.inp
    have houtEq := zclaimShapeEq_isEmpty hb.2.2.2.2.1.acc.claims.out
    have hok := openingInput_mapShieldClaims_of_shapeEq hb.2.2.2.2.1.acc.claims.a hb.2.2.2.2.1.acc.claims.h (C.middle k).logupSumClaim
    cases h1' : openingInput BlockSources.mapShieldClaims cur₁'.acc.claims.a (cur₁'.acc.claims.h ++ [(C.middle k).logupSumClaim]) <;>
      cases h2' : openingInput BlockSources.mapShieldClaims cur₂'.acc.claims.a (cur₂'.acc.claims.h ++ [(C.middle k).logupSumClaim])
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ _ _ _ _ _ h _ => by cases h⟩
    · simp [h1', h2', Except.isOk, Except.toBool] at hok
    · simp [h1', h2', Except.isOk, Except.toBool] at hok
    · dsimp only
      by_cases hfsT : (cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals
      · obtain ⟨hm1, hm2⟩ := hb.2.2.2.2.2 hfsT
        have hmpEq : (C.middle k).maskPath = (C.middle k).geom.maskPath :=
          hGF.2.2.2.2.2.2.2.2.2.2.trans hGF.2.2.2.2.2.2.2.1.symm
        have hp1 : pathsDepth "M" (C.middle k).maskPath 0 mo₁.columns = .ok () :=
          pathsDepth_ok_of_shape "M" _ 0 _ fun c hc => hmpEq ▸ (hm1.2.2.2.2 c hc).2.2.1
        have hp2 : pathsDepth "M" (C.middle k).maskPath 0 mo₂.columns = .ok () :=
          pathsDepth_ok_of_shape "M" _ 0 _ fun c hc => hmpEq ▸ (hm2.2.2.2.2 c hc).2.2.1
        rw [hp1, hp2, hfsEq, hinpEq, houtEq]
        split_ifs with hcond
        · obtain ⟨e0, he0⟩ := hGF.2.2.2.2.2.2.2.2.2.1
          have hEncOk := encodeBlockJPure_isOk_eq (C.middle k).geom k e0 hGF.2.2.2.1 he0
            (by rw [hGF.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.1])
            before₁.binding before₂.binding ws₁ ws₂ et₁ et₂
            (f₁ := ⟨aR₁, hR₁, mR₁, sps₁, mo₁, tb₁⟩)
            (f₂ := ⟨aR₂, hR₂, mR₂, sps₂, mo₂, tb₂⟩)
            (hb.1.trans hGF.2.2.1.symm) (hb.2.1.trans hGF.2.2.1.symm)
            (slotProofShape_zip_of_idx hGF.1.symm hGF.2.1.symm hGF.2.2.2.1 (hb.1.trans hGF.2.2.1.symm) hb.2.2.1)
            (slotProofShape_zip_of_idx hGF.1.symm hGF.2.1.symm hGF.2.2.2.1 (hb.2.1.trans hGF.2.2.1.symm) hb.2.2.2.1)
            hm1 hm2 htb
          cases he1' : encodeBlockJPure (C.middle k).geom true k ⟨aR₁, hR₁, mR₁, sps₁, mo₁, tb₁⟩ before₁.binding ws₁ et₁ with
          | error _ =>
            cases he2' : encodeBlockJPure (C.middle k).geom true k ⟨aR₂, hR₂, mR₂, sps₂, mo₂, tb₂⟩ before₂.binding ws₂ et₂ with
            | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
            | ok _ => rw [he1', he2'] at hEncOk; cases hEncOk
          | ok fr1 =>
            cases he2' : encodeBlockJPure (C.middle k).geom true k ⟨aR₂, hR₂, mR₂, sps₂, mo₂, tb₂⟩ before₂.binding ws₂ et₂ with
            | error _ => rw [he1', he2'] at hEncOk; cases hEncOk
            | ok fr2 =>
              refine ⟨rfl, fun st₁' f₁ e₁ st₂' f₂ e₂ h1' h2' => ?_⟩
              cases h1'; cases h2'
              exact ⟨⟨rfl, htrCtr, htrK₁.trans htrK₂.symm, hbefore.rootIsSome, hbefore.rootEqSeal,
                hb.2.2.2.2.1.pairs.1, hb.2.2.2.2.1.census, hb.2.2.2.2.1.pairs, hbefore.msgLen, hbefore.pairLen⟩, rfl, rfl⟩
        · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
      · have hfsF : decide ((cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals) = false :=
          decide_eq_false hfsT
        have hfsF2 : decide ((cur₂'.acc.fs ++ cur₂'.acc.hostFs).length = (C.middle k).nFunctionals) = false :=
          hfsEq ▸ hfsF
        simp only [hfsF, hfsF2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun _ _ _ _ _ _ h _ => by cases h⟩

private theorem jBlkBodyProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (bga : Fp2 × Fp2 × Fp2) (treeM : MerkleLevels 12) (tH : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (bBody : ℕ)
    (oSl : Option (List SlotProof × SlotCursor) × Tr)
    (hoSl : oSl = (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 active 0 ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩).res H v bBody)
    (cur1 : SlotCursor)
    (hcur1 : cur1 = match oSl.1 with | some (_, cur') => cur' | none => ⟨[], {}, [], oSl.2, before.owner.pairs, before.joint.census⟩)
    (rM : Block.MaskOpening × Tr)
    (hrM : rM = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (oSl.1.isSome && decide ((cur1.acc.fs ++ cur1.acc.hostFs).length = (C.middle k).nFunctionals))
      (s.middle k).mask 23 treeM (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr).res H v (bBody + 1258)) :
    (jBlkBodyProg Lq hL20 C s k before active bga treeM tH).res H v bBody = (oSl.1, rM.1, rM.2) := by
  have h1258 : slotsFixedLen (C.middle k) 0 23 = 1258 := by
    rw [slotsFixedLen_of_stgSame (hStg k)]; exact slotsFixedLen_cBlkP
  unfold jBlkBodyProg
  rw [res_andThen_of H v (h1258 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 23 active 0 _) hoSl.symm]
  cases ho : oSl.1 with
  | none =>
    rw [ho] at hcur1 hrM; dsimp only at hcur1 hrM ⊢; subst hcur1
    rw [res_andThen_of H v (blkMask_len ▸ HonestShield.zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _) hrM.symm]
    rfl
  | some p =>
    obtain ⟨sps, cur'⟩ := p
    rw [ho] at hcur1 hrM; dsimp only at hcur1 hrM ⊢; subst hcur1
    rw [res_andThen_of H v (blkMask_len ▸ HonestShield.zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _) hrM.symm]
    rfl

private theorem jBlkFixedProgGen_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (tidA tidM tidH : JTreeId) (hdA : jBlkFirstGeo.a.codeLog = jTreeDepth tidA)
    (hdM : jTreeDepth tidM = 12) (hdH : jBlkFirstGeo.h.codeLog = jTreeDepth tidH)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (k : Fin blocks) (hGF : BlkGeomFacts (C.middle k))
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active before₁ ws₁).res H v base
    let r₂ := (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active before₂ ws₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  suffices ∀ out₁ out₂ : JStageOut,
      out₁ = (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active before₁ ws₁).res H v base →
      out₂ = (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active before₂ ws₂).res H v base →
      out₁.2.counter = out₂.2.counter ∧ out₁.2.key = JTrTag.stage.key ∧ out₂.2.key = JTrTag.stage.key ∧
      out₁.1.isSome = out₂.1.isSome ∧
      ∀ st₁' f₁ e₁ st₂' f₂ e₂,
        out₁.1 = some (st₁', f₁, e₁) → out₂.1 = some (st₂', f₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal by
    exact this _ _ rfl rfl
  intro out₁ out₂ hout₁ hout₂
  set bDrawH := base + jBlkCommitAMLen tidA tidM
  set bBody := bDrawH + jBlkDrawHLen tidH
  set bEnd := bBody + 1373
  obtain ⟨rAM₁, hrAM₁⟩ : ∃ x, x = (jBlkCommitAMProg Lq hL20 cs₁ tidA tidM C s₁ k before₁).res H v base := ⟨_, rfl⟩
  obtain ⟨rAM₂, hrAM₂⟩ : ∃ x, x = (jBlkCommitAMProg Lq hL20 cs₂ tidA tidM C s₂ k before₂).res H v base := ⟨_, rfl⟩
  have hAM : rAM₁.1.counter = rAM₂.1.counter ∧ rAM₁.1.key = JTrTag.stage.key ∧ rAM₂.1.key = JTrTag.stage.key ∧
      OracleWell jBlkFirstGeo.a rAM₁.2.1 v (base + 2) ∧ OracleWell jBlkFirstGeo.a rAM₂.2.1 v (base + 2) := by
    have ha : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (bf : WireRun.RunState Committed),
        ((jBlkCommitAMProg Lq hL20 cs tidA tidM C s k bf).res H v base).1.counter = bf.transcript.counter ∧
        ((jBlkCommitAMProg Lq hL20 cs tidA tidM C s k bf).res H v base).1.key = JTrTag.stage.key ∧
        OracleWell jBlkFirstGeo.a ((jBlkCommitAMProg Lq hL20 cs tidA tidM C s k bf).res H v base).2.1 v (base + 2) := by
      intro cs s bf
      unfold jBlkCommitAMProg
      rw [PProg.res_andThen H v _ _ 2 base (trAbsOpsFixedProg_ptLen Lq hL20 .stage bf.transcript _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v bf.transcript _ _ base]
      rw [PProg.res_andThen H v _ _ (treePtLen tidA) (base + 2) (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidA _ _ _ _)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + 2 + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _)]
      have hne : jStagePairs k.val (C.blockDigest k.val) ≠ [] := by simp [jStagePairs]
      dsimp only [PProg.res]
      refine ⟨by simp [hne], by simp [hne],
        commitTowerTreeFixedProg_res_well Lq hL20 cs tidA jBlkFirstGeo.a hdA jBlkFirstGeo.a.maskWords _ _ H v (base + 2)⟩
    have h1 := ha cs₁ s₁ before₁; rw [← hrAM₁] at h1
    have h2 := ha cs₂ s₂ before₂; rw [← hrAM₂] at h2
    exact ⟨h1.1.trans (hbefore.ctr.trans h2.1.symm), h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
  obtain ⟨rH₁, hrH₁⟩ : ∃ x, x = (jBlkDrawHProg Lq hL20 cs₁ tidH s₁ k rAM₁.2.1.root rAM₁.2.2.getRoot rAM₁.1).res H v bDrawH := ⟨_, rfl⟩
  obtain ⟨rH₂, hrH₂⟩ : ∃ x, x = (jBlkDrawHProg Lq hL20 cs₂ tidH s₂ k rAM₂.2.1.root rAM₂.2.2.getRoot rAM₂.1).res H v bDrawH := ⟨_, rfl⟩
  have hH : rH₁.1 = rH₂.1 ∧ rH₁.2.2.counter = rH₂.2.2.counter ∧
      rH₁.2.2.key = JTrTag.stage.key ∧ rH₂.2.2.key = JTrTag.stage.key ∧
      OracleWell jBlkFirstGeo.h rH₁.2.1 v (bDrawH + 7 + 3) ∧ OracleWell jBlkFirstGeo.h rH₂.2.1 v (bDrawH + 7 + 3) := by
    have hh : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (ar mr : Dig) (ts : Tr),
        ((jBlkDrawHProg Lq hL20 cs tidH s k ar mr ts).res H v bDrawH).1 =
          bgaOfList ((List.range 3).map fun j => challengeFp2Of (v (bDrawH + 7 + j))) ∧
        ((jBlkDrawHProg Lq hL20 cs tidH s k ar mr ts).res H v bDrawH).2.2.counter = ts.counter + UInt64.ofNat 3 ∧
        ((jBlkDrawHProg Lq hL20 cs tidH s k ar mr ts).res H v bDrawH).2.2.key = JTrTag.stage.key ∧
        OracleWell jBlkFirstGeo.h ((jBlkDrawHProg Lq hL20 cs tidH s k ar mr ts).res H v bDrawH).2.1 v (bDrawH + 7 + 3) := by
      intro cs s ar mr ts
      unfold jBlkDrawHProg
      rw [PProg.res_andThen H v _ _ 7 bDrawH (trAbsOpsFixedProg_ptLen Lq hL20 .stage ts _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v ts _ _ bDrawH]
      rw [PProg.res_andThen H v _ _ 3 (bDrawH + 7) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 _)]
      rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 3 _ (bDrawH + 7)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidH) (bDrawH + 7 + 3) (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidH _ _ _ _)]
      rw [PProg.res_andThen H v _ _ 6 (bDrawH + 7 + 3 + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v _ _ _ (bDrawH + 7 + 3 + treePtLen tidH)]
      have hne1 : jRootAPairs ar mr ≠ [] := by simp [jRootAPairs]
      have hne2 : ∀ r, jRootHPairs r ≠ [] := fun _ => by simp [jRootHPairs, srcPairs]
      have h3 : (3 : ℕ) ≠ 0 := by decide
      dsimp only [PProg.res]
      refine ⟨rfl, by simp [hne1, hne2, h3], by simp [hne1, hne2, h3],
        commitTowerTreeFixedProg_res_well Lq hL20 cs tidH jBlkFirstGeo.h hdH jBlkFirstGeo.uWords _ _ H v (bDrawH + 7 + 3)⟩
    have h1 := hh cs₁ s₁ rAM₁.2.1.root rAM₁.2.2.getRoot rAM₁.1; rw [← hrH₁] at h1
    have h2 := hh cs₂ s₂ rAM₂.2.1.root rAM₂.2.2.getRoot rAM₂.1; rw [← hrH₂] at h2
    exact ⟨h1.1.trans h2.1.symm, by rw [h1.2.1, h2.2.1, hAM.1], h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2⟩
  set bga := rH₁.1
  have hActEq :
      (active && decide (before₁.cursor = .block k ∧ before₁.root = some before₁.owner.sourceSeal.root) &&
        (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
        (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h bga)).isSome && !bad k bga) =
      (active && decide (before₂.cursor = .block k ∧ before₂.root = some before₂.owner.sourceSeal.root) &&
        (BlockSources.packSource BlockSources.shieldA (s₂.middle k).a).isSome &&
        (BlockSources.packSource BlockSources.shieldH ((s₂.middle k).h rH₂.1)).isSome && !bad k rH₂.1) := by
    rw [← hH.1, hs₁.blkPackA k, hs₂.blkPackA k, hs₁.blkPackH k bga, hs₂.blkPackH k bga, hbefore.cursor]
    simp only [hbefore.rootEqSeal]
  set blkAct := active && decide (before₁.cursor = .block k ∧ before₁.root = some before₁.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h bga)).isSome && !bad k bga
  set tM₁ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₁.2.2
  set tM₂ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₂.2.2
  obtain ⟨rB₁, hrB₁⟩ : ∃ x, x = (jBlkBodyProg Lq hL20 C s₁ k before₁ blkAct bga tM₁ rH₁.2.2).res H v bBody := ⟨_, rfl⟩
  obtain ⟨rB₂, hrB₂⟩ : ∃ x, x = (jBlkBodyProg Lq hL20 C s₂ k before₂ blkAct bga tM₂ rH₂.2.2).res H v bBody := ⟨_, rfl⟩
  rw [jBlkFixedProgGen_res_eq hL20 cs₁ tidA tidM tidH hdM C bad hStg s₁ k active before₁ ws₁ H v base rAM₁ hrAM₁ rH₁ hrH₁ blkAct rfl rB₁ hrB₁] at hout₁
  rw [jBlkFixedProgGen_res_eq hL20 cs₂ tidA tidM tidH hdM C bad hStg s₂ k active before₂ ws₂ H v base rAM₂ hrAM₂ rH₂ hrH₂ blkAct hActEq rB₂ (by rw [← hH.1]; exact hrB₂)] at hout₂
  have hBody : rB₁.2.2.counter = rB₂.2.2.counter ∧ rB₁.2.2.key = JTrTag.stage.key ∧ rB₂.2.2.key = JTrTag.stage.key ∧
      match rB₁.1, rB₂.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = 23 ∧ sps₂.length = 23 ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape (C.middle k) (0 + j), slotTerms (C.middle k) (0 + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape (C.middle k) (0 + j), slotTerms (C.middle k) (0 + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂' ∧
          ((cur₁'.acc.fs ++ cur₁'.acc.hostFs).length = (C.middle k).nFunctionals →
            MaskOpenShape (C.middle k).geom rB₁.2.1 (idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun j => v (bBody + 1258 + 1 + 1 + (2 * 23 + 2) + 1 + j))) ∧
            MaskOpenShape (C.middle k).geom rB₂.2.1 (idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun j => v (bBody + 1258 + 1 + 1 + (2 * 23 + 2) + 1 + j))))
      | _, _ => False := by
    have hinv₁ := algorithmsR_slot_invariants C s₁
    have hinv₂ := algorithmsR_slot_invariants C s₂
    obtain ⟨oSl₁, hoSl₁⟩ : ∃ x, x = (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) before₁.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 blkAct 0 ⟨[], {}, [], rH₁.2.2, before₁.owner.pairs, before₁.joint.census⟩).res H v bBody := ⟨_, rfl⟩
    obtain ⟨oSl₂, hoSl₂⟩ : ∃ x, x = (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) before₂.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 blkAct 0 ⟨[], {}, [], rH₂.2.2, before₂.owner.pairs, before₂.joint.census⟩).res H v bBody := ⟨_, rfl⟩
    have hcur0 : CursorShapeEq
        ⟨[], {}, [], rH₁.2.2, before₁.owner.pairs, before₁.joint.census⟩
        ⟨[], {}, [], rH₂.2.2, before₂.owner.pairs, before₂.joint.census⟩ :=
      ⟨rfl, accShapeEq_empty, hH.2.1, hH.2.2.1.trans hH.2.2.2.1.symm, hbefore.pairs, hbefore.census⟩
    have hdef : ∀ s hist dr,
        match (atLog (C.middle k) (C.middle k).endpointLogN).define s hist dr,
              (atLog (C.middle k) (C.middle k).endpointLogN).define s hist dr with
        | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False := by
      intro s hist dr
      cases (atLog (C.middle k) (C.middle k).endpointLogN).define s hist dr with
      | error _ => trivial
      | ok df => exact slotDefShapeEq_refl df
    have hSl := ownedSlotsFixedProg_res_shape hL20 (C.middle k) (C.middle k) (blockParamsShapeEq_refl _)
      (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k)
      before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 hdef (hinv₁.2.2.2.1 k) (hinv₂.2.2.2.1 k)
      (hinv₁.2.2.2.2.1 k) (hinv₂.2.2.2.2.1 k) (hinv₁.2.2.2.2.2.1 k) (hinv₂.2.2.2.2.2.1 k)
      H v 23 0 bBody blkAct hcur0
    dsimp only at hSl
    rw [← hoSl₁, ← hoSl₂] at hSl
    obtain ⟨cur1₁, hcur1₁⟩ : ∃ x : SlotCursor, x = match oSl₁.1 with
      | some (_, cur') => cur' | none => ⟨[], {}, [], oSl₁.2, before₁.owner.pairs, before₁.joint.census⟩ := ⟨_, rfl⟩
    obtain ⟨cur1₂, hcur1₂⟩ : ∃ x : SlotCursor, x = match oSl₂.1 with
      | some (_, cur') => cur' | none => ⟨[], {}, [], oSl₂.2, before₂.owner.pairs, before₂.joint.census⟩ := ⟨_, rfl⟩
    obtain ⟨rM₁, hrM₁⟩ : ∃ x, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (oSl₁.1.isSome && decide ((cur1₁.acc.fs ++ cur1₁.acc.hostFs).length = (C.middle k).nFunctionals))
      (s₁.middle k).mask 23 tM₁ (cur1₁.acc.fs ++ cur1₁.acc.hostFs) cur1₁.tr).res H v (bBody + 1258) := ⟨_, rfl⟩
    obtain ⟨rM₂, hrM₂⟩ : ∃ x, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (oSl₂.1.isSome && decide ((cur1₂.acc.fs ++ cur1₂.acc.hostFs).length = (C.middle k).nFunctionals))
      (s₂.middle k).mask 23 tM₂ (cur1₂.acc.fs ++ cur1₂.acc.hostFs) cur1₂.tr).res H v (bBody + 1258) := ⟨_, rfl⟩
    have hM1 := zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key shdP_U shdP_hbij (C.middle k).geom 23
      hGF.2.2.2.2.1 hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1
      (oSl₁.1.isSome && decide ((cur1₁.acc.fs ++ cur1₁.acc.hostFs).length = (C.middle k).nFunctionals)) (s₁.middle k).mask
      tM₁ (cur1₁.acc.fs ++ cur1₁.acc.hostFs) cur1₁.tr H v (bBody + 1258)
    have hM2 := zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key shdP_U shdP_hbij (C.middle k).geom 23
      hGF.2.2.2.2.1 hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1
      (oSl₂.1.isSome && decide ((cur1₂.acc.fs ++ cur1₂.acc.hostFs).length = (C.middle k).nFunctionals)) (s₂.middle k).mask
      tM₂ (cur1₂.acc.fs ++ cur1₂.acc.hostFs) cur1₂.tr H v (bBody + 1258)
    dsimp only at hM1 hM2
    rw [← hrM₁] at hM1
    rw [← hrM₂] at hM2
    have hB1Eq := jBlkBodyProg_res_eq hL20 C hStg s₁ k before₁ blkAct bga tM₁ rH₁.2.2 H v bBody oSl₁ hoSl₁ cur1₁ hcur1₁ rM₁ hrM₁
    have hB2Eq := jBlkBodyProg_res_eq hL20 C hStg s₂ k before₂ blkAct bga tM₂ rH₂.2.2 H v bBody oSl₂ hoSl₂ cur1₂ hcur1₂ rM₂ hrM₂
    rw [hrB₁, hrB₂, hB1Eq, hB2Eq]
    dsimp only
    have hcur1Ctr : cur1₁.tr.counter = cur1₂.tr.counter := by
      have hs := hSl.2.2
      rw [hcur1₁, hcur1₂]
      cases h1 : oSl₁.1 <;> cases h2 : oSl₂.1
      · exact hSl.1
      · rw [h1, h2] at hs; exact False.elim hs
      · rw [h1, h2] at hs; exact False.elim hs
      · rw [h1, h2] at hs; exact hs.2.2.2.2.ctr
    refine ⟨by rw [hM1.1, hM2.1, hcur1Ctr], hM1.2.1, hM2.2.1, ?_⟩
    have hs := hSl.2.2
    cases h1 : oSl₁.1 <;> cases h2 : oSl₂.1
    · trivial
    · rw [h1, h2] at hs; exact False.elim hs
    · rw [h1, h2] at hs; exact False.elim hs
    · rename_i p1 p2
      obtain ⟨sps₁, cur₁'⟩ := p1
      obtain ⟨sps₂, cur₂'⟩ := p2
      rw [h1, h2] at hs
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, fun hfs => ?_⟩
      have hfs2 : (cur₂'.acc.fs ++ cur₂'.acc.hostFs).length = (C.middle k).nFunctionals := by
        simpa only [List.length_append, ← hs.2.2.2.2.acc.fs, ← hs.2.2.2.2.acc.hostFs] using hfs
      rw [h1] at hcur1₁; dsimp only at hcur1₁
      rw [h2] at hcur1₂; dsimp only at hcur1₂
      exact ⟨hM1.2.2.2 (by rw [h1, hcur1₁]; simp [hfs]), hM2.2.2.2 (by rw [h2, hcur1₂]; simp [hfs2])⟩
  obtain ⟨src₁, hsrc₁⟩ : ∃ x : ZK60.B6b.TowerExec.BlockSrc, x = match rB₁.1 with
    | none => ⟨[], [], false⟩
    | some (_, cur') =>
      match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
          (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
      | .ok (src0, _, _) => src0 | .error _ => ⟨[], [], false⟩ := ⟨_, rfl⟩
  obtain ⟨src₂, hsrc₂⟩ : ∃ x : ZK60.B6b.TowerExec.BlockSrc, x = match rB₂.1 with
    | none => ⟨[], [], false⟩
    | some (_, cur') =>
      match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
          (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
      | .ok (src0, _, _) => src0 | .error _ => ⟨[], [], false⟩ := ⟨_, rfl⟩
  obtain ⟨rTow₁, hrTow₁⟩ : ∃ x, x = (blockTowerFixedProgGen Lq hL20 cs₁ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    ⟨blkSrcA (s₁.middle k), rAM₁.2.1⟩ ⟨blkSrcH (s₁.middle k) bga, rH₁.2.1⟩ src₁ rB₁.2.2 (s₁.middle k).tower).res H v bEnd := ⟨_, rfl⟩
  obtain ⟨rTow₂, hrTow₂⟩ : ∃ x, x = (blockTowerFixedProgGen Lq hL20 cs₂ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    ⟨blkSrcA (s₂.middle k), rAM₂.2.1⟩ ⟨blkSrcH (s₂.middle k) bga, rH₂.2.1⟩ src₂ rB₂.2.2 (s₂.middle k).tower).res H v bEnd := ⟨_, rfl⟩
  have hTow1 := blockTowerFixedProgGen_res_shape hL20 cs₁ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    rfl rfl rfl rfl
    ⟨blkSrcA (s₁.middle k), rAM₁.2.1⟩ ⟨blkSrcH (s₁.middle k) bga, rH₁.2.1⟩ (base + 2) (bDrawH + 7 + 3)
    (hs₁.blkSrcAOk k) (hs₁.blkSrcHOk k bga) src₁ rB₁.2.2 (s₁.middle k).tower (hs₁.blkCoinsOk k) H v bEnd hAM.2.2.2.1 hH.2.2.2.2.1
  have hTow2 := blockTowerFixedProgGen_res_shape hL20 cs₂ (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    rfl rfl rfl rfl
    ⟨blkSrcA (s₂.middle k), rAM₂.2.1⟩ ⟨blkSrcH (s₂.middle k) bga, rH₂.2.1⟩ (base + 2) (bDrawH + 7 + 3)
    (hs₂.blkSrcAOk k) (hs₂.blkSrcHOk k bga) src₂ rB₂.2.2 (s₂.middle k).tower (hs₂.blkCoinsOk k) H v bEnd hAM.2.2.2.2 hH.2.2.2.2.2
  dsimp only at hTow1 hTow2
  rw [← hrTow₁] at hTow1
  rw [← hrTow₂] at hTow2
  obtain ⟨et₁, het₁⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₁.2).res H v (bEnd + blkTowerLen k) := ⟨_, rfl⟩
  obtain ⟨et₂, het₂⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₂.2).res H v (bEnd + blkTowerLen k) := ⟨_, rfl⟩
  rw [jBlkEndProg_res_eq hL20 cs₁ C s₁ k blkAct before₁ ws₁ ⟨blkSrcA (s₁.middle k), rAM₁.2.1⟩ ⟨blkSrcH (s₁.middle k) bga, rH₁.2.1⟩
    rAM₁.2.2.getRoot rB₁.1 rB₁.2.1 rB₁.2.2 H v bEnd src₁ hsrc₁ rTow₁ hrTow₁ et₁ het₁] at hout₁
  rw [jBlkEndProg_res_eq hL20 cs₂ C s₂ k blkAct before₂ ws₂ ⟨blkSrcA (s₂.middle k), rAM₂.2.1⟩ ⟨blkSrcH (s₂.middle k) rH₂.1, rH₂.2.1⟩
    rAM₂.2.2.getRoot rB₂.1 rB₂.2.1 rB₂.2.2 H v bEnd src₂ hsrc₂ rTow₂ (by rw [← hH.1]; exact hrTow₂) et₂ het₂] at hout₂
  rw [hout₁, hout₂]
  exact jBlkAssemble_shape_indep C k hGF blkAct hbefore ws₁ ws₂ et₁ et₂
    rAM₁.2.1.root rAM₂.2.1.root rH₁.2.1.root rH₂.2.1.root rAM₁.2.2.getRoot rAM₂.2.2.getRoot
    rB₁.1 rB₂.1 rB₁.2.1 rB₂.2.1 rTow₁.1 rTow₂.1 rTow₁.2 rTow₂.2 _
    (by have h := hBody.2.2.2; cases h1 : rB₁.1 <;> cases h2 : rB₂.1 <;> simp [h1, h2] at h ⊢)
    (by intro s1 c1 s2 c2 h1 h2; have h := hBody.2.2.2; rw [h1, h2] at h; exact h)
    (hTow1.1.trans hTow2.1.symm)
    (by rw [hTow1.2.2.1, hTow2.2.2.1, hBody.1]) hTow1.2.2.2 hTow2.2.2.2

/-- Interior block `k : Fin 26` `.res` shape-independence across any two admissible samples/coins. -/
private theorem jBlkFixedProg_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (k : Fin blocks) (hGF : BlkGeomFacts (C.middle k))
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active before₁ ws₁).res H v base
    let r₂ := (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active before₂ ws₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
  have hdA : jBlkFirstGeo.a.codeLog = jTreeDepth (.inr (.blkA k)) := by
    show jBlkFirstGeo.a.codeLog = 21; decide
  have hdM : jTreeDepth tidM = 12 := rfl
  have hdH : jBlkFirstGeo.h.codeLog = jTreeDepth (.inr (.blkH k)) := by
    show jBlkFirstGeo.h.codeLog = 21; decide
  have heq₁ : jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active before₁ ws₁ =
      jBlkFixedProgGen Lq hL20 cs₁ (.inr (.blkA k)) tidM (.inr (.blkH k)) hdM C bad s₁ k active before₁ ws₁ := rfl
  have heq₂ : jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active before₂ ws₂ =
      jBlkFixedProgGen Lq hL20 cs₂ (.inr (.blkA k)) tidM (.inr (.blkH k)) hdM C bad s₂ k active before₂ ws₂ := rfl
  have h := jBlkFixedProgGen_res_shape_indep_C hL20
    (.inr (.blkA k)) tidM (.inr (.blkH k)) hdA hdM hdH
    C bad hStg k hGF cs₁ cs₂ hs₁ hs₂ active hbefore ws₁ ws₂ H v base
  dsimp only at h ⊢
  rw [heq₁, heq₂]
  exact h

theorem jBlkFixedProg_res_shape_indep {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (v₁ v₂ : ℕ) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (k : Fin blocks) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let C₁ := shieldConfigR lrV2 (dInstStatic cfg v₁)
    let C₂ := shieldConfigR lrV2 (dInstStatic cfg v₂)
    let bad := shieldBad (dInstStatic cfg v₁)
    let r₁ := (jBlkFixedProg Lq hL20 cs₁ C₁ bad s₁ k active before₁ ws₁).res H v base
    let r₂ := (jBlkFixedProg Lq hL20 cs₂ C₂ bad s₂ k active before₂ ws₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂,
      r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  intro C₁ C₂ bad
  dsimp only
  have hCfgEq := shieldConfigR_verdict_eq (dInstStatic cfg v₁) (dInstStatic cfg v₂)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [jBlkFixedProg_congr hL20 cs₂ C₂ C₁ hCfgEq.2.2.1 hCfgEq.2.2.2 bad s₂ k active before₂ ws₂]
  exact jBlkFixedProg_res_shape_indep_C hL20 C₁ bad
    (shieldConfigR_blk_stgSame (dInstStatic cfg v₁)) k
    (blkGeom_facts (dInstStatic cfg v₁) k)
    cs₁ cs₂ hs₁ hs₂ active hbefore ws₁ ws₂ H v base

private def jBlkChainStepProg {Lq : ℕ}
    (p : PProg (QB Lq) Dig JStageOut)
    (q : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (before : WireRun.RunState Committed) (prevTag : Dig) : PProg (QB Lq) Dig JBlkChainOut :=
  p.andThen fun r =>
    match r.1 with
    | none => (q false { before with transcript := r.2 } prevTag).andThen fun rest => .ret (none, rest.2)
    | some (st', f, endTag') => (q true st' endTag').andThen fun rest => .ret (jBlkChainCons f rest)

private theorem jBlkChainStep_res_shape_indep {Lq : ℕ}
    {p₁ p₂ : PProg (QB Lq) Dig JStageOut}
    {q₁ q₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut}
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ : Dig) (H : QB Lq → Dig) (v : ℕ → Dig) (base nStep nRest : ℕ)
    (hp₁ : p₁.PtLen nStep) (hp₂ : p₂.PtLen nStep)
    (h1 : let r₁ := p₁.res H v base; let r₂ := p₂.res H v base
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
      r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' f₁ e₁ st₂' f₂ e₂, r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal)
    (hqPt₁ : ∀ a st ws, (q₁ a st ws).PtLen nRest) (hqPt₂ : ∀ a st ws, (q₂ a st ws).PtLen nRest)
    (hqRes : ∀ a (bf₁ bf₂ : WireRun.RunState Committed), RunStateShapeEq bf₁ bf₂ → ∀ w₁ w₂,
      let t₁ := (q₁ a bf₁ w₁).res H v (base + nStep)
      let t₂ := (q₂ a bf₂ w₂).res H v (base + nStep)
      t₁.2.counter = t₂.2.counter ∧ t₁.2.key = t₂.2.key ∧ t₁.1.isSome = t₂.1.isSome ∧
      ∀ st₁' fs₁ e₁ st₂' fs₂ e₂, t₁.1 = some (st₁', fs₁, e₁) → t₂.1 = some (st₂', fs₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = bf₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = bf₂.owner.sourceSeal) :
    let r₁ := (jBlkChainStepProg p₁ q₁ before₁ ws₁).res H v base
    let r₂ := (jBlkChainStepProg p₂ q₂ before₂ ws₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧ r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' fs₁ e₁ st₂' fs₂ e₂, r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  dsimp only [jBlkChainStepProg]
  rw [PProg.res_andThen H v p₁ _ nStep base hp₁, PProg.res_andThen H v p₂ _ nStep base hp₂]
  dsimp only at h1 ⊢
  generalize hr1₁ : p₁.res H v base = r1₁ at h1 ⊢
  generalize hr1₂ : p₂.res H v base = r1₂ at h1 ⊢
  cases h1₁ : r1₁.1 with
  | none =>
    cases h1₂ : r1₂.1 with
    | some _ => have hne := h1.2.2.2.1; rw [h1₁, h1₂] at hne; cases hne
    | none =>
      dsimp only
      rw [PProg.res_andThen H v _ _ nRest (base + nStep) (hqPt₁ false _ ws₁),
          PProg.res_andThen H v _ _ nRest (base + nStep) (hqPt₂ false _ ws₂)]
      dsimp only [PProg.res]
      have hbf' : RunStateShapeEq { before₁ with transcript := r1₁.2 } { before₂ with transcript := r1₂.2 } :=
        ⟨hbefore.cursor, h1.1, h1.2.1.trans h1.2.2.1.symm, hbefore.rootIsSome, hbefore.rootEqSeal,
          hbefore.nextPair, hbefore.census, hbefore.pairs, hbefore.msgLen, hbefore.pairLen⟩
      have ih := hqRes false _ _ hbf' ws₁ ws₂
      exact ⟨ih.1, ih.2.1, rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
  | some p1 =>
    cases h1₂ : r1₂.1 with
    | none => have hne := h1.2.2.2.1; rw [h1₁, h1₂] at hne; cases hne
    | some p2 =>
      obtain ⟨st₁', f₁, e₁⟩ := p1
      obtain ⟨st₂', f₂, e₂⟩ := p2
      obtain ⟨hst', hss₁, hss₂⟩ := h1.2.2.2.2 st₁' f₁ e₁ st₂' f₂ e₂ h1₁ h1₂
      dsimp only
      rw [PProg.res_andThen H v _ _ nRest (base + nStep) (hqPt₁ true st₁' e₁),
          PProg.res_andThen H v _ _ nRest (base + nStep) (hqPt₂ true st₂' e₂)]
      dsimp only [PProg.res]
      have ih := hqRes true st₁' st₂' hst' e₁ e₂
      dsimp only at ih
      generalize hrest₁ : (q₁ true st₁' e₁).res H v (base + nStep) = rest₁ at ih ⊢
      generalize hrest₂ : (q₂ true st₂' e₂).res H v (base + nStep) = rest₂ at ih ⊢
      have hcsSnd : ∀ (f : Frame) (r : JBlkChainOut), (jBlkChainCons f r).2 = r.2 := fun _ r => by
        unfold jBlkChainCons; cases r.1 <;> rfl
      refine ⟨by rw [hcsSnd, hcsSnd]; exact ih.1, by rw [hcsSnd, hcsSnd]; exact ih.2.1, ?_⟩
      unfold jBlkChainCons
      cases hr1 : rest₁.1 <;> cases hr2 : rest₂.1
      · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
      · have hne := ih.2.2.1; rw [hr1, hr2] at hne; cases hne
      · have hne := ih.2.2.1; rw [hr1, hr2] at hne; cases hne
      · rename_i q1' q2'
        obtain ⟨st₁'', fs₁'', e₁''⟩ := q1'
        obtain ⟨st₂'', fs₂'', e₂''⟩ := q2'
        obtain ⟨hst'', hss₁'', hss₂''⟩ := ih.2.2.2 st₁'' fs₁'' e₁'' st₂'' fs₂'' e₂'' hr1 hr2
        refine ⟨rfl, fun a₁ b₁ c₁ a₂ b₂ c₂ h1' h2' => ?_⟩
        cases h1'; cases h2'
        exact ⟨hst'', hss₁''.trans hss₁, hss₂''.trans hss₂⟩

private theorem jBlkChainFixedProg_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (hGF : ∀ j : Fin blocks, BlkGeomFacts (C.middle j))
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
      {before₁ before₂ : WireRun.RunState Committed} (_ : RunStateShapeEq before₁ before₂)
      (ws₁ ws₂ : Dig) (base : ℕ),
      let r₁ := (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start count hbound active before₁ ws₁).res H v base
      let r₂ := (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start count hbound active before₂ ws₂).res H v base
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
      r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' fs₁ e₁ st₂' fs₂ e₂,
        r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal
  | 0, start, hbound, active, before₁, before₂, hbefore, ws₁, ws₂, base => by
    dsimp only [jBlkChainFixedProg, PProg.res]
    cases active with
    | false => exact ⟨hbefore.ctr, hbefore.key, rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
    | true =>
      refine ⟨hbefore.ctr, hbefore.key, rfl, fun st₁' fs₁ e₁ st₂' fs₂ e₂ h1 h2 => ?_⟩
      cases h1; cases h2
      exact ⟨hbefore, rfl, rfl⟩
  | m + 1, start, hbound, active, before₁, before₂, hbefore, ws₁, ws₂, base => by
    let k : Fin blocks := ⟨start, by omega⟩
    let hbound' : (start + 1) + m ≤ blocks := by omega
    have heq₁ : jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start (m + 1) hbound active before₁ ws₁ =
        jBlkChainStepProg
          (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active before₁ ws₁)
          (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ (start + 1) m hbound')
          before₁ ws₁ := rfl
    have heq₂ : jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start (m + 1) hbound active before₂ ws₂ =
        jBlkChainStepProg
          (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active before₂ ws₂)
          (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ (start + 1) m hbound')
          before₂ ws₂ := rfl
    have hstep := jBlkChainStep_res_shape_indep hbefore ws₁ ws₂ H v base jBlkLen (jBlkLen * m)
      (jBlkFixedProg_ptLen Lq hL20 cs₁ C hStg bad s₁ k active before₁ ws₁)
      (jBlkFixedProg_ptLen Lq hL20 cs₂ C hStg bad s₂ k active before₂ ws₂)
      (jBlkFixedProg_res_shape_indep_C hL20 C bad hStg k (hGF k)
        cs₁ cs₂ hs₁ hs₂ active hbefore ws₁ ws₂ H v base)
      (fun a st ws => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hStg bad s₁ (start + 1) m hbound' a st ws).1)
      (fun a st ws => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C hStg bad s₂ (start + 1) m hbound' a st ws).1)
      (fun a bf₁ bf₂ hbf w₁ w₂ =>
        jBlkChainFixedProg_res_shape_indep_C hL20 C bad hStg hGF cs₁ cs₂ hs₁ hs₂ H v m (start + 1) hbound' a hbf w₁ w₂ (base + jBlkLen))
    dsimp only at hstep ⊢
    rw [heq₁, heq₂]
    exact hstep

/-- Inductive `count`-block chain `.res` shape-independence (never unrolls `blocks = 26`). -/
theorem jBlkChainFixedProg_res_shape_indep {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (v₁ v₂ : ℕ) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (H : QB Lq → Dig) (v : ℕ → Dig)
    (count start : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ : Dig) (base : ℕ) :
    let C₁ := shieldConfigR lrV2 (dInstStatic cfg v₁)
    let C₂ := shieldConfigR lrV2 (dInstStatic cfg v₂)
    let bad := shieldBad (dInstStatic cfg v₁)
    let r₁ := (jBlkChainFixedProg Lq hL20 cs₁ C₁ bad s₁ start count hbound active before₁ ws₁).res H v base
    let r₂ := (jBlkChainFixedProg Lq hL20 cs₂ C₂ bad s₂ start count hbound active before₂ ws₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' fs₁ e₁ st₂' fs₂ e₂,
      r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := by
  intro C₁ C₂ bad
  dsimp only
  have hCfgEq := shieldConfigR_verdict_eq (dInstStatic cfg v₁) (dInstStatic cfg v₂)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [jBlkChainFixedProg_congr hL20 cs₂ C₂ C₁ hCfgEq.2.2.1 hCfgEq.2.2.2 bad s₂ count start hbound active before₂ ws₂]
  exact jBlkChainFixedProg_res_shape_indep_C hL20 C₁ bad
    (shieldConfigR_blk_stgSame (dInstStatic cfg v₁))
    (blkGeom_facts (dInstStatic cfg v₁))
    cs₁ cs₂ hs₁ hs₂ H v count start hbound active hbefore ws₁ ws₂ base

private theorem jOutcFixedProgGen_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (rAM : MerkleLevels (jTreeDepth tidA) × MerkleLevels (jTreeDepth tidM) × List Fp2 × Tr)
    (hrAM : rAM = (jOutcHeadProg Lq hL20 cs tidA tidM C s before).res H v base)
    (rSl : MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : rSl = (jOutcSlotsProg Lq hL20 cs tidH C s before
      (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) && !outcAlphaBad rAM.2.2.1)
      rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H v (base + jOutcHeadLen tidA tidM)) :
    (jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s active before ws).res H v base =
      (jOutcOpenEndProg Lq hL20 cs C s before
        (cast (congrArg MerkleLevels hdA) rAM.1)
        (cast (congrArg MerkleLevels hdH) rSl.1)
        (cast (congrArg MerkleLevels hdM) rAM.2.1)
        ws rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2).res H v (base + jOutcHeadLen tidA tidM + jOutcSlotsLen tidH) := by
  unfold jOutcFixedProgGen
  rw [res_andThen_of H v (jOutcHeadProg_ptLen Lq hL20 cs tidA tidM C s before) hrAM.symm]
  rw [res_andThen_of H v (jOutcSlotsProg_ptLen Lq hL20 cs tidH C hStg s before _ _ _ _ _) hrSl.symm]

private theorem jOutcOpenEndProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (ws : Dig) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (bOpen : ℕ)
    (cur1 : SlotCursor)
    (hcur1 : cur1 = match rSl with | some (_, cur') => cur' | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl })
    (claims : List SiteJ)
    (hclaims : claims = (match finishCensusProjection ⟨cur1.pairs.next, cur1.census⟩ with | some c => WideExec.projectWide c | none => none).getD [])
    (rMAH : Option OwnedEndpoints.Opened × Tr)
    (hrMAH : rMAH = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
      treeM treeA treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.isSome cur1).res H v bOpen)
    (rTow : List UInt8 × Tr)
    (hrTow : rTow = (jointTowerFixedProg Lq hL20 cs before.owner.sourceSeal.source claims rMAH.2 s.joint.switch).res H v (bOpen + 389))
    (endTag : Dig)
    (hendTag : endTag = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).res H v (bOpen + 389 + jointTowerLen)) :
    (jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM ws ch head rSl trSl).res H v bOpen =
      jOutcAssemble C before ws endTag head rSl rMAH.1 rTow.1 rTow.2 := by
  cases rSl with
  | none =>
    dsimp only at hcur1
    subst hcur1
    cases hfc : finishCensusProjection ⟨(slotStart head before.owner.pairs before.joint.census).pairs.next,
        (slotStart head before.owner.pairs before.joint.census).census⟩ with
    | none =>
      rw [hfc] at hclaims; dsimp only at hclaims; subst hclaims
      unfold jOutcOpenEndProg; dsimp only at hrMAH hrTow ⊢; rw [hfc]; dsimp only
      rw [res_andThen_of H v (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
      rw [res_andThen_of H v (jointTowerFixedProg_ptLen_resIndepH hL20 cs _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl
    | some c =>
      rw [hfc] at hclaims; dsimp only at hclaims; subst hclaims
      unfold jOutcOpenEndProg; dsimp only at hrMAH hrTow ⊢; rw [hfc]; dsimp only
      rw [res_andThen_of H v (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
      rw [res_andThen_of H v (jointTowerFixedProg_ptLen_resIndepH hL20 cs _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl
  | some p =>
    obtain ⟨sps, cur'⟩ := p
    dsimp only at hcur1
    subst hcur1
    cases hfc : finishCensusProjection ⟨cur1.pairs.next, cur1.census⟩ with
    | none =>
      rw [hfc] at hclaims; dsimp only at hclaims; subst hclaims
      unfold jOutcOpenEndProg; dsimp only at hrMAH hrTow ⊢; rw [hfc]; dsimp only
      rw [res_andThen_of H v (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
      rw [res_andThen_of H v (jointTowerFixedProg_ptLen_resIndepH hL20 cs _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl
    | some c =>
      rw [hfc] at hclaims; dsimp only at hclaims; subst hclaims
      unfold jOutcOpenEndProg; dsimp only at hrMAH hrTow ⊢; rw [hfc]; dsimp only
      rw [res_andThen_of H v (openMAH_outc_len ▸ openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5 _ _ _ _ _ _ _ _ _ _ _ _ _) hrMAH.symm]
      rw [res_andThen_of H v (jointTowerFixedProg_ptLen_resIndepH hL20 cs _ _ _ _).1 hrTow.symm]
      rw [res_andThen_of H v (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _) hendTag.symm]
      rfl

private theorem jOutcAssemble_shape_indep (C₁ C₂ : NativeConfig)
    (hGF : OutStageGeomFacts C₁.output) (hOutBp : OutcBpShapeEq C₁.output C₂.output)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (ws₁ ws₂ et₁ et₂ : Dig) (hd₁ hd₂ : EndpointSlotHead)
    (rSl₁ rSl₂ : Option (List SlotProof × SlotCursor))
    (rM₁ rM₂ : Option OwnedEndpoints.Opened)
    (tb₁ tb₂ : List UInt8) (trE₁ trE₂ : Tr) (posM posA posH : List ℕ)
    (hSlEq : rSl₁.isSome = rSl₂.isSome)
    (hSlSome : ∀ sps₁ cur₁' sps₂ cur₂', rSl₁ = some (sps₁, cur₁') → rSl₂ = some (sps₂, cur₂') →
      sps₁.length = 8 ∧ sps₂.length = 8 ∧
      (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape C₁.output.bp (0 + j), slotTerms C₁.output.bp (0 + j)) sps₁[j]) ∧
      (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape C₂.output.bp (0 + j), slotTerms C₂.output.bp (0 + j)) sps₂[j]) ∧
      CursorShapeEq cur₁' cur₂')
    (hMAHEq : rM₁.isSome = rM₂.isSome)
    (hMAHSome : ∀ o₁ o₂, rM₁ = some o₁ → rM₂ = some o₂ →
      MaskOpenShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g o₁.maskProof posM ∧
      MaskOpenShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g o₂.maskProof posM ∧
      OpenZkShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g.blk 16 76 o₁.aProof posA ∧
      OpenZkShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g.blk 16 76 o₂.aProof posA ∧
      OpenZkShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g.blk 5 38 o₁.hProof posH ∧
      OpenZkShape (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g.blk 5 38 o₂.hProof posH ∧
      o₁.afterH.counter = o₂.afterH.counter ∧ o₁.afterH.key = JTrTag.stage.key ∧ o₂.afterH.key = JTrTag.stage.key)
    (htb : tb₁.length = tb₂.length) :
    (jOutcAssemble C₁ before₁ ws₁ et₁ hd₁ rSl₁ rM₁ tb₁ trE₁).1.isSome =
      (jOutcAssemble C₂ before₂ ws₂ et₂ hd₂ rSl₂ rM₂ tb₂ trE₂).1.isSome := by
  set gOut := jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk
  have hgOutEq : jOutStageGeom C₂.output.pub C₂.output.geo.bLogN C₂.output.blk = gOut := hOutBp.geom.symm
  unfold jOutcAssemble
  cases hr1 : rSl₁ <;> cases hr2 : rSl₂
  · rfl
  · simp [hr1, hr2] at hSlEq
  · simp [hr1, hr2] at hSlEq
  · rename_i p1 p2
    obtain ⟨sps₁, cur₁'⟩ := p1
    obtain ⟨sps₂, cur₂'⟩ := p2
    have hSl := hSlSome sps₁ cur₁' sps₂ cur₂' hr1 hr2
    cases hm1 : rM₁ <;> cases hm2 : rM₂
    · rfl
    · simp [hm1, hm2] at hMAHEq
    · simp [hm1, hm2] at hMAHEq
    · rename_i o1 o2
      have hMAH := hMAHSome o1 o2 hm1 hm2
      dsimp only
      have hcondEq :
          (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root ∧ cur₁'.acc.claims.inp.isEmpty = true) ↔
          (before₂.cursor = .outC ∧ before₂.root = some before₂.owner.sourceSeal.root ∧ cur₂'.acc.claims.inp.isEmpty = true) := by
        rw [hbefore.cursor, hbefore.rootEqSeal, zclaimShapeEq_isEmpty hSl.2.2.2.2.acc.claims.inp]
      simp only [hcondEq]
      split_ifs with hcnd
      · have hbpF := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hbp2S : C₂.output.bp.geom.slots = gOut.g.slots := hOutBp.bp.slots.symm.trans hbpF.1
        have hbp2T : C₂.output.bp.geom.terms = gOut.g.terms := hOutBp.bp.terms.symm.trans hbpF.2.1
        have hval1 := validateStageWireShape_of_shapes gOut ⟨none, o1.core hd₁ sps₁, []⟩
          hGF.2.2.1 (by rw [hGF.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.1]) (hSl.1.trans hbpF.2.2.symm)
          (slotProofShape_zip_of_idx hbpF.1 hbpF.2.1 hGF.2.2.1 (hSl.1.trans hbpF.2.2.symm) hSl.2.2.1)
          rfl hMAH.1
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.1)
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.1)
          (by rw [hGF.2.2.2.2.1]; exact .nil)
        have hval2 := validateStageWireShape_of_shapes gOut ⟨none, o2.core hd₂ sps₂, []⟩
          hGF.2.2.1 (by rw [hGF.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.1]) (hSl.2.1.trans hbpF.2.2.symm)
          (slotProofShape_zip_of_idx hbp2S hbp2T hGF.2.2.1 (hSl.2.1.trans hbpF.2.2.symm) hSl.2.2.2.1)
          rfl hMAH.2.1
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.1)
          (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.2.1)
          (by rw [hGF.2.2.2.2.1]; exact .nil)
        rw [hgOutEq, hval1, hval2]
        dsimp only
        have hfin := finishCensusProjection_shapeEq (p₁ := ⟨cur₁'.pairs.next, cur₁'.census⟩)
          (p₂ := ⟨cur₂'.pairs.next, cur₂'.census⟩) hSl.2.2.2.2.pairs.1 hSl.2.2.2.2.census
        cases hf1 : finishCensusProjection ⟨cur₁'.pairs.next, cur₁'.census⟩ with
        | none =>
          cases hf2 : finishCensusProjection ⟨cur₂'.pairs.next, cur₂'.census⟩ with
          | none => rfl
          | some _ => simp [hf1, hf2] at hfin
        | some fc1 =>
          cases hf2 : finishCensusProjection ⟨cur₂'.pairs.next, cur₂'.census⟩ with
          | none => simp [hf1, hf2] at hfin
          | some fc2 =>
            dsimp only
            have hpw := projectWide_shapeEq (hfin.2 fc1 fc2 hf1 hf2)
            cases hw1 : WideExec.projectWide fc1 with
            | none =>
              cases hw2 : WideExec.projectWide fc2 with
              | none => rfl
              | some _ => simp [hw1, hw2] at hpw
            | some _ =>
              cases hw2 : WideExec.projectWide fc2 with
              | none => simp [hw1, hw2] at hpw
              | some _ =>
                dsimp only
                obtain ⟨e0, he0⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                obtain ⟨e1, he1⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                obtain ⟨e2, he2⟩ := hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hEncOk := encodeJOutPure_isOk_eq gOut shield3bOutJointGeo
                  hGF.1 hGF.2.1 hGF.2.2.1 hGF.2.2.2.1 hGF.2.2.2.2.1
                  (by rw [hGF.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.1])
                  (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
                  e0 e1 e2 he0 he1 he2
                  before₁.binding before₂.binding ws₁ ws₂ et₁ et₂
                  (seg₁ := ⟨none, o1.core hd₁ sps₁, []⟩)
                  (seg₂ := ⟨none, o2.core hd₂ sps₂, []⟩)
                  rfl rfl rfl rfl (hSl.1.trans hbpF.2.2.symm) (hSl.2.1.trans hbpF.2.2.symm)
                  (slotProofShape_zip_of_idx hbpF.1 hbpF.2.1 hGF.2.2.1 (hSl.1.trans hbpF.2.2.symm) hSl.2.2.1)
                  (slotProofShape_zip_of_idx hbp2S hbp2T hGF.2.2.1 (hSl.2.1.trans hbpF.2.2.symm) hSl.2.2.2.1)
                  hMAH.1 hMAH.2.1
                  (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.1)
                  (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.1)
                  (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.1)
                  (by rw [hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMAH.2.2.2.2.2.1)
                  htb
                cases he1' : encodeJOutPure gOut shield3bOutJointGeo ⟨none, o1.core hd₁ sps₁, []⟩ tb₁ before₁.binding ws₁ et₁ with
                | error _ =>
                  cases he2' : encodeJOutPure gOut shield3bOutJointGeo ⟨none, o2.core hd₂ sps₂, []⟩ tb₂ before₂.binding ws₂ et₂ with
                  | error _ => rfl
                  | ok _ => rw [he1', he2'] at hEncOk; cases hEncOk
                | ok _ =>
                  cases he2' : encodeJOutPure gOut shield3bOutJointGeo ⟨none, o2.core hd₂ sps₂, []⟩ tb₂ before₂.binding ws₂ et₂ with
                  | error _ => rw [he1', he2'] at hEncOk; cases hEncOk
                  | ok _ => rfl
      · rfl

private theorem jOutcFixedProgGen_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C₁ C₂ : NativeConfig)
    (hStg₁ : StgSame C₁.output.bp cCfg.output.bp)
    (hStg₂ : StgSame C₂.output.bp cCfg.output.bp)
    (hGF : OutStageGeomFacts C₁.output)
    (hOutBp : OutcBpShapeEq C₁.output C₂.output)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (active : Bool) {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (bSrc : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig)
    (hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source)
    (hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source)
    (hOd₁ : OracleWell shield3bOutJointGeo.src before₁.owner.sourceSeal.source.oracle v bSrc)
    (hOd₂ : OracleWell shield3bOutJointGeo.src before₂.owner.sourceSeal.source.oracle v bSrc)
    (ws₁ ws₂ : Dig) (base : ℕ) :
    let r₁ := (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C₁ s₁ active before₁ ws₁).res H v base
    let r₂ := (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C₂ s₂ active before₂ ws₂).res H v base
    r₁.1.isSome = r₂.1.isSome := by
  suffices ∀ out₁ out₂ : JStageOut,
      out₁ = (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C₁ s₁ active before₁ ws₁).res H v base →
      out₂ = (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C₂ s₂ active before₂ ws₂).res H v base →
      out₁.1.isSome = out₂.1.isSome by
    exact this _ _ rfl rfl
  intro out₁ out₂ hout₁ hout₂
  set bSl := base + jOutcHeadLen tidA tidM
  set bOpen := bSl + jOutcSlotsLen tidH
  obtain ⟨rAM₁, hrAM₁⟩ : ∃ x, x = (jOutcHeadProg Lq hL20 cs₁ tidA tidM C₁ s₁ before₁).res H v base := ⟨_, rfl⟩
  obtain ⟨rAM₂, hrAM₂⟩ : ∃ x, x = (jOutcHeadProg Lq hL20 cs₂ tidA tidM C₂ s₂ before₂).res H v base := ⟨_, rfl⟩
  have hAM : rAM₁.2.2.1 = rAM₂.2.2.1 ∧ rAM₁.2.2.2.counter = rAM₂.2.2.2.counter ∧
      rAM₁.2.2.2.key = JTrTag.stage.key ∧ rAM₂.2.2.2.key = JTrTag.stage.key := by
    have ha : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (s : NativeSample) (bf : WireRun.RunState Committed),
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.1 =
          (List.range 2).map (fun j => challengeFp2Of (v (base + treePtLen tidA + treePtLen tidM + 6 + j))) ∧
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.2.counter = bf.transcript.counter + UInt64.ofNat 2 ∧
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.2.key = JTrTag.stage.key := by
      intro cs C s bf
      unfold jOutcHeadProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidA) base (commitTableFixedProg_ptLen Lq hL20 cs tidA _)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _)]
      rw [PProg.res_andThen H v _ _ 6 (base + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage bf.transcript _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v bf.transcript _ _ (base + treePtLen tidA + treePtLen tidM)]
      rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 2 _)]
      rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 2 _ (base + treePtLen tidA + treePtLen tidM + 6)]
      have hne : ∀ ar mr, outcHeadPairs C.output ar mr ≠ [] := fun _ _ => by simp [outcHeadPairs]
      have h2 : (2 : ℕ) ≠ 0 := by decide
      simp only [PProg.res, hne, h2, ↓reduceIte, and_self]
    have h1 := ha cs₁ C₁ s₁ before₁; rw [← hrAM₁] at h1
    have h2 := ha cs₂ C₂ s₂ before₂; rw [← hrAM₂] at h2
    exact ⟨h1.1.trans h2.1.symm, by rw [h1.2.1, h2.2.1, hbefore.ctr], h1.2.2, h2.2.2⟩
  set ch := rAM₁.2.2.1
  have hActEq :
      (active && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch) =
      (active && decide (before₂.cursor = .outC ∧ before₂.root = some before₂.owner.sourceSeal.root) && !outcAlphaBad rAM₂.2.2.1) := by
    rw [← hAM.1, hbefore.cursor]; simp only [hbefore.rootEqSeal]
  set slAct := active && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch
  obtain ⟨rSl₁, hrSl₁⟩ : ∃ x, x = (jOutcSlotsProg Lq hL20 cs₁ tidH C₁ s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2).res H v bSl := ⟨_, rfl⟩
  obtain ⟨rSl₂, hrSl₂⟩ : ∃ x, x = (jOutcSlotsProg Lq hL20 cs₂ tidH C₂ s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2).res H v bSl := ⟨_, rfl⟩
  rw [jOutcFixedProgGen_res_eq hL20 cs₁ tidA tidM tidH hdA hdM hdH C₁ hStg₁ s₁ active before₁ ws₁ H v base rAM₁ hrAM₁ rSl₁ hrSl₁] at hout₁
  rw [jOutcFixedProgGen_res_eq hL20 cs₂ tidA tidM tidH hdA hdM hdH C₂ hStg₂ s₂ active before₂ ws₂ H v base rAM₂ hrAM₂ rSl₂ (by rw [← hActEq, ← hAM.1]; exact hrSl₂)] at hout₂
  have hSl : rSl₁.2.2.2.counter = rSl₂.2.2.2.counter ∧ rSl₁.2.2.2.key = rSl₂.2.2.2.key ∧
      match rSl₁.2.2.1, rSl₂.2.2.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = 8 ∧ sps₂.length = 8 ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape C₁.output.bp (0 + j), slotTerms C₁.output.bp (0 + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape C₂.output.bp (0 + j), slotTerms C₂.output.bp (0 + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂'
      | _, _ => False := by
    have hinv₁ := algorithmsR_slot_invariants C₁ s₁
    have hinv₂ := algorithmsR_slot_invariants C₂ s₂
    have heval : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
        (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
        (bf : WireRun.RunState Committed) (act : Bool) (ar mr : Dig) (ch' : List Fp2) (tCh : Tr),
        (jOutcSlotsProg Lq hL20 cs tidH C s bf act ar mr ch' tCh).res H v bSl =
          let treeH := (commitTableFixedProg Lq hL20 cs tidH (s.output.h ch')).res H v bSl
          let tH := (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)
          let rOw := (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
            ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) bf.owner.sourceSeal.prepared .outC
            (OutcV.bga ch').1 (OutcV.bga ch').2.1 (OutcV.bga ch').2.2 8 act 0
            (slotStart ⟨ar, mr, treeH.getRoot, ch', tH⟩ bf.owner.pairs bf.joint.census)).res H v (bSl + treePtLen tidH + 3)
          (treeH, ⟨ar, mr, treeH.getRoot, ch', tH⟩, rOw.1, rOw.2) := by
      intro cs C hStg s bf act ar mr ch' tCh
      unfold jOutcSlotsProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs tidH _)]
      rw [PProg.res_andThen H v _ _ 3 (bSl + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)]
      have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
      rw [PProg.res_andThen H v _ _ 290 (bSl + treePtLen tidH + 3)
        (h290 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 act 0 _)]
      rfl
    rw [hrSl₁, hrSl₂,
      heval cs₁ C₁ hStg₁ s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2,
      heval cs₂ C₂ hStg₂ s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2]
    dsimp only
    have htHctr :
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot C₁.output.bp.hRows C₁.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter =
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot C₂.output.bp.hRows C₂.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot C₁.output.bp.hRows C₁.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot C₂.output.bp.hRows C₂.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key := by
      rw [trAbsOpsFixedProg_res, trAbsOpsFixedProg_res]
      have hne : ∀ (r : Dig) (a b : ℕ), rootAbsPairs labH r a b ≠ [] := fun _ _ _ => by simp [rootAbsPairs]
      simp only [hne, ↓reduceIte, hAM.2.1, and_self]
    have hcur0 : CursorShapeEq
        (slotStart ⟨rAM₁.1.getRoot, rAM₁.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₁.owner.pairs before₁.joint.census)
        (slotStart ⟨rAM₂.1.getRoot, rAM₂.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₂.owner.pairs before₂.joint.census) :=
      ⟨rfl, accShapeEq_empty, htHctr.1, htHctr.2.1.trans htHctr.2.2.symm, hbefore.pairs, hbefore.census⟩
    exact ownedSlotsFixedProg_res_shape_elog hL20 C₁.output.bp C₂.output.bp hOutBp.bp
      (fun _ => C₁.output.bp.endpointLogN) (fun _ => C₂.output.bp.endpointLogN)
      (funext fun _ => hOutBp.elog) jOutcSel
      ((algorithmsR lrV2 C₁ shdP_U shdP_hbij).outSlot s₁) ((algorithmsR lrV2 C₂ shdP_U shdP_hbij).outSlot s₂)
      before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .outC
      (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 hOutBp.defEq
      hinv₁.2.2.2.2.2.2.1 hinv₂.2.2.2.2.2.2.1
      hinv₁.2.2.2.2.2.2.2.1 hinv₂.2.2.2.2.2.2.2.1
      hinv₁.2.2.2.2.2.2.2.2 hinv₂.2.2.2.2.2.2.2.2
      H v 8 0 (bSl + treePtLen tidH + 3) slAct hcur0
  set tA₁ : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM₁.1
  set tA₂ : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM₂.1
  set tH₁ : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl₁.1
  set tH₂ : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl₂.1
  set tM₁ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₁.2.1
  set tM₂ : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM₂.2.1
  obtain ⟨cur1₁, hcur1₁⟩ : ∃ x : SlotCursor, x = match rSl₁.2.2.1 with
    | some (_, cur') => cur' | none => { slotStart rSl₁.2.1 before₁.owner.pairs before₁.joint.census with tr := rSl₁.2.2.2 } := ⟨_, rfl⟩
  obtain ⟨cur1₂, hcur1₂⟩ : ∃ x : SlotCursor, x = match rSl₂.2.2.1 with
    | some (_, cur') => cur' | none => { slotStart rSl₂.2.1 before₂.owner.pairs before₂.joint.census with tr := rSl₂.2.2.2 } := ⟨_, rfl⟩
  have hcur1 : CursorShapeEq cur1₁ cur1₂ ∧ rSl₁.2.2.1.isSome = rSl₂.2.2.1.isSome := by
    have h := hSl.2.2
    rw [hcur1₁, hcur1₂]
    cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1
    · exact ⟨⟨rfl, accShapeEq_empty, hSl.1, hSl.2.1, hbefore.pairs, hbefore.census⟩, rfl⟩
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact ⟨h.2.2.2.2, rfl⟩
  obtain ⟨claims₁, hclaims₁⟩ : ∃ x : List SiteJ, x = (match finishCensusProjection ⟨cur1₁.pairs.next, cur1₁.census⟩ with | some c => WideExec.projectWide c | none => none).getD [] := ⟨_, rfl⟩
  obtain ⟨claims₂, hclaims₂⟩ : ∃ x : List SiteJ, x = (match finishCensusProjection ⟨cur1₂.pairs.next, cur1₂.census⟩ with | some c => WideExec.projectWide c | none => none).getD [] := ⟨_, rfl⟩
  obtain ⟨rMAH₁, hrMAH₁⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C₁.output) (QLOutC.geoH C₁.output) s₁.output.m s₁.output.a (s₁.output.h ch) tM₁ tA₁ tH₁
    C₁.output.lay.nFunctionals true C₁.output.lay.logupSumClaim rSl₁.2.2.1.isSome cur1₁).res H v bOpen := ⟨_, rfl⟩
  obtain ⟨rMAH₂, hrMAH₂⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C₁.output) (QLOutC.geoH C₁.output) s₂.output.m s₂.output.a (s₂.output.h ch) tM₂ tA₂ tH₂
    C₁.output.lay.nFunctionals true C₁.output.lay.logupSumClaim rSl₁.2.2.1.isSome cur1₂).res H v bOpen := ⟨_, rfl⟩
  have hMAH := openMAHFixedProg_res_shape hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C₁.output) (QLOutC.geoH C₁.output) (jOutStageGeom C₁.output.pub C₁.output.geo.bLogN C₁.output.blk).g (by decide) (by decide)
    hGF.2.2.2.2.2.1 hGF.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.1
    hGF.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.1 hGF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    s₁.output.m s₂.output.m s₁.output.a s₂.output.a (s₁.output.h ch) (s₂.output.h ch)
    ⟨hs₁.outARows, hs₂.outARows⟩ ⟨hs₁.outHRows ch, hs₂.outHRows ch⟩
    hs₁.outACols hs₂.outACols (hs₁.outHCols ch) (hs₂.outHCols ch)
    tM₁ tM₂ tA₁ tA₂ tH₁ tH₂
    C₁.output.lay.nFunctionals true C₁.output.lay.logupSumClaim rSl₁.2.2.1.isSome hcur1.1 H v bOpen
  dsimp only at hMAH
  rw [← hrMAH₁, ← hrMAH₂] at hMAH
  obtain ⟨rTow₁, hrTow₁⟩ : ∃ x, x = (jointTowerFixedProgGen Lq hL20 cs₁ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    before₁.owner.sourceSeal.source claims₁ rMAH₁.2 s₁.joint.switch).res H v (bOpen + 389) := ⟨_, rfl⟩
  obtain ⟨rTow₂, hrTow₂⟩ : ∃ x, x = (jointTowerFixedProgGen Lq hL20 cs₂ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    before₂.owner.sourceSeal.source claims₂ rMAH₂.2 s₂.joint.switch).res H v (bOpen + 389) := ⟨_, rfl⟩
  have hJT1 := jointTowerFixedProgGen_res_shape hL20 cs₁ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    rfl rfl rfl rfl before₁.owner.sourceSeal.source bSrc hSrcW₁
    claims₁ rMAH₁.2 s₁.joint.switch hs₁.jointCoinsOk H v (bOpen + 389) hOd₁
  have hJT2 := jointTowerFixedProgGen_res_shape hL20 cs₂ (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    rfl rfl rfl rfl before₂.owner.sourceSeal.source bSrc hSrcW₂
    claims₂ rMAH₂.2 s₂.joint.switch hs₂.jointCoinsOk H v (bOpen + 389) hOd₂
  dsimp only at hJT1 hJT2
  rw [← hrTow₁] at hJT1
  rw [← hrTow₂] at hJT2
  obtain ⟨et₁, het₁⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₁.2).res H v (bOpen + 389 + jointTowerLen) := ⟨_, rfl⟩
  obtain ⟨et₂, het₂⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₂.2).res H v (bOpen + 389 + jointTowerLen) := ⟨_, rfl⟩
  rw [jOutcOpenEndProg_res_eq hL20 cs₁ C₁ s₁ before₁ tA₁ tH₁ tM₁ ws₁ ch rSl₁.2.1 rSl₁.2.2.1 rSl₁.2.2.2
    H v bOpen cur1₁ hcur1₁ claims₁ hclaims₁ rMAH₁ hrMAH₁ rTow₁ hrTow₁ et₁ het₁] at hout₁
  rw [jOutcOpenEndProg_res_eq hL20 cs₂ C₂ s₂ before₂ tA₂ tH₂ tM₂ ws₂ rAM₂.2.2.1 rSl₂.2.1 rSl₂.2.2.1 rSl₂.2.2.2
    H v bOpen cur1₂ hcur1₂ claims₂ hclaims₂
    rMAH₂ (by rw [← hAM.1, ← hcur1.2, ← hOutBp.lay, ← hOutBp.geoA, ← hOutBp.geoH]; exact hrMAH₂)
    rTow₂ hrTow₂ et₂ het₂] at hout₂
  rw [hout₁, hout₂]
  exact jOutcAssemble_shape_indep C₁ C₂ hGF hOutBp hbefore ws₁ ws₂ et₁ et₂ rSl₁.2.1 rSl₂.2.1
    rSl₁.2.2.1 rSl₂.2.2.1 rMAH₁.1 rMAH₂.1 rTow₁.1 rTow₂.1 rTow₁.2 rTow₂.2 _ _ _
    (by have h := hSl.2.2; cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1 <;> simp [h1, h2] at h ⊢)
    (by intro s1 c1 s2 c2 h1 h2; have h := hSl.2.2; rw [h1, h2] at h; exact h)
    (by have h := hMAH.2.2.2; cases h1 : rMAH₁.1 <;> cases h2 : rMAH₂.1 <;> simp [h1, h2] at h ⊢)
    (by intro o1 o2 h1 h2; have h := hMAH.2.2.2; rw [h1, h2] at h; exact h)
    (hJT1.1.trans hJT2.1.symm)

/-- Stage `OUT-C` `.res` shape-independence across any two admissible samples/coins (including differing verdicts). -/
private theorem jOutcFixedProg_res_shape_indep_C {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C₁ C₂ : NativeConfig)
    (hStg₁ : StgSame C₁.output.bp cCfg.output.bp)
    (hStg₂ : StgSame C₂.output.bp cCfg.output.bp)
    (hGF : OutStageGeomFacts C₁.output)
    (hOutBp : OutcBpShapeEq C₁.output C₂.output)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (active : Bool) {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (bSrc : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig)
    (hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source)
    (hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source)
    (hOd₁ : OracleWell shield3bOutJointGeo.src before₁.owner.sourceSeal.source.oracle v bSrc)
    (hOd₂ : OracleWell shield3bOutJointGeo.src before₂.owner.sourceSeal.source.oracle v bSrc)
    (ws₁ ws₂ : Dig) (base : ℕ) :
    let r₁ := (jOutcFixedProg Lq hL20 cs₁ C₁ s₁ active before₁ ws₁).res H v base
    let r₂ := (jOutcFixedProg Lq hL20 cs₂ C₂ s₂ active before₂ ws₂).res H v base
    r₁.1.isSome = r₂.1.isSome :=
  jOutcFixedProgGen_res_shape_indep_C hL20 (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) rfl rfl rfl
    C₁ C₂ hStg₁ hStg₂ hGF hOutBp cs₁ cs₂ hs₁ hs₂ active hbefore bSrc H v hSrcW₁ hSrcW₂ hOd₁ hOd₂ ws₁ ws₂ base

theorem jOutcFixedProg_res_shape_indep {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (v₁ v₂ : ℕ) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (active : Bool) {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (bSrc : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig)
    (hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₁.owner.sourceSeal.source.source)
    (hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords before₂.owner.sourceSeal.source.source)
    (hOd₁ : OracleWell shield3bOutJointGeo.src before₁.owner.sourceSeal.source.oracle v bSrc)
    (hOd₂ : OracleWell shield3bOutJointGeo.src before₂.owner.sourceSeal.source.oracle v bSrc)
    (ws₁ ws₂ : Dig) (base : ℕ) :
    let C₁ := shieldConfigR lrV2 (dInstStatic cfg v₁)
    let C₂ := shieldConfigR lrV2 (dInstStatic cfg v₂)
    let r₁ := (jOutcFixedProg Lq hL20 cs₁ C₁ s₁ active before₁ ws₁).res H v base
    let r₂ := (jOutcFixedProg Lq hL20 cs₂ C₂ s₂ active before₂ ws₂).res H v base
    r₁.1.isSome = r₂.1.isSome :=
  jOutcFixedProg_res_shape_indep_C hL20
    (shieldConfigR lrV2 (dInstStatic cfg v₁)) (shieldConfigR lrV2 (dInstStatic cfg v₂))
    (shieldConfigR_outc_stgSame (dInstStatic cfg v₁))
    (shieldConfigR_outc_stgSame (dInstStatic cfg v₂))
    (outStageGeom_facts (dInstStatic cfg v₁))
    (outcBp_verdict_shapeEq cfg v₁ v₂)
    cs₁ cs₂ hs₁ hs₂ active hbefore bSrc H v hSrcW₁ hSrcW₂ hOd₁ hOd₂ ws₁ ws₂ base

private theorem ptLen_congr {Q D α : Type} {p₁ p₂ : PProg Q D α} {n : ℕ}
    (h : p₁ = p₂) (hp : p₂.PtLen n) : p₁.PtLen n := h ▸ hp

private theorem stage_res_congr₂ {Lq : ℕ} {p₁ p₂ p₂' : PProg (QB Lq) Dig JStageOut}
    (hp : p₂ = p₂') (before₁ before₂ : WireRun.RunState Committed) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (h : let r₁ := p₁.res H v base; let r₂ := p₂'.res H v base
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
      r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' f₁ e₁ st₂' f₂ e₂, r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal) :
    let r₁ := p₁.res H v base; let r₂ := p₂.res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' f₁ e₁ st₂' f₂ e₂, r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := hp.symm ▸ h

private theorem chain_res_congr₂ {Lq : ℕ} {p₁ p₂ p₂' : PProg (QB Lq) Dig JBlkChainOut}
    (hp : p₂ = p₂') (before₁ before₂ : WireRun.RunState Committed) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (h : let r₁ := p₁.res H v base; let r₂ := p₂'.res H v base
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧ r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' fs₁ e₁ st₂' fs₂ e₂, r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = before₂.owner.sourceSeal) :
    let r₁ := p₁.res H v base; let r₂ := p₂.res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧ r₁.1.isSome = r₂.1.isSome ∧
    ∀ st₁' fs₁ e₁ st₂' fs₂ e₂, r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
      RunStateShapeEq st₁' st₂' ∧
      st₁'.owner.sourceSeal = before₁.owner.sourceSeal ∧
      st₂'.owner.sourceSeal = before₂.owner.sourceSeal := hp.symm ▸ h

private theorem res_andThen3_eq_of {Q D α β γ δ : Type} (H : Q → D) (v : ℕ → D) (base n1 n2 n3 b1 b2 b3 : ℕ)
    (hb1 : base + n1 = b1) (hb2 : b1 + n2 = b2) (hb3 : b2 + n3 = b3)
    (p1 : PProg Q D α) (p2 : α → PProg Q D β) (p3 : α → β → PProg Q D γ) (p4 : α → β → γ → PProg Q D δ)
    (h1 : p1.PtLen n1) (h2 : ∀ a, (p2 a).PtLen n2) (h3 : ∀ a b, (p3 a b).PtLen n3)
    {a : α} (ha : a = p1.res H v base)
    {b : β} (hb : b = (p2 a).res H v b1)
    {c : γ} (hc : c = (p3 a b).res H v b2) :
    (p1.andThen fun x => (p2 x).andThen fun y => (p3 x y).andThen fun z => p4 x y z).res H v base =
      (p4 a b c).res H v b3 := by
  subst hb1 hb2 hb3
  rw [PProg.res_andThen H v p1 _ n1 base h1, ← ha]
  rw [PProg.res_andThen H v (p2 a) _ n2 (base + n1) (h2 a), ← hb]
  rw [PProg.res_andThen H v (p3 a b) _ n3 (base + n1 + n2) (h3 a b), ← hc]

private theorem jRunTailProgOf_isOk_indep {Hdr : Type} {Lq : ℕ}
    (pIn₁ pIn₂ : PProg (QB Lq) Dig JStageOut)
    (pBlk₁ pBlk₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut₁ pOut₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root₁ root₂ : Dig) (v₁ v₂ : ℕ)
    (st0₁ st0₂ : WireRun.RunState Committed)
    (H : QB Lq → Dig) (v : ℕ → Dig)
    (hInPt₁ : pIn₁.PtLen jIncLen) (hInPt₂ : pIn₂.PtLen jIncLen)
    (hBlkPt₁ : ∀ a st ws, (pBlk₁ a st ws).PtLen (jBlkLen * blocks))
    (hBlkPt₂ : ∀ a st ws, (pBlk₂ a st ws).PtLen (jBlkLen * blocks))
    (hOutPt₁ : ∀ a st ws, (pOut₁ a st ws).PtLen jOutcLen)
    (hOutPt₂ : ∀ a st ws, (pOut₂ a st ws).PtLen jOutcLen)
    (hInRes : let r₁ := pIn₁.res H v jInBase; let r₂ := pIn₂.res H v jInBase
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
      r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' f₁ e₁ st₂' f₂ e₂, r₁.1 = some (st₁', f₁, e₁) → r₂.1 = some (st₂', f₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = st0₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = st0₂.owner.sourceSeal)
    (hBlkRes : ∀ (bf₁ bf₂ : WireRun.RunState Committed), RunStateShapeEq bf₁ bf₂ → ∀ w₁ w₂,
      let r₁ := (pBlk₁ true bf₁ w₁).res H v jBlkBase; let r₂ := (pBlk₂ true bf₂ w₂).res H v jBlkBase
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧ r₁.1.isSome = r₂.1.isSome ∧
      ∀ st₁' fs₁ e₁ st₂' fs₂ e₂, r₁.1 = some (st₁', fs₁, e₁) → r₂.1 = some (st₂', fs₂, e₂) →
        RunStateShapeEq st₁' st₂' ∧
        st₁'.owner.sourceSeal = bf₁.owner.sourceSeal ∧
        st₂'.owner.sourceSeal = bf₂.owner.sourceSeal)
    (hOutRes : ∀ (bf₁ bf₂ : WireRun.RunState Committed), RunStateShapeEq bf₁ bf₂ →
      bf₁.owner.sourceSeal = st0₁.owner.sourceSeal →
      bf₂.owner.sourceSeal = st0₂.owner.sourceSeal →
      ∀ w₁ w₂, ((pOut₁ true bf₁ w₁).res H v jOutBase).1.isSome = ((pOut₂ true bf₂ w₂).res H v jOutBase).1.isSome) :
    ((jRunTailProgOf Lq pIn₁ pBlk₁ pOut₁ hdr root₁ v₁ st0₁).res H v jInBase).2.isOk =
      ((jRunTailProgOf Lq pIn₂ pBlk₂ pOut₂ hdr root₂ v₂ st0₂).res H v jInBase).2.isOk := by
  have hbBlk : jInBase + jIncLen = jBlkBase := rfl
  have hbOut : jBlkBase + jBlkLen * blocks = jOutBase := rfl
  unfold jRunTailProgOf
  rw [PProg.res_andThen H v pIn₁ _ jIncLen jInBase hInPt₁,
      PProg.res_andThen H v pIn₂ _ jIncLen jInBase hInPt₂, hbBlk]
  dsimp only at hInRes ⊢
  generalize hrInEq₁ : pIn₁.res H v jInBase = rIn₁ at hInRes ⊢
  generalize hrInEq₂ : pIn₂.res H v jInBase = rIn₂ at hInRes ⊢
  cases hrIn₁ : rIn₁.1 with
  | none =>
    cases hrIn₂ : rIn₂.1 with
    | some _ => have hne := hInRes.2.2.2.1; rw [hrIn₁, hrIn₂] at hne; cases hne
    | none =>
      dsimp only
      rw [PProg.res_andThen H v _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₁ false _ zeroDig),
          PProg.res_andThen H v _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₂ false _ zeroDig), hbOut]
      rw [PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₁ false _ zeroDig),
          PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₂ false _ zeroDig)]
      rfl
  | some p1 =>
    cases hrIn₂ : rIn₂.1 with
    | none => have hne := hInRes.2.2.2.1; rw [hrIn₁, hrIn₂] at hne; cases hne
    | some p2 =>
      obtain ⟨st1₁, fIn₁, tag1₁⟩ := p1
      obtain ⟨st1₂, fIn₂, tag1₂⟩ := p2
      obtain ⟨hst1, hssIn₁, hssIn₂⟩ := hInRes.2.2.2.2 st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₂ hrIn₁ hrIn₂
      dsimp only
      rw [PProg.res_andThen H v _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₁ true st1₁ tag1₁),
          PProg.res_andThen H v _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₂ true st1₂ tag1₂), hbOut]
      have hBlk := hBlkRes st1₁ st1₂ hst1 tag1₁ tag1₂
      dsimp only at hBlk
      generalize hrBlkEq₁ : (pBlk₁ true st1₁ tag1₁).res H v jBlkBase = rBlks₁ at hBlk ⊢
      generalize hrBlkEq₂ : (pBlk₂ true st1₂ tag1₂).res H v jBlkBase = rBlks₂ at hBlk ⊢
      cases hrBlk₁ : rBlks₁.1 with
      | none =>
        cases hrBlk₂ : rBlks₂.1 with
        | some _ => have hne := hBlk.2.2.1; rw [hrBlk₁, hrBlk₂] at hne; cases hne
        | none =>
          dsimp only
          rw [PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₁ false _ zeroDig),
              PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₂ false _ zeroDig)]
          rfl
      | some pB1 =>
        cases hrBlk₂ : rBlks₂.1 with
        | none => have hne := hBlk.2.2.1; rw [hrBlk₁, hrBlk₂] at hne; cases hne
        | some pB2 =>
          obtain ⟨st26₁, fsBlk₁, tag26₁⟩ := pB1
          obtain ⟨st26₂, fsBlk₂, tag26₂⟩ := pB2
          obtain ⟨hst26, hssBlk₁, hssBlk₂⟩ := hBlk.2.2.2 st26₁ fsBlk₁ tag26₁ st26₂ fsBlk₂ tag26₂ hrBlk₁ hrBlk₂
          dsimp only
          rw [PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₁ true st26₁ tag26₁),
              PProg.res_andThen H v _ _ jOutcLen jOutBase (hOutPt₂ true st26₂ tag26₂)]
          dsimp only [PProg.res]
          have hOut := hOutRes st26₁ st26₂ hst26 (hssBlk₁.trans hssIn₁) (hssBlk₂.trans hssIn₂) tag26₁ tag26₂
          cases h1 : ((pOut₁ true st26₁ tag26₁).res H v jOutBase).1 <;>
            cases h2 : ((pOut₂ true st26₂ tag26₂).res H v jOutBase).1
          · rfl
          · rw [h1, h2] at hOut; cases hOut
          · rw [h1, h2] at hOut; cases hOut
          · rfl

private theorem jRunTailProg_isOk_indep {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C₁ C₂ : NativeConfig)
    (hSD : C₂.statementDigest = C₁.statementDigest) (hIn : C₂.input = C₁.input)
    (hBD : C₂.blockDigest = C₁.blockDigest) (hMid : C₂.middle = C₁.middle)
    (hInStg : ∀ cx, StgSame (C₁.input.bp cx) jIncP0)
    (hBlkStg : ∀ j : Fin blocks, StgSame (C₁.middle j) cBlkP)
    (hOutStg₁ : StgSame C₁.output.bp cCfg.output.bp)
    (hOutStg₂ : StgSame C₂.output.bp cCfg.output.bp)
    (hInGF : InStageGeomFacts C₁.input)
    (hBlkGF : ∀ j : Fin blocks, BlkGeomFacts (C₁.middle j))
    (hOutGF : OutStageGeomFacts C₁.output)
    (hOutBp : OutcBpShapeEq C₁.output C₂.output)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    (s₁ s₂ : NativeSample) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (hdr : Hdr) (v₁ v₂ : ℕ) (treeTok : MerkleLevels 11)
    (t0₁ t0₂ : Tr) (ht0 : t0₁.counter = t0₂.counter ∧ t0₁.key = JTrTag.stage.key ∧ t0₂.key = JTrTag.stage.key)
    (odSrc₁ odSrc₂ : OracleData)
    (H : QB Lq → Dig) (v : ℕ → Dig)
    (hOdSrc₁ : OracleWell shield3bOutJointGeo.src odSrc₁ v jSrcBase)
    (hOdSrc₂ : OracleWell shield3bOutJointGeo.src odSrc₂ v jSrcBase) :
    ((jRunTailProg Lq hL20 cs₁ C₁ bad s₁ hdr v₁ treeTok (mkStartState s₁ t0₁ odSrc₁)).res H v jInBase).2.isOk =
      ((jRunTailProg Lq hL20 cs₂ C₂ bad s₂ hdr v₂ treeTok (mkStartState s₂ t0₂ odSrc₂)).res H v jInBase).2.isOk := by
  have hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords
      ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩ :=
    sourceWell_of_ok hs₁.jointSrcOk
  have hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords
      ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩ :=
    sourceWell_of_ok hs₂.jointSrcOk
  have hst0 : RunStateShapeEq (mkStartState s₁ t0₁ odSrc₁) (mkStartState s₂ t0₂ odSrc₂) :=
    ⟨rfl, ht0.1, ht0.2.1.trans ht0.2.2.symm, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
      rfl, .nil, ⟨rfl, s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩,
      s₁.prepared.messageLength.trans s₂.prepared.messageLength.symm,
      s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩
  unfold jRunTailProg
  refine jRunTailProgOf_isOk_indep _ _ _ _ _ _ hdr treeTok.getRoot treeTok.getRoot v₁ v₂
    (mkStartState s₁ t0₁ odSrc₁) (mkStartState s₂ t0₂ odSrc₂) H v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₁ C₁ hInStg s₁ treeTok true (mkStartState s₁ t0₁ odSrc₁)
      1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
  · exact ptLen_congr (jIncFixedProg_congr hL20 cs₂ C₂ C₁ hSD hIn s₂ treeTok true (mkStartState s₂ t0₂ odSrc₂))
      (ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₂ C₁ hInStg s₂ treeTok true (mkStartState s₂ t0₂ odSrc₂)
        1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide)))
  · exact fun a st ws => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C₁ hBlkStg bad s₁ 0 blocks _ a st ws).1
  · exact fun a st ws => ptLen_congr (jBlkChainFixedProg_congr hL20 cs₂ C₂ C₁ hBD hMid bad s₂ blocks 0 _ a st ws)
      (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C₁ hBlkStg bad s₂ 0 blocks _ a st ws).1
  · exact fun a st ws => (jOutcFixedProg_ptLen_resIndepH hL20 cs₁ C₁ hOutStg₁ s₁ a st ws).1
  · exact fun a st ws => (jOutcFixedProg_ptLen_resIndepH hL20 cs₂ C₂ hOutStg₂ s₂ a st ws).1
  · exact stage_res_congr₂ (jIncFixedProg_congr hL20 cs₂ C₂ C₁ hSD hIn s₂ treeTok true (mkStartState s₂ t0₂ odSrc₂))
      (mkStartState s₁ t0₁ odSrc₁) (mkStartState s₂ t0₂ odSrc₂) H v jInBase
      (jIncFixedProg_res_shape_indep_C hL20 C₁ hInStg hInGF cs₁ cs₂ hs₁ hs₂ treeTok treeTok true hst0 H v jInBase)
  · intro bf₁ bf₂ hbf w₁ w₂
    exact chain_res_congr₂ (jBlkChainFixedProg_congr hL20 cs₂ C₂ C₁ hBD hMid bad s₂ blocks 0 _ true bf₂ w₂)
      bf₁ bf₂ H v jBlkBase
      (jBlkChainFixedProg_res_shape_indep_C hL20 C₁ bad hBlkStg hBlkGF cs₁ cs₂ hs₁ hs₂ H v blocks 0 _ true hbf w₁ w₂ jBlkBase)
  · intro bf₁ bf₂ hbf hss₁ hss₂ w₁ w₂
    exact jOutcFixedProg_res_shape_indep_C hL20 C₁ C₂ hOutStg₁ hOutStg₂ hOutGF hOutBp cs₁ cs₂ hs₁ hs₂ true hbf jSrcBase H v
      (by rw [hss₁]; exact hSrcW₁) (by rw [hss₂]; exact hSrcW₂)
      (by rw [hss₁]; exact hOdSrc₁) (by rw [hss₂]; exact hOdSrc₂) w₁ w₂ jOutBase

/-- **Whole-run `.isOk` shape-independence**: whether `jRunFixedProg.res H v 0` returns `.ok` or `.error ()`
depends ONLY on `v : ℕ → Dig` (completely independent of admissible input `x`, coins `cs`, and oracle `H`). -/
theorem jRunFixedProg_isOk_indep {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁).res H v 0).2.isOk =
      ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂).res H v 0).2.isOk := by
  have hs₁ := dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x₁ cs₁
  have hs₂ := dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x₂ cs₂
  let s₁ := dSampleStatic R hR hWeights hIn hOut cfg dBase x₁ cs₁
  let s₂ := dSampleStatic R hR hWeights hIn hOut cfg dBase x₂ cs₂
  let treeTok : MerkleLevels 11 := levelsOfV v 11 0
  obtain ⟨t0₁, ht0₁⟩ : ∃ x, x = (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh treeTok.getRoot (verdictOf x₁)).res H v jHdrBase := ⟨_, rfl⟩
  obtain ⟨t0₂, ht0₂⟩ : ∃ x, x = (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh treeTok.getRoot (verdictOf x₂)).res H v jHdrBase := ⟨_, rfl⟩
  obtain ⟨odSrc₁, hodSrc₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
    shield3bOutJointGeo.src.maskWords
    ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩
    s₁.joint.sourceSalt).res H v jSrcBase := ⟨_, rfl⟩
  obtain ⟨odSrc₂, hodSrc₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
    shield3bOutJointGeo.src.maskWords
    ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
    s₂.joint.sourceSalt).res H v jSrcBase := ⟨_, rfl⟩
  have hev₁ : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁).res H v 0 =
      (jRunTailProg Lq hL20 cs₁ (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
        (shieldBad (dInstStatic cfg (verdictOf x₁))) s₁ cfg.hdr (verdictOf x₁) treeTok (mkStartState s₁ t0₁ odSrc₁)).res H v jInBase := by
    unfold jRunFixedProg
    exact res_andThen3_eq_of H v 0 jTeLen 7 jSrcLen jHdrBase jSrcBase jInBase rfl rfl rfl
      (commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token)
      (fun tt => jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x₁))
      (fun _ _ => commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords
        ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩
        s₁.joint.sourceSalt)
      (fun tt t0 odSrc => jRunTailProg Lq hL20 cs₁ (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
        (shieldBad (dInstStatic cfg (verdictOf x₁))) s₁ cfg.hdr (verdictOf x₁) tt (mkStartState s₁ t0 odSrc))
      (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) s₁.token)
      (fun tt => jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x₁))
      (fun _ _ => commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords _ s₁.joint.sourceSalt)
      (commitTableFixedProg_res Lq hL20 cs₁ (.inl .te) s₁.token H v 0).symm ht0₁ hodSrc₁
  have hev₂ : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂).res H v 0 =
      (jRunTailProg Lq hL20 cs₂ (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₂)))
        (shieldBad (dInstStatic cfg (verdictOf x₂))) s₂ cfg.hdr (verdictOf x₂) treeTok (mkStartState s₂ t0₂ odSrc₂)).res H v jInBase := by
    unfold jRunFixedProg
    exact res_andThen3_eq_of H v 0 jTeLen 7 jSrcLen jHdrBase jSrcBase jInBase rfl rfl rfl
      (commitTableFixedProg Lq hL20 cs₂ (.inl .te) s₂.token)
      (fun tt => jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x₂))
      (fun _ _ => commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords
        ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
        s₂.joint.sourceSalt)
      (fun tt t0 odSrc => jRunTailProg Lq hL20 cs₂ (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₂)))
        (shieldBad (dInstStatic cfg (verdictOf x₂))) s₂ cfg.hdr (verdictOf x₂) tt (mkStartState s₂ t0 odSrc))
      (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .te) s₂.token)
      (fun tt => jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x₂))
      (fun _ _ => commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords _ s₂.joint.sourceSalt)
      (commitTableFixedProg_res Lq hL20 cs₂ (.inl .te) s₂.token H v 0).symm ht0₂ hodSrc₂
  have ht0 : t0₁.counter = t0₂.counter ∧ t0₁.key = JTrTag.stage.key ∧ t0₂.key = JTrTag.stage.key := by
    have hh : ∀ r vr, ((jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh r vr).res H v jHdrBase).counter = 0 ∧
        ((jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh r vr).res H v jHdrBase).key = JTrTag.stage.key := by
      intro r vr
      unfold jHdrFixedProg
      dsimp only [PProg.res]
      rw [trAbsOpsFixedProg_res]
      have hne : jHdrTailOps (cfg.hw cfg.hdr) r vr ≠ [] := by simp [jHdrTailOps]
      simp only [hne, ↓reduceIte, and_self]
    have h1 := hh treeTok.getRoot (verdictOf x₁); rw [← ht0₁] at h1
    have h2 := hh treeTok.getRoot (verdictOf x₂); rw [← ht0₂] at h2
    exact ⟨h1.1.trans h2.1.symm, h1.2, h2.2⟩
  have hOdSrc₁ : OracleWell shield3bOutJointGeo.src odSrc₁ v jSrcBase := by
    rw [hodSrc₁]
    exact commitTowerTreeFixedProg_res_well Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src rfl _ _ _ H v jSrcBase
  have hOdSrc₂ : OracleWell shield3bOutJointGeo.src odSrc₂ v jSrcBase := by
    rw [hodSrc₂]
    exact commitTowerTreeFixedProg_res_well Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src rfl _ _ _ H v jSrcBase
  have hCfgEq := shieldConfigR_verdict_eq (dInstStatic cfg (verdictOf x₁)) (dInstStatic cfg (verdictOf x₂))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hBadEq : shieldBad (dInstStatic cfg (verdictOf x₁)) = shieldBad (dInstStatic cfg (verdictOf x₂)) :=
    shieldBad_verdict_eq (dInstStatic cfg (verdictOf x₂)) (dInstStatic cfg (verdictOf x₁)) rfl
  rw [hev₁, hev₂]
  exact (jRunTailProg_isOk_indep hL20
    (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁))) (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₂)))
    hCfgEq.1 hCfgEq.2.1 hCfgEq.2.2.1 hCfgEq.2.2.2
    (shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x₁)))
    (shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₂)))
    (inStageGeom_facts (dInstStatic cfg (verdictOf x₁)))
    (blkGeom_facts (dInstStatic cfg (verdictOf x₁)))
    (outStageGeom_facts (dInstStatic cfg (verdictOf x₁)))
    (outcBp_verdict_shapeEq cfg (verdictOf x₁) (verdictOf x₂))
    (shieldBad (dInstStatic cfg (verdictOf x₁))) cs₁ cs₂ s₁ s₂ hs₁ hs₂ cfg.hdr (verdictOf x₁) (verdictOf x₂) treeTok
    t0₁ t0₂ ht0 odSrc₁ odSrc₂ H v hOdSrc₁ hOdSrc₂).trans
    (congrArg (fun b => ((jRunTailProg Lq hL20 cs₂ (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₂)))
      b s₂ cfg.hdr (verdictOf x₂) treeTok (mkStartState s₂ t0₂ odSrc₂)).res H v jInBase).2.isOk) hBadEq)

end StageIndep

/-! ## 4. Pure-`v` Acceptance Predicate (`jAccepts`) and 194-Tree Opened Columns (`jOpenedCols`) -/

section AcceptsAndCols

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Pure-`v` acceptance predicate of Profile J v2 (well-defined whenever `Nonempty (JAdmInput R)`). -/
noncomputable def jAccepts {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin jZKShape.pts → Dig) : Prop :=
  ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase
      (Classical.choice hx0) (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB)))).res
    (fun _ => zeroDig) (extend v) 0).2.isOk = true

/-- **`jAccepts` characterizes `.isOk = true` of `jRunFixedProg.res` uniformly across all `(x, cs, H)`.** -/
theorem jAccepts_iff {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) :
    jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ↔
      ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H (extend v) 0).2.isOk = true := by
  unfold jAccepts
  have h1 := jRunFixedProg_resIndepH hL20 R hR hWeights hIn hOut cfg hdom hsh dBase
    (Classical.choice hx0) (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB)))
    (fun _ => zeroDig) H (extend v) 0
  have h2 := jRunFixedProg_isOk_indep hL20 R hR hWeights hIn hOut cfg hdom hsh dBase
    (Classical.choice hx0) x (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) cs
    H (extend v)
  rw [h1, h2]

/-- Base offset of IN-C's `openMAHFixedProg` phase. -/
def jInOpenBase : ℕ :=
  jInBase + 4 + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) + jIncSlotsLen (.inl .inH)

/-- Base offset of Block `k`'s `jBlkBodyProg` phase. -/
def jBlkBodyBase (k : Fin blocks) : ℕ :=
  let tidA : JTreeId := .inr (.blkA k)
  let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
  let tidH : JTreeId := .inr (.blkH k)
  jBlkBase + jBlkLen * k.val + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH

/-- Base offset of OUT-C's `openMAHFixedProg` phase. -/
def jOutOpenBase : ℕ :=
  jOutBase + jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) + jOutcSlotsLen (.inl .outH)

/-- Pure-`v` opened column positions for EVERY ONE of the 194 Merkle trees of Profile J v2. -/
def jOpenedCols (v : ℕ → Dig) : JTreeId → List ℕ
  | .inl .te =>
    idxOf shdP_epPrm.nn shdP_epPrm.nQ
      ((List.range ((shdP_epPrm.nQ + 3) / 4)).map fun i => v (jInOpenBase + 338 + 1 + 6 + 1 + 1 + i))
  | .inl .inA =>
    idxOf shdP_stgPrm.nn shdP_stgPrm.nQ
      ((List.range ((shdP_stgPrm.nQ + 3) / 4)).map fun i => v (jInOpenBase + zkBMaskFixedLen 4 + 3 + 41 + 3 + 1 + i))
  | .inl .inH =>
    idxOf shdP_stgPrm.nn shdP_stgPrm.nQ
      ((List.range ((shdP_stgPrm.nQ + 3) / 4)).map fun i =>
        v (jInOpenBase + zkBMaskFixedLen 4 + openingAuditFixedLen 3 41 3 shdP_stgPrm.nQ + 4 + 76 + 4 + 1 + i))
  | .inl .outA =>
    idxOf shdP_stgPrm.nn shdP_stgPrm.nQ
      ((List.range ((shdP_stgPrm.nQ + 3) / 4)).map fun i => v (jOutOpenBase + zkBMaskFixedLen 8 + 29 + 76 + 16 + 1 + i))
  | .inl .outH =>
    idxOf shdP_stgPrm.nn shdP_stgPrm.nQ
      ((List.range ((shdP_stgPrm.nQ + 3) / 4)).map fun i =>
        v (jOutOpenBase + zkBMaskFixedLen 8 + openingAuditFixedLen 29 76 16 shdP_stgPrm.nQ + 10 + 38 + 5 + 1 + i))
  | .inl (.segM s) =>
    if h0 : s.val = 0 then
      idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (jInOpenBase + 1 + 1 + (2 * 4 + 2) + 1 + i))
    else if h : s.val ≤ blocks then
      let k : Fin blocks := ⟨s.val - 1, by unfold blocks at h ⊢; omega⟩
      idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (jBlkBodyBase k + 1258 + 1 + 1 + (2 * 23 + 2) + 1 + i))
    else
      idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (jOutOpenBase + 1 + 1 + (2 * 8 + 2) + 1 + i))
  | .inr (.blkA k) =>
    let bTow := jBlkBodyBase k + 1373
    let bIdx := bTow + blkTowerW2Off + treePtLen (.inr (.blkW2 k)) + 1
    decodeChIdx jBlkFirstGeo.a.domain jBlkFirstGeo.a.checks
      ((List.range ((jBlkFirstGeo.a.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr (.blkH k) =>
    let bTow := jBlkBodyBase k + 1373
    let bIdx := bTow + blkTowerW2Off + treePtLen (.inr (.blkW2 k)) + 1
    decodeChIdx jBlkFirstGeo.a.domain jBlkFirstGeo.a.checks
      ((List.range ((jBlkFirstGeo.a.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr (.blkW2 k) =>
    let bSuf := jBlkBodyBase k + 1373 + blkTowerSuffixOff k
    let bIdx := bSuf + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + treePtLen (.inr (.blkW3 k)) + 1
    decodeChIdx laterV2.w2.domain laterV2.w2.checks
      ((List.range ((laterV2.w2.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr (.blkW3 k) =>
    let bSuf := jBlkBodyBase k + 1373 + blkTowerSuffixOff k
    let bR3 := bSuf + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k))
    let bIdx := bR3 + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + treePtLen (.inr (.blkW4 k)) + 1
    decodeChIdx laterV2.w3.domain laterV2.w3.checks
      ((List.range ((laterV2.w3.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr (.blkW4 k) =>
    let bSuf := jBlkBodyBase k + 1373 + blkTowerSuffixOff k
    let bR3 := bSuf + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k))
    let bBase := bR3 + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k))
    let bIdx := bBase + treePtLen (.inr (.blkBaseMask k)) + 4 + 1 + 2
    decodeChIdx laterV2.w4.domain laterV2.w4.checks
      ((List.range ((laterV2.w4.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr (.blkBaseMask k) =>
    let bSuf := jBlkBodyBase k + 1373 + blkTowerSuffixOff k
    let bR3 := bSuf + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k))
    let bBase := bR3 + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k))
    let bIdx := bBase + treePtLen (.inr (.blkBaseMask k)) + 4 + 1 + 2
    decodeChIdx laterV2.w4.domain laterV2.w4.checks
      ((List.range ((laterV2.w4.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr .jointSrc =>
    let bJnt := jOutOpenBase + 389
    let bIdx := bJnt + (jointOuterAbsLen + sites) + (9 + 1) + 2 * shield3bOutJointGeo.src.rowVars +
      treePtLen (.inr .jointW2) + 1
    decodeChIdx shield3bOutJointGeo.src.domain shield3bOutJointGeo.src.checks
      ((List.range ((shield3bOutJointGeo.src.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr .jointW2 =>
    let bJSuf := jOutOpenBase + 389 + jointTowerSuffixOff
    let bIdx := bJSuf + laterRungTreeOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ +
      treePtLen (.inr .jointW3) + 1
    decodeChIdx shield3bOutJointGeo.later.w2.domain shield3bOutJointGeo.later.w2.checks
      ((List.range ((shield3bOutJointGeo.later.w2.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr .jointW3 =>
    let bJSuf := jOutOpenBase + 389 + jointTowerSuffixOff
    let bJR3 := bJSuf + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3)
    let bIdx := bJR3 + laterRungTreeOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ +
      treePtLen (.inr .jointW4) + 1
    decodeChIdx shield3bOutJointGeo.later.w3.domain shield3bOutJointGeo.later.w3.checks
      ((List.range ((shield3bOutJointGeo.later.w3.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr .jointW4 =>
    let bJSuf := jOutOpenBase + 389 + jointTowerSuffixOff
    let bJR3 := bJSuf + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3)
    let bJBase := bJR3 + laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4)
    let bIdx := bJBase + treePtLen (.inr .jointBaseMask) + 4 + 1 + 2
    decodeChIdx shield3bOutJointGeo.later.w4.domain shield3bOutJointGeo.later.w4.checks
      ((List.range ((shield3bOutJointGeo.later.w4.checks + 3) / 4)).map fun i => v (bIdx + i))
  | .inr .jointBaseMask =>
    let bJSuf := jOutOpenBase + 389 + jointTowerSuffixOff
    let bJR3 := bJSuf + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ (.inr .jointW3)
    let bJBase := bJR3 + laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ (.inr .jointW4)
    let bIdx := bJBase + treePtLen (.inr .jointBaseMask) + 4 + 1 + 2
    decodeChIdx shield3bOutJointGeo.later.w4.domain shield3bOutJointGeo.later.w4.checks
      ((List.range ((shield3bOutJointGeo.later.w4.checks + 3) / 4)).map fun i => v (bIdx + i))

/-- Every opened column index for tree `tid` lies strictly below `2 ^ jTreeDepth tid`. -/
theorem jOpenedCols_lt (v : ℕ → Dig) (tid : JTreeId) (p : ℕ) (hp : p ∈ jOpenedCols v tid) :
    p < 2 ^ jTreeDepth tid := by
  cases tid with
  | inl ep =>
    cases ep with
    | te =>
      have hnn : shdP_epPrm.nn = 2 ^ 11 := by decide
      dsimp only [jOpenedCols] at hp; rw [hnn] at hp
      exact idxOf_lt_pow 11 _ _ p hp
    | inA =>
      have hnn : shdP_stgPrm.nn = 2 ^ 14 := by decide
      dsimp only [jOpenedCols] at hp; rw [hnn] at hp
      exact idxOf_lt_pow 14 _ _ p hp
    | inH =>
      have hnn : shdP_stgPrm.nn = 2 ^ 14 := by decide
      dsimp only [jOpenedCols] at hp; rw [hnn] at hp
      exact idxOf_lt_pow 14 _ _ p hp
    | outA =>
      have hnn : shdP_stgPrm.nn = 2 ^ 14 := by decide
      dsimp only [jOpenedCols] at hp; rw [hnn] at hp
      exact idxOf_lt_pow 14 _ _ p hp
    | outH =>
      have hnn : shdP_stgPrm.nn = 2 ^ 14 := by decide
      dsimp only [jOpenedCols] at hp; rw [hnn] at hp
      exact idxOf_lt_pow 14 _ _ p hp
    | segM s =>
      have hnn : mDom = 2 ^ 12 := by decide
      dsimp only [jOpenedCols] at hp
      split_ifs at hp <;> (rw [hnn] at hp; exact idxOf_lt_pow 12 mQ _ p hp)
  | inr tw =>
    cases tw with
    | blkA k =>
      have hd : jBlkFirstGeo.a.domain = 2 ^ 21 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 21 _ _ p hp
    | blkH k =>
      have hd : jBlkFirstGeo.a.domain = 2 ^ 21 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 21 _ _ p hp
    | blkW2 k =>
      have hd : laterV2.w2.domain = 2 ^ 18 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 18 _ _ p hp
    | blkW3 k =>
      have hd : laterV2.w3.domain = 2 ^ 15 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 15 _ _ p hp
    | blkW4 k =>
      have hd : laterV2.w4.domain = 2 ^ 16 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 16 _ _ p hp
    | blkBaseMask k =>
      have hd : laterV2.w4.domain = 2 ^ 16 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 16 _ _ p hp
    | jointSrc =>
      have hd : shield3bOutJointGeo.src.domain = 2 ^ 20 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 20 _ _ p hp
    | jointW2 =>
      have hd : shield3bOutJointGeo.later.w2.domain = 2 ^ 18 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 18 _ _ p hp
    | jointW3 =>
      have hd : shield3bOutJointGeo.later.w3.domain = 2 ^ 14 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 14 _ _ p hp
    | jointW4 =>
      have hd : shield3bOutJointGeo.later.w4.domain = 2 ^ 15 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 15 _ _ p hp
    | jointBaseMask =>
      have hd : shield3bOutJointGeo.later.w4.domain = 2 ^ 15 := by decide
      dsimp only [jOpenedCols] at hp; rw [hd] at hp
      exact decodeChIdx_lt 15 _ _ p hp

/-- Every one of the 33 endpoint PCS and segment mask trees opens exactly `256` columns. -/
theorem jOpenedCols_ep_length (v : ℕ → Dig) (ep : JEndpointMTreeId) :
    (jOpenedCols v (.inl ep)).length = 256 := by
  cases ep with
  | te => exact idxOf_length _ _ _ (by simp [shdP_epPrm])
  | inA => exact idxOf_length _ _ _ (by simp [shdP_stgPrm])
  | inH => exact idxOf_length _ _ _ (by simp [shdP_stgPrm])
  | outA => exact idxOf_length _ _ _ (by simp [shdP_stgPrm])
  | outH => exact idxOf_length _ _ _ (by simp [shdP_stgPrm])
  | segM s =>
    dsimp only [jOpenedCols]
    split_ifs <;> exact idxOf_length _ _ _ (by simp [mQ])

end AcceptsAndCols

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxCol (j : ℕ) (w s : UInt8) : Column :=
  ⟨j, [Fp.new (UInt64.ofNat w.toNat)], fxDig s, [fxDig 1, fxDig 2]⟩
private def fxGrp : Group := ⟨16, ⟨2, 1, 2⟩⟩

theorem b1ShapeIndep_fixture :
    ((groupPackPure fxGrp (List.replicate 16 1 ++ [fxCol 0 3 10, fxCol 2 4 11].flatMap encColumn)).isOk =
      (groupPackPure fxGrp (List.replicate 16 2 ++ [fxCol 0 7 20, fxCol 2 8 21].flatMap encColumn)).isOk) ∧
    (jOpenedCols (fun _ => zeroDig) (.inl .te)).length = 256 ∧
    (jOpenedCols (fun _ => zeroDig) (.inr .jointSrc)).length = 275 ∧
    (groupPackPure fxGrp (List.replicate 15 1 ++ [fxCol 0 3 10, fxCol 2 4 11].flatMap encColumn)).isOk = false := by
  have hlim : groupBound fxGrp = .ok 224 := by decide
  have hw : ∀ (w₁ w₂ s₁ s₂ : UInt8), ∀ c ∈ [fxCol 0 w₁ s₁, fxCol 2 w₂ s₂],
      c.j < 2 ^ fxGrp.columns.depth ∧ c.col.length = fxGrp.columns.rows ∧
      c.path.length = fxGrp.columns.depth ∧ ∀ w ∈ c.col, w.v < P64 := by
    intro w₁ w₂ s₁ s₂ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      refine ⟨by simp [fxCol, fxGrp], rfl, rfl, fun w hw' => ?_⟩ <;>
      · simp only [fxCol, List.mem_singleton] at hw'
        subst hw'
        exact UInt64.lt_iff_toNat_lt.mpr (B1PackRes.fp_new_lt _)
  have hgp := (groupPackPure_shape_eq fxGrp 224 hlim (by decide) (by decide)
    (clear₁ := List.replicate 16 1) (clear₂ := List.replicate 16 2)
    (by simp [fxGrp]) (by simp [fxGrp])
    (cols₁ := [fxCol 0 3 10, fxCol 2 4 11]) (cols₂ := [fxCol 0 7 20, fxCol 2 8 21])
    rfl rfl rfl (hw 3 4 10 11) (hw 7 8 20 21)).1
  have hjntLen : (jOpenedCols (fun _ => zeroDig) (.inr .jointSrc)).length = 275 :=
    decodeChIdx_length _ _ _ (by simp [shield3bOutJointGeo])
  have hfail : (groupPackPure fxGrp (List.replicate 15 1 ++ [fxCol 0 3 10, fxCol 2 4 11].flatMap encColumn)).isOk = false := by
    decide +kernel
  exact ⟨hgp, jOpenedCols_ep_length (fun _ => zeroDig) .te, hjntLen, hfail⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 16
  honestAccepts n :=
    ((groupPackPure fxGrp (List.replicate n 1 ++ [fxCol 0 3 10, fxCol 2 4 11].flatMap encColumn)).isOk =
      (groupPackPure fxGrp (List.replicate n 2 ++ [fxCol 0 7 20, fxCol 2 8 21].flatMap encColumn)).isOk) ∧
    (jOpenedCols (fun _ => zeroDig) (.inl .te)).length = 256 ∧
    (jOpenedCols (fun _ => zeroDig) (.inr .jointSrc)).length = 275 ∧
    (groupPackPure fxGrp (List.replicate (n - 1) 1 ++ [fxCol 0 3 10, fxCol 2 4 11].flatMap encColumn)).isOk = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(16 : ℕ), rfl, b1ShapeIndep_fixture⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep
