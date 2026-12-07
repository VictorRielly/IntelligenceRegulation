/-
The installed block writer (`BlockWire.encodeInstalledJBlock`) succeeds on what the installed block producer writes.

Route (b) for the block writer clause of `InstalledCover28Base.HonestSampleDetOk.hBlkDet` (FINDING 2: that clause asks
the writer to succeed at EVERY mask opening, which cannot hold). Here the writer's success is PROVED for the frame the
producer actually assembles (`OwnedBlock.prove`):

1. `encodeInstalledJBlock_total`: the writer succeeds on a frame whose slots have the geometry's shape, whose `M`
   opening is a consistent tree's columns at in-range positions under the frame's mask root (`MaskRetained`), whose
   tower is nonempty and at most `blockTowerCap`, when the geometry's ceiling admits the frame and the retained mask
   extent is below `2^32`.
2. `jSlotsLoop_shape`: every slot proof an accepting block slot loop read has the block geometry's shape.
3. `maskRetained_maskFrom`: the installed `M` opener's output is a retained mask opening under the root it opened.
4. `blk_encode_ok`: at J's installed block geometry (`jBlkGeom`, closed facts by evaluation) the writer accepts the
   frame `OwnedBlock.prove` writes: slots read by the accepting `jBlockSlots`, the `M` opener's output, the tower the
   compact step accepted (`BlockTowerSize.towerStep_length`, `towerJMax_le_cap`).

Premises: none about a proof object other than the producer's own successful steps (the slot loop it ran, the opener
it called, the tower it checked). Non-vacuity: `BlockWire`'s fixture frame meets the generic premises; failure
fixture: a tower above the cap is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockTowerSize
import ZK60Formal.Lib.SegmentRun.JHonest.HonestGroups
import ZK60Formal.Lib.SegmentRun.JHonest.SlotWireShape
import ZK60Formal.JRunInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockEncodeHonest

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Blk (JFrame jLimit jValidates runHeader runTrailer)
open ZK60.Lib.SegmentRun.JHonest.PackTotal (ConsistentTree pack_total)
open private packMask from ZK60Formal.Lib.SegmentRun.JHonest.BlockWire
open private native_length_eq jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private encSlots_length_aux from ZK60Formal.HonestShieldCore
open ZK60.HonestOpen (MTable mTab rootOf)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge (honestTree honestCol rootOf_eq_treeOf)

/-! ## 1. The generic block writer -/

/-- **The block's retained `M` opening**: the columns of a consistent tree at the geometry's count of in-range
positions, the frame's mask root the tree's top. -/
def MaskRetained (H : HIn → Dig) (tag : MTag) (g : Geom) (root : Dig) (cols : List Column) : Prop :=
  ∃ (T : ConsistentTree H tag (BlockWire.maskColumns g)) (positions : List ℕ),
    positions.length = g.maskChecks ∧ (∀ j ∈ positions, j < 2 ^ g.maskPath) ∧
    cols = positions.map T.colOf ∧ root = T.treeOf g.maskPath 0

private theorem dig_len (x : Dig) : x.toList.length = 32 := x.2

/-- The slot shape the writer checks, at slot `i` of the geometry. -/
def SlotsShaped (g : Geom) (slots : List SlotProof) : Prop :=
  ∀ (i : ℕ) (p : SlotProof), slots[i]? = some p →
    p.rounds.length = (g.slots.getD i (0, 0, 0)).1 + (g.slots.getD i (0, 0, 0)).2.1 ∧
      (∀ rd ∈ p.rounds, rd.length = (g.slots.getD i (0, 0, 0)).2.2 + 1) ∧ p.terms.length = g.terms.getD i 0

/-- **The installed block writer succeeds** on a frame of the geometry's slot shape, a retained `M` opening and a
nonempty tower within the cap. -/
theorem encodeInstalledJBlock_total (H : HIn → Dig) (tag : MTag) (g : Geom) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (lim : ℕ)
    (hceil : runHeader + 3 * 32 + g.slotsLen + g.maskLen + BlockWire.blockTowerCap + 8 + runTrailer ≤ g.ceiling)
    (hgt : g.slots.length = g.terms.length) (hsl : f.slots.length = g.slots.length) (hsh : SlotsShaped g f.slots)
    (hq : f.maskOpen.q.length = g.maskVec) (hp : f.maskOpen.prox.length = g.maskVec)
    (hM : MaskRetained H tag g f.maskRoot f.maskOpen.columns) (hdom : 2 ^ g.maskPath ≤ g.maskDom)
    (hext : BlockWire.retainedMaskExtent g = .ok lim) (h32 : lim < 2 ^ 32)
    (htw : 0 < f.tower.length ∧ f.tower.length ≤ BlockWire.blockTowerCap) :
    ∃ bytes, BlockWire.encodeInstalledJBlock H tag g true k f binding start endTag = .ok bytes := by
  obtain ⟨T, positions, hlen, hB, hcols, hroot⟩ := hM
  have hext' : OutWire.jOutColumnsLimit (BlockWire.maskColumns g).count (BlockWire.maskColumns g).rows
      (BlockWire.maskColumns g).depth = .ok lim := hext
  obtain ⟨compact, hpack, hcl, -⟩ := pack_total T positions hext' hlen hB
  have hlimEq : lim = g.maskChecks * (8 + (8 * g.mRows + 32) + 32 * g.maskPath) :=
    (jOutColumnsLimit_val _ _ _ lim hext').2
  have hnat : (f.maskOpen.columns.flatMap encColumn).length = lim := by
    rw [hcols, native_length_eq T positions hB, hlen, hlimEq]
    rfl
  have hpack' : RetainedFrontier.pack H tag (BlockWire.maskColumns g) f.maskRoot
      (f.maskOpen.columns.flatMap encColumn) = .ok compact := by
    rw [hroot, hcols]
    exact hpack
  have hPM : packMask H tag g f.maskRoot f.maskOpen =
      .ok (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox ++ leBytes 4 compact.length ++ compact) := by
    unfold packMask
    rw [hext]
    dsimp only [Bind.bind, Except.bind]
    rw [ite_eq_right (fun h => h hnat), hpack']
    dsimp only
    rw [ite_eq_right (by omega)]
  -- the writer's shape check
  have hv : jValidates g BlockWire.blockTowerCap f = true := by
    unfold jValidates
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    and_intros
    · exact hsl
    · intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
      obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp h2
      have e3 : g.slots.getD i (0, 0, 0) = x.2.1 := by rw [List.getD_eq_getElem?_getD, h3, Option.getD_some]
      have e4 : g.terms.getD i 0 = x.2.2 := by rw [List.getD_eq_getElem?_getD, h4, Option.getD_some]
      obtain ⟨a1, a2, a3⟩ := hsh i x.1 h1
      rw [e3] at a1 a2
      rw [e4] at a3
      exact ⟨⟨a1, a2⟩, a3⟩
    · exact hq
    · exact hp
    · rw [hcols, List.length_map, hlen]
    · intro c hc
      rw [hcols] at hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      have hjd := hB j hj
      refine ⟨⟨?_, T.col_rows j hjd⟩, ?_⟩
      · rw [T.col_j j hjd]
        omega
      · rw [T.col_path j hjd, List.length_map, List.length_range]
        rfl
    · have hne : f.tower ≠ [] := List.ne_nil_of_length_pos htw.1
      simp [hne]
    · exact htw.2
  have hLimit : jLimit g blocks (k.val + 1) true BlockWire.blockTowerCap =
      .ok (runHeader + 3 * 32 + g.slotsLen + g.maskLen + BlockWire.blockTowerCap + 8 + runTrailer) := by
    unfold jLimit
    rw [ite_eq_right (by
      intro hc
      rcases hc with hc | hc
      · exact hc ⟨by omega, Nat.succ_le_of_lt k.2⟩
      · cases hc), ite_eq_right (Nat.not_lt.mpr hceil)]
  have hSlotsLen : (f.slots.flatMap encSlot).length = g.slotsLen :=
    encSlots_length_aux f.slots g.slots g.terms hsl hgt (fun i p s t hp hs ht => by
      obtain ⟨a1, a2, a3⟩ := hsh i p hp
      have es : g.slots.getD i (0, 0, 0) = s := by rw [List.getD_eq_getElem?_getD, hs, Option.getD_some]
      have et : g.terms.getD i 0 = t := by rw [List.getD_eq_getElem?_getD, ht, Option.getD_some]
      rw [es] at a1 a2
      rw [et] at a3
      exact ⟨a1, a2, a3⟩)
  have hcond : ¬ ((decide (g.slots.length ≠ g.terms.length) || !jValidates g BlockWire.blockTowerCap f) = true) := by
    simp [hgt, hv]
  unfold BlockWire.encodeInstalledJBlock
  dsimp only
  rw [hLimit]
  dsimp only [Bind.bind, Except.bind]
  rw [ite_eq_right hcond, hPM]
  dsimp only
  split
  · rename_i hbad
    exfalso
    have hjm : ZK60.J.Blk.jMagic.length = 8 := rfl
    simp only [List.length_append, hjm, dig_len, le64_length, leBytes_length, HonestShield.encFp2s_length,
      hSlotsLen, hq, hp] at hbad
    unfold runHeader runTrailer Geom.maskLen at hbad
    have hr : g.maskChecks * (8 + g.mRows * 8 + 32 + g.maskPath * 32) = lim := by rw [hlimEq]; ring
    omega
  · exact ⟨_, rfl⟩

/-! ## 2. The producer's slots and `M` opening -/

section Producer

variable (H : HIn → Dig)

/-- **Every slot proof an accepting block slot loop read has the block geometry's shape at its index.** -/
theorem jSlotsLoop_shape (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (s : ℕ) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (x : List SlotRec × Acc × List (Lane × TermClaim) × Tr),
      ZK60.J.Blk.jSlotsLoop H P k b g a recs s sps acc ios t = .ok x →
      ∀ (i : ℕ) (p : SlotProof), sps[i]? = some p →
        p.rounds.length = (slotShape P (s + i)).1 + (slotShape P (s + i)).2.1 ∧
          (∀ rd ∈ p.rounds, rd.length = (slotShape P (s + i)).2.2 + 1) ∧ p.terms.length = slotTerms P (s + i)
  | [], _, _, _, _, _, _, _ => fun i p hp => by simp at hp
  | sp :: sps, recs, s, acc, ios, t, x, h => by
    unfold ZK60.J.Blk.jSlotsLoop at h
    split at h
    · cases h
    · rename_i r acc' new t' hstep
      intro i p hp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        unfold ZK60.J.Blk.jSlotStep at hstep
        obtain ⟨u, -, hstep⟩ := ex_bind_ok hstep
        obtain ⟨⟨r0, a0, t0⟩, hsl, -⟩ := ex_bind_ok hstep
        exact SlotWireShape.slotStep_shape H P s _ sp acc t r0 a0 t0 hsl
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        have ih := jSlotsLoop_shape P k b g a sps _ (s + 1) acc' (ios ++ new) t' x h i p hp
        rw [show s + 1 + i = s + (i + 1) by omega] at ih
        exact ih

/-- **The slots an accepting `jBlockSlots` read have the block geometry's shape.** -/
theorem jBlockSlots_shape {SrcC FP : Type} (J : ZK60.J.Blk.JParams SrcC FP) (k : ℕ) (core : Core) (t : Tr)
    (x : (Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : ZK60.J.Blk.jBlockSlots H J k core t = .ok x) : SlotsShaped J.P.geom core.slots := by
  unfold ZK60.J.Blk.jBlockSlots at h
  dsimp only at h
  split at h
  · rename_i r hr
    intro i p hp
    have h0 := jSlotsLoop_shape H J.P k _ _ _ core.slots [] 0 {} [] _ r hr i p hp
    simp only [Nat.zero_add] at h0
    exact h0
  · cases h

variable (tag : MTag)

/-- **The installed `M` opener's output is a retained mask opening** under the root it opened, for any block geometry
reading `mQ` columns of `2S + 4` words at depth `12`. -/
theorem maskRetained_maskFrom {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (g : Geom) (S : ℕ) (M : MTable) (root : Dig)
    (fs : List Block.MaskFunctional) (t : Tr) (m : Block.MaskOpening)
    (hcount : g.maskChecks = mQ) (hrows : g.mRows = 2 * S + 4) (hdepth : g.maskPath = 12)
    (h : OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m) :
    MaskRetained H tag g root m.columns := by
  obtain ⟨hroot, rfl⟩ := OpenerLaws.maskFrom_ok H tag U hbij S M root fs t m h
  obtain ⟨idx, hl, hlt, hcols⟩ := HonestGroups.bMask_columns H tag U hbij M S fs t
  have hcan : ∀ j, ∀ x ∈ (mTab S (cosetPt (rootFp 12)) M).cols j, x.Canon :=
    fun j => ZK60.HonestOpen.mCol_canon S _ M j
  have hrw : ∀ j, ((mTab S (cosetPt (rootFp 12)) M).cols j).length = (BlockWire.maskColumns g).rows :=
    fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm
  refine ⟨honestTree H tag (mTab S (cosetPt (rootFp 12)) M) (BlockWire.maskColumns g) hcan hrw, idx,
    by rw [hl, hcount], ?_, ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestCol H tag 12 _) idx = List.map (honestCol H tag g.maskPath _) idx
    rw [hdepth]
  · rw [← hroot]
    calc OpeningBackends.maskRootOf H tag S M = rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) M) := rfl
      _ = rootOf H tag g.maskPath (mTab S (cosetPt (rootFp 12)) M) := by rw [hdepth]
      _ = _ := rootOf_eq_treeOf H tag _ (BlockWire.maskColumns g) hcan hrw

end Producer

/-! ## 3. J's installed block geometry -/

/-- **J's installed block geometry**: W16R2's Shieldstral slots and terms, `M` of `50` rows, no legacy opening. -/
def jBlkGeom : Geom :=
  { ZK60.Exec.Block.R13.geom W16R2.shieldSlots W16R2.shieldTerms 50 36 2504 9 2606 with
    blk := ⟨0, 0, ZK60.Exec.Block.Join.W16U1.Cover.covDimW16.encCols, ZK60.Exec.Block.Join.W16U1.Cover.covDimW16.path⟩,
    aGroups := 0, hGroups := 0 }

theorem jPk_geom (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (ZK60.J.Run.jPk tag ioIn ioOut co Rp k).geom = jBlkGeom := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut co Rp k
  rw [e]
  rfl

theorem jBlk_ceil :
    runHeader + 3 * 32 + jBlkGeom.slotsLen + jBlkGeom.maskLen + BlockWire.blockTowerCap + 8 + runTrailer ≤
      jBlkGeom.ceiling := by decide +kernel

theorem jBlk_gt : jBlkGeom.slots.length = jBlkGeom.terms.length := by decide +kernel

theorem jBlk_ext : BlockWire.retainedMaskExtent jBlkGeom = .ok 210944 := by decide +kernel

theorem jBlk_consts : jBlkGeom.maskChecks = mQ ∧ jBlkGeom.mRows = 2 * 23 + 4 ∧ jBlkGeom.maskPath = 12 ∧
    2 ^ jBlkGeom.maskPath ≤ jBlkGeom.maskDom ∧ jBlkGeom.maskVec = W16R2.maskVec := by decide +kernel

/-! ## 4. The writer at J on what the producer writes -/

/-- **The installed block writer accepts the frame the installed block producer writes**: slots read by the producer's
accepting `jBlockSlots` (as many as the geometry has slots), the `M` opener's output at the frame's mask root, and the
tower the producer's compact step accepted. -/
theorem blk_encode_ok (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tags : ZK60.B6b.TowerExec.Role → MTag) (key : Dig) (nttLog ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option ZK60.B6b.TowerExec.BlockSrc)
    (k : Fin blocks) (M : MTable) (c : Core) (tS : Tr) (fs : List Block.MaskFunctional) (tM : Tr)
    (maskProof : Block.MaskOpening) (csA csH : List Block.ZClaim) (tb : List UInt8) (tA ending : Tr)
    (binding start endTag : Dig)
    (hn : c.slots.length = (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val).geom.slots.length)
    (hJS : ∃ x, ZK60.J.Blk.jBlockSlots H
      (TowerBackend.blockVerifier H tags key nttLog (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val) readClaims)
      k.val c tS = .ok x)
    (hMask : OpeningBackends.maskFrom H tag U hbij 23 M c.maskRoot fs tM = .ok maskProof)
    (hTw : ZK60.J.Blk.towerStep H
      (TowerBackend.blockVerifier H tags key nttLog (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val) readClaims)
      c.aRoot c.hRoot csA csH tb tA = some ending) :
    ∃ bytes, BlockWire.encodeInstalledJBlock H tag
      (TowerBackend.blockVerifier H tags key nttLog (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val) readClaims).P.geom
      (TowerBackend.blockVerifier H tags key nttLog (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val) readClaims).revision2
      k ⟨c.aRoot, c.hRoot, c.maskRoot, c.slots, maskProof, tb⟩ binding start endTag = .ok bytes := by
  obtain ⟨x, hJS⟩ := hJS
  have hg := jPk_geom tag ioIn ioOut co Rp k.val
  have hsh := jBlockSlots_shape H _ k.val c tS x hJS
  obtain ⟨-, ⟨hq, hp, -, -⟩, -, -⟩ := OpenerLaws.maskFrom_laws H tag U hbij 23 M c.maskRoot fs tM maskProof hMask
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := jBlk_consts
  have hMR := maskRetained_maskFrom H tag U hbij jBlkGeom 23 M c.maskRoot fs tM maskProof hc1 hc2 hc3 hMask
  have htw := BlockTowerSize.towerStep_length H tags key nttLog _ readClaims _ _ csA csH tb tA ending hTw
  have hcap := BlockTowerSize.towerJMax_le_cap key nttLog
  change ∃ bytes, BlockWire.encodeInstalledJBlock H tag (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val).geom true k
    ⟨c.aRoot, c.hRoot, c.maskRoot, c.slots, maskProof, tb⟩ binding start endTag = .ok bytes
  change SlotsShaped (ZK60.J.Run.jPk tag ioIn ioOut co Rp k.val).geom c.slots at hsh
  rw [hg] at hsh hn ⊢
  exact encodeInstalledJBlock_total H tag jBlkGeom k _ binding start endTag 210944 jBlk_ceil jBlk_gt hn hsh
    (hq.trans hc5.symm) (hp.trans hc5.symm) hMR hc4 jBlk_ext (by decide) ⟨htw.1, htw.2.trans hcap⟩

/-! ## 5. Non-vacuity and failure fixture -/

private def fDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fH (q : HIn) : Dig := fDig (q.msg.headD 0 * 11 + q.msg[32]?.getD 0 * 23)
private def fTag : MTag := MTag.legacy
private def fColumn : Column := ⟨0, [Fp.new 5], fDig 19, []⟩
private def fGeom : Geom := ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 2 ^ 22⟩
private def fTree : ConsistentTree fH fTag (BlockWire.maskColumns fGeom) :=
  InEncodeTotal.leafTree fH fTag fColumn 1 (by
    intro x hx
    simp only [fColumn, List.mem_singleton] at hx
    rw [hx]
    exact Fp.new_canon _) rfl rfl rfl
private def fFrame (tower : List UInt8) : JFrame :=
  ⟨fDig 21, fDig 22, fTree.treeOf 0 0, [⟨Fp2.one, [], [Fp2.zero]⟩], ⟨[Fp2.one], [Fp2.zero], [fColumn]⟩, tower⟩

/-- Failure fixture: an empty tower is refused by the writer's shape check. -/
theorem writer_refuses_empty_tower :
    BlockWire.encodeInstalledJBlock fH fTag fGeom true ⟨0, by decide⟩ (fFrame []) (fDig 11) (fDig 12) (fDig 13) =
      .error "joint compact block opening shape" := by decide +kernel

/-- The generic writer theorem's premises, at one frame. -/
def WriterPremises (f : JFrame) : Prop :=
  runHeader + 3 * 32 + fGeom.slotsLen + fGeom.maskLen + BlockWire.blockTowerCap + 8 + runTrailer ≤ fGeom.ceiling ∧
    fGeom.slots.length = fGeom.terms.length ∧ f.slots.length = fGeom.slots.length ∧ SlotsShaped fGeom f.slots ∧
    f.maskOpen.q.length = fGeom.maskVec ∧ f.maskOpen.prox.length = fGeom.maskVec ∧
    MaskRetained fH fTag fGeom f.maskRoot f.maskOpen.columns ∧ 2 ^ fGeom.maskPath ≤ fGeom.maskDom ∧
    BlockWire.retainedMaskExtent fGeom = .ok 48 ∧ 0 < f.tower.length ∧ f.tower.length ≤ BlockWire.blockTowerCap

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JFrame
  premises := WriterPremises
  honestAccepts f :=
    ∃ bytes, BlockWire.encodeInstalledJBlock fH fTag fGeom true ⟨0, by decide⟩ f (fDig 11) (fDig 12) (fDig 13) = .ok bytes

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hsh : SlotsShaped fGeom (fFrame [42]).slots := by
    intro i p hp
    cases i with
    | zero =>
      simp only [fFrame, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      refine ⟨rfl, fun rd hrd => (by simp at hrd), rfl⟩
    | succ i => simp [fFrame] at hp
  have hM : MaskRetained fH fTag fGeom (fFrame [42]).maskRoot (fFrame [42]).maskOpen.columns :=
    ⟨fTree, [0], rfl, fun j hj => by
      simp only [List.mem_singleton] at hj
      subst hj
      decide, rfl, rfl⟩
  have hP : WriterPremises (fFrame [42]) :=
    ⟨by decide +kernel, rfl, rfl, hsh, rfl, rfl, hM, by decide, by decide +kernel, by decide, by decide⟩
  refine ⟨fFrame [42], hP, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hP
  exact encodeInstalledJBlock_total fH fTag fGeom ⟨0, by decide⟩ _ (fDig 11) (fDig 12) (fDig 13) 48 h1 h2 h3 h4 h5
    h6 h7 h8 h9 (by decide) ⟨h10, h11⟩

end ZK60.Lib.SegmentRun.JHonest.BlockEncodeHonest
