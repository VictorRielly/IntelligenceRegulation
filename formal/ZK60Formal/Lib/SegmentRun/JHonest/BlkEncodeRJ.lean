/-
Order b3 (d) of the J8 lane record, part 1: **the leaf-rule block writer accepts what the corrected block prover
writes** (twins of `BlockEncodeHonest.encodeInstalledJBlock_total`, `maskRetained_maskFrom`, `blk_encode_ok` and
`BlockTowerSize.firstDecode_length_le`, `towerStep_decode`, `towerStep_length` at any leaf rule).

1. `MaskRetainedR`, **`encodeInstalledJBlockR_total`**: `LeafRuleRun.encodeInstalledJBlockR lr` succeeds on a frame
   whose slots have the geometry's shape, whose `M` opening is a consistent leaf-rule tree's columns at in-range
   positions under the frame's mask root (`packMaskR lr` through `TowerPackR2.pack_totalR`), whose tower is nonempty
   and at most the cap.
2. `maskRetainedR_bMaskR`: the honest leaf-rule `M` opening is retained under the leaf-rule root of the mask table
   (`InTreeRJ.honestTreeR`, `bMaskR_columns`, `rootOfR_eq_treeOfR`).
3. `firstDecodeR_length_le`, `towerStepR_decode`, **`towerStepR_length`**: an accepted rule-`lr` block tower is
   nonempty and bounded by `BlockTowerSize.towerJMax` (`≤ blockTowerCap`).
4. `jPkR_geom`; **`blk_encode_okR`**: at the rule-`lr` block record (`LeafRuleProver.blockVerifierR lr` over
   `LeafRuleExec.jPkR lr`) the leaf-rule writer accepts the frame the corrected prover assembles: slots read by an
   accepting `jBlockSlots`, the leaf-rule `M` opener's output, the tower `towerStepR lr` accepted.

Premises: only the producer's own successful steps. No honest opening goes through `checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule the rule-`lr` block record's geometry is J's installed
block geometry and meets the writer's closed facts (ceiling, slot/term count, retained mask extent); failure control:
the rule-`lr` writer refuses a frame with an empty tower.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWireRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InTreeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlockEncodeHonest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlkEncodeRJ

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Blk (JFrame jLimit jValidates runHeader runTrailer)
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo FirstRungP decodeTower)
open ZK60.HonestOpen (MTable mTab)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerStepR towerVerifyR jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR rootOfR bMaskR maskFromR maskRootOfR firstDecodeR
  blockVerifierR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (packMaskR encodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR native_length_eqR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (pack_totalR)
open ZK60.Lib.SegmentRun.JHonest.BlockEncodeHonest (SlotsShaped jBlkGeom jBlk_ceil jBlk_gt jBlk_ext jBlk_consts
  jBlockSlots_shape jPk_geom)
open ZK60.Lib.SegmentRun.JHonest.BlockTowerSize (rdTake_eq rdDig_at_most rdFold_at_most rdMany_len payloadExtent_le
  firstMax towerJMax towerJMax_le_cap decodeTower_length_le)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private encSlots_length_aux from ZK60Formal.HonestShieldCore

/-! ## 1. The generic leaf-rule block writer -/

/-- **The block's retained `M` opening at rule `lr`**: the columns of a consistent leaf-rule tree at the geometry's
count of in-range positions, the frame's mask root the tree's top. -/
def MaskRetainedR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (root : Dig) (cols : List Column) : Prop :=
  ∃ (T : ConsistentTreeR lr H tag (BlockWire.maskColumns g)) (positions : List ℕ),
    positions.length = g.maskChecks ∧ (∀ j ∈ positions, j < 2 ^ g.maskPath) ∧
    cols = positions.map T.colOf ∧ root = T.treeOf g.maskPath 0

private theorem dig_lenR (x : Dig) : x.toList.length = 32 := x.2

/-- **The leaf-rule block writer succeeds** on a frame of the geometry's slot shape, a retained leaf-rule `M` opening
and a nonempty tower within the cap. -/
theorem encodeInstalledJBlockR_total (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (k : Fin blocks)
    (f : JFrame) (binding start endTag : Dig) (lim : ℕ)
    (hceil : runHeader + 3 * 32 + g.slotsLen + g.maskLen + BlockWire.blockTowerCap + 8 + runTrailer ≤ g.ceiling)
    (hgt : g.slots.length = g.terms.length) (hsl : f.slots.length = g.slots.length) (hsh : SlotsShaped g f.slots)
    (hq : f.maskOpen.q.length = g.maskVec) (hp : f.maskOpen.prox.length = g.maskVec)
    (hM : MaskRetainedR lr H tag g f.maskRoot f.maskOpen.columns) (hdom : 2 ^ g.maskPath ≤ g.maskDom)
    (hext : BlockWire.retainedMaskExtent g = .ok lim) (h32 : lim < 2 ^ 32)
    (htw : 0 < f.tower.length ∧ f.tower.length ≤ BlockWire.blockTowerCap) :
    ∃ bytes, encodeInstalledJBlockR lr H tag g true k f binding start endTag = .ok bytes := by
  obtain ⟨T, positions, hlen, hB, hcols, hroot⟩ := hM
  have hext' : OutWire.jOutColumnsLimit (BlockWire.maskColumns g).count (BlockWire.maskColumns g).rows
      (BlockWire.maskColumns g).depth = .ok lim := hext
  obtain ⟨compact, hpack, hcl, -⟩ := pack_totalR T positions hext' hlen hB
  have hlimEq : lim = g.maskChecks * (8 + (8 * g.mRows + 32) + 32 * g.maskPath) :=
    (jOutColumnsLimit_val _ _ _ lim hext').2
  have hnat : (f.maskOpen.columns.flatMap encColumn).length = lim := by
    rw [hcols, native_length_eqR T positions hB, hlen, hlimEq]
    rfl
  have hpack' : packR lr H tag (BlockWire.maskColumns g) f.maskRoot
      (f.maskOpen.columns.flatMap encColumn) = .ok compact := by
    rw [hroot, hcols]
    exact hpack
  have hPM : packMaskR lr H tag g f.maskRoot f.maskOpen =
      .ok (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox ++ leBytes 4 compact.length ++ compact) := by
    unfold packMaskR
    rw [hext]
    dsimp only [Bind.bind, Except.bind]
    rw [ite_eq_right (fun h => h hnat), hpack']
    dsimp only
    rw [ite_eq_right (by omega)]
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
  unfold encodeInstalledJBlockR
  dsimp only
  rw [hLimit]
  dsimp only [Bind.bind, Except.bind]
  rw [ite_eq_right hcond, hPM]
  dsimp only
  split
  · rename_i hbad
    exfalso
    have hjm : ZK60.J.Blk.jMagic.length = 8 := rfl
    simp only [List.length_append, hjm, dig_lenR, le64_length, leBytes_length, HonestShield.encFp2s_length,
      hSlotsLen, hq, hp] at hbad
    unfold runHeader runTrailer Geom.maskLen at hbad
    have hr : g.maskChecks * (8 + g.mRows * 8 + 32 + g.maskPath * 32) = lim := by rw [hlimEq]; ring
    omega
  · exact ⟨_, rfl⟩

/-! ## 2. The honest leaf-rule `M` opening is retained -/

section Mask

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The honest leaf-rule `M` opening is a retained mask opening** under the leaf-rule root of the mask table, for
any block geometry reading `mQ` columns of `2S + 4` words at depth `12`. -/
theorem maskRetainedR_bMaskR (g : Geom) (S : ℕ) (M : MTable) (fs : List Block.MaskFunctional) (t : Tr)
    (hcount : g.maskChecks = mQ) (hrows : g.mRows = 2 * S + 4) (hdepth : g.maskPath = 12) :
    MaskRetainedR lr H tag g (maskRootOfR lr H tag S M) (bMaskR lr H tag U hbij M S fs t).1.columns := by
  obtain ⟨idx, hl, hlt, hcols⟩ := InTreeRJ.bMaskR_columns lr H tag U hbij M S fs t
  have hcan : ∀ j, ∀ x ∈ (mTab S (cosetPt (rootFp 12)) M).cols j, x.Canon :=
    fun j => ZK60.HonestOpen.mCol_canon S _ M j
  have hrw : ∀ j, ((mTab S (cosetPt (rootFp 12)) M).cols j).length = (BlockWire.maskColumns g).rows :=
    fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm
  refine ⟨InTreeRJ.honestTreeR lr H tag (mTab S (cosetPt (rootFp 12)) M) (BlockWire.maskColumns g) hcan hrw, idx,
    by rw [hl, hcount], ?_, ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (InTreeRJ.honestColR lr H tag 12 _) idx = List.map (InTreeRJ.honestColR lr H tag g.maskPath _) idx
    rw [hdepth]
  · have h12 : maskRootOfR lr H tag S M = rootOfR lr H tag g.maskPath (mTab S (cosetPt (rootFp 12)) M) := by
      show rootOfR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M) = _
      rw [hdepth]
    rw [h12]
    exact InTreeRJ.rootOfR_eq_treeOfR lr H tag _ (BlockWire.maskColumns g) hcan hrw

end Mask

/-! ## 3. The rule-`lr` block tower's length -/

private theorem obind_someR {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

private theorem guard_someR {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · rw [guard, ite_eq_right hp] at h
    cases h

/-- Twin of `BlockTowerSize.firstDecode_length_le` at the leaf-rule compact first-rung decoder. -/
theorem firstDecodeR_length_le (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) (p : FirstRungP)
    (h : firstDecodeR lr H tags G aRoot hRoot bytes = some p) : bytes.length ≤ firstMax G := by
  unfold firstDecodeR at h
  obtain ⟨_, -, h⟩ := obind_someR h
  obtain ⟨⟨m, r1⟩, h1, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_someR h
  obtain ⟨⟨w2, r2⟩, h2, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨⟨f, r3⟩, h3, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨⟨header, r4⟩, h4, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨⟨ps, nr⟩, h5, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_someR h
  obtain ⟨⟨pA, r5⟩, h6, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨⟨pH, r6⟩, h7, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨_, hg, -⟩ := obind_someR h
  have hr6 : r6 = [] := guard_someR hg
  subst hr6
  have a1 := (rdTake_eq 8 bytes m r1 h1).2
  have a2 := rdDig_at_most r1 w2 r2 h2
  have a3 := rdFold_at_most G.k r2 f r3 h3
  have a4 := (rdTake_eq _ r3 header r4 h4).2
  have hps := rdMany_len _ G.a.checks header ps nr h5
  have a6 := (rdTake_eq _ r4 pA r5 h6).2
  have a7 := (rdTake_eq _ r5 pH [] h7).2
  have pa := payloadExtent_le G.a ps
  have ph := payloadExtent_le G.h ps
  rw [hps] at pa ph
  simp only [List.length_nil] at a7
  unfold firstMax
  omega

/-- What `towerStepR lr` reads: an accepting step decoded its tower wire with the first rung's own decoder. -/
theorem towerStepR_decode {SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig) (J : ZK60.J.Blk.JParams SrcC FP)
    (aRoot hRoot : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8) (t e : Tr)
    (h : towerStepR lr H J aRoot hRoot ac hc bytes t = some e) :
    ∃ sc res, decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes = some res := by
  unfold towerStepR at h
  obtain ⟨⟨hs, bal⟩, -, h⟩ := obind_someR h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_someR h
  obtain ⟨sc, -, h⟩ := obind_someR h
  unfold towerVerifyR at h
  obtain ⟨res, hd, -⟩ := obind_someR h
  exact ⟨sc, res, hd⟩

/-- **An accepted rule-`lr` block tower is nonempty and bounded by the public shapes** (twin of
`BlockTowerSize.towerStep_length`). -/
theorem towerStepR_length (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (P : Block.BlockParams)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t e : Tr)
    (h : towerStepR lr H (blockVerifierR lr H tags key nttLog P readClaims) aRoot hRoot ac hc bytes t = some e) :
    0 < bytes.length ∧ bytes.length ≤ towerJMax key nttLog := by
  obtain ⟨sc, res, hd⟩ := towerStepR_decode lr H _ aRoot hRoot ac hc bytes t e h
  have hb := decodeTower_length_le ZK60.J.Blk.laterV2
    (firstDecodeR lr H tags (TowerBackend.blockFirstGeometry key nttLog) aRoot hRoot) _
    (fun x p hx => firstDecodeR_length_le lr H tags _ aRoot hRoot x p hx) bytes res hd
  unfold towerJMax
  omega

/-! ## 4. The writer at the rule-`lr` block record on what the corrected prover writes -/

/-- **The leaf rule does not change the block geometry**: the rule-`lr` record's is J's installed block geometry. -/
theorem jPkR_geom (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).geom = jBlkGeom :=
  (ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_geomV1 lr tag ioIn ioOut co Rp k).trans
    (jPk_geom tag ioIn ioOut co Rp k)

/-- **The leaf-rule block writer accepts the frame the corrected block prover writes** at the rule-`lr` block record:
slots read by an accepting `jBlockSlots` (as many as the geometry has slots), the leaf-rule `M` opener's output at the
frame's mask root, and the tower `towerStepR lr` accepted. -/
theorem blk_encode_okR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tags : Role → MTag) (key : Dig) (nttLog ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
    (k : Fin blocks) (M : MTable) (c : Core) (tS : Tr) (fs : List Block.MaskFunctional) (tM : Tr)
    (maskProof : Block.MaskOpening) (csA csH : List Block.ZClaim) (tb : List UInt8) (tA ending : Tr)
    (binding start endTag : Dig)
    (hn : c.slots.length = (jPkR lr tag ioIn ioOut co Rp k.val).geom.slots.length)
    (hJS : ∃ x, ZK60.J.Blk.jBlockSlots H
      (blockVerifierR lr H tags key nttLog (jPkR lr tag ioIn ioOut co Rp k.val) readClaims) k.val c tS = .ok x)
    (hMask : maskFromR lr H tag U hbij 23 M c.maskRoot fs tM = .ok maskProof)
    (hTw : towerStepR lr H (blockVerifierR lr H tags key nttLog (jPkR lr tag ioIn ioOut co Rp k.val) readClaims)
      c.aRoot c.hRoot csA csH tb tA = some ending) :
    ∃ bytes, encodeInstalledJBlockR lr H tag
      (blockVerifierR lr H tags key nttLog (jPkR lr tag ioIn ioOut co Rp k.val) readClaims).P.geom
      (blockVerifierR lr H tags key nttLog (jPkR lr tag ioIn ioOut co Rp k.val) readClaims).revision2
      k ⟨c.aRoot, c.hRoot, c.maskRoot, c.slots, maskProof, tb⟩ binding start endTag = .ok bytes := by
  obtain ⟨x, hJS⟩ := hJS
  have hg := jPkR_geom lr tag ioIn ioOut co Rp k.val
  have hsh := jBlockSlots_shape H _ k.val c tS x hJS
  obtain ⟨-, ⟨hq, hp, -, -⟩, -, -⟩ := OpenerLawsRJ.maskFromR_laws lr H tag U hbij 23 M c.maskRoot fs tM maskProof hMask
  obtain ⟨hroot, hmp⟩ := OpenerLawsRJ.maskFromR_okJ lr H tag U hbij 23 M c.maskRoot fs tM maskProof hMask
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := jBlk_consts
  have hMR : MaskRetainedR lr H tag jBlkGeom c.maskRoot maskProof.columns := by
    rw [← hroot, hmp]
    exact maskRetainedR_bMaskR lr H tag U hbij jBlkGeom 23 M fs tM hc1 hc2 hc3
  have htw := towerStepR_length lr H tags key nttLog _ readClaims _ _ csA csH tb tA ending hTw
  have hcap := towerJMax_le_cap key nttLog
  change ∃ bytes, encodeInstalledJBlockR lr H tag (jPkR lr tag ioIn ioOut co Rp k.val).geom true k
    ⟨c.aRoot, c.hRoot, c.maskRoot, c.slots, maskProof, tb⟩ binding start endTag = .ok bytes
  change SlotsShaped (jPkR lr tag ioIn ioOut co Rp k.val).geom c.slots at hsh
  rw [hg] at hsh hn ⊢
  exact encodeInstalledJBlockR_total lr H tag jBlkGeom k _ binding start endTag 210944 jBlk_ceil jBlk_gt hn hsh
    (hq.trans hc5.symm) (hp.trans hc5.symm) hMR hc4 jBlk_ext (by decide) ⟨htw.1, htw.2.trans hcap⟩

/-! ## Non-vacuity -/

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxH (q : HIn) : Dig := fxDig (q.msg.headD 0 * 11 + q.msg[32]?.getD 0 * 23)
private def fxGeom : Geom := ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 2 ^ 22⟩
private def fxFrame (tower : List UInt8) : JFrame :=
  ⟨fxDig 21, fxDig 22, fxDig 23, [⟨Fp2.one, [], [Fp2.zero]⟩], ⟨[Fp2.one], [Fp2.zero], [⟨0, [Fp.new 5], fxDig 19, []⟩]⟩,
    tower⟩

/-- Failure control: the rule-`lr` writer refuses an empty tower (its shape check, before the `M` opening). -/
theorem writerR_refuses_empty_tower :
    encodeInstalledJBlockR lrV2 fxH MTag.legacy fxGeom true ⟨0, by decide⟩ (fxFrame []) (fxDig 11) (fxDig 12)
      (fxDig 13) = .error "joint compact block opening shape" := by decide +kernel

/-- Non-vacuity. Fixture: a frame; premise: it is the empty-tower fixture frame; conclusion: at every rule the rule-`lr`
block record's geometry is J's installed block geometry and that geometry meets the writer's closed facts (the
ceiling, the slot and term counts, the retained mask extent `210,944 < 2^32`), and (failure control) the v2 writer
refuses the fixture frame. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JFrame
  premises f := f = fxFrame []
  honestAccepts f := (∀ (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
      (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ),
      (jPkR lr tag ioIn ioOut co Rp k).geom = jBlkGeom) ∧
    runHeader + 3 * 32 + jBlkGeom.slotsLen + jBlkGeom.maskLen + BlockWire.blockTowerCap + 8 + runTrailer ≤
      jBlkGeom.ceiling ∧ jBlkGeom.slots.length = jBlkGeom.terms.length ∧
    BlockWire.retainedMaskExtent jBlkGeom = .ok 210944 ∧
    ∃ e, encodeInstalledJBlockR lrV2 fxH MTag.legacy fxGeom true ⟨0, by decide⟩ f (fxDig 11) (fxDig 12) (fxDig 13) =
      .error e

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxFrame [], rfl, jPkR_geom, jBlk_ceil, jBlk_gt, jBlk_ext, ⟨_, writerR_refuses_empty_tower⟩⟩

end ZK60.Lib.SegmentRun.JHonest.BlkEncodeRJ
