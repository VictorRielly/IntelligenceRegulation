/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), blocks: **the block wire round trip at any leaf rule.**

The twins of `BlockWire.decodeInstalledJBlock_of_encode` (with its private `restorePackedMask` / `jointMaskTower_read`
and the `PackedMaskFits` cap) and of `EmittedBlockStep.packedMaskFits` at the leaf-rule block writer and reader
(`LeafRuleRun.encodeInstalledJBlockR lr` / `decodeInstalledJBlockR lr`, whose `M` opening goes through
`LeafRuleRun.packMaskR lr` and `LeafRuleProver.expandR lr`). Each statement and proof is its original's with the
retained round trip and cap replaced by the tower lane's leaf-generic `TowerPackR2.expandR_of_packR` /
`pack_within_native_extentR`; the leaf-free private helpers of `BlockWire` are used as they are.

* `PackedMaskFitsR`, **`packedMaskFitsR`** (the cap holds for every successful leaf-rule pack);
* `restorePackedMaskR`, `jointMaskTower_readR`, **`decodeInstalledJBlockR_of_encode`**: an accepted leaf-rule block
  frame decodes back to its frame and end tag.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BlockFrameProps`' small block frame validates (the shape check the round
trip consumes); failure control: with an empty tower it does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR2
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFrameProps
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockWireRJ

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Blk (JFrame jMagic jLimit jValidates jDecode)
open ZK60.J.Blk (rdJHeader rdU32 rdRestore rdMaskTower rdJBody jCoreOf)
open ZK60.HonestShield (encFp2s_length)
open ZK60.Lib.SegmentRun.JHonest.BlockWire
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR expandR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (packMaskR encodeInstalledJBlockR decodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (expandR_of_packR pack_within_native_extentR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private len32_read jointHeader_read from ZK60Formal.Lib.SegmentRun.JHonest.BlockWire

/-- The reader's geometric cap for an actually packed M frontier.
Kept as a separate predicate to isolate the combinatorial size proof. -/
def PackedMaskFitsR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) : Prop :=
  ∀ lim packed, retainedMaskExtent g = .ok lim →
    packR lr H tag (maskColumns g) f.maskRoot (f.maskOpen.columns.flatMap encColumn) = .ok packed →
      packed.length ≤ lim

theorem restorePackedMaskR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) (chunk suffix : List UInt8)
    (hQ : f.maskOpen.q.length = g.maskVec) (hP : f.maskOpen.prox.length = g.maskVec)
    (hfit : PackedMaskFitsR lr H tag g f) (hp : packMaskR lr H tag g f.maskRoot f.maskOpen = .ok chunk) :
    rdRestore (2 * g.maskVec * 16) (retainedMaskExtent g) (expandR lr H tag (maskColumns g) f.maskRoot)
      (chunk ++ suffix) = .ok (encMask f.maskOpen, suffix) := by
  unfold packMaskR at hp
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
  obtain ⟨lim, hl, hp⟩ := hp
  dsimp only at hp
  split at hp
  · cases hp
  · rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
    obtain ⟨packed, hpack, hp⟩ := hp
    split at hp
    · cases hp
    · rename_i h32
      cases hp
      have hc : (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox).length = 2 * g.maskVec * 16 := by
        simp [List.length_append, encFp2s_length, hQ, hP]
        omega
      have hlen32 : packed.length < 2 ^ 32 := Nat.lt_of_not_ge h32
      have hcap := hfit lim packed hl hpack
      have hx := expandR_of_packR lr H tag (maskColumns g) f.maskRoot _ _ hpack
      unfold rdRestore
      rw [hl]
      simp only [List.append_assoc]
      have hClear := rdBytes_enc (encFp2s f.maskOpen.q ++ encFp2s f.maskOpen.prox)
        (leBytes 4 packed.length ++ (packed ++ suffix)) _ hc
      simp only [List.append_assoc] at hClear
      rw [Rd.bnd_of_ok hClear, Rd.bnd_of_ok (len32_read _ _ hlen32),
        Rd.bnd_of_ok (Rd.guard_enc (c := lim < packed.length) _ (Nat.not_lt.mpr hcap)),
        Rd.bnd_of_ok (rdBytes_enc _ _ _ rfl), hx]
      simp [encMask, List.append_assoc]

theorem jointMaskTower_readR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame)
    (hDom : g.maskDom ≤ 2 ^ 64) (hCan : CoreCanon (jCoreOf f)) (hShape : CoreShape g (jCoreOf f))
    (hLen : 0 < f.tower.length ∧ f.tower.length ≤ blockTowerCap)
    (hfit : PackedMaskFitsR lr H tag g f) (chunk suffix : List UInt8)
    (hp : packMaskR lr H tag g f.maskRoot f.maskOpen = .ok chunk) :
    rdMaskTower g (retainedMaskExtent g) (expandR lr H tag (maskColumns g) f.maskRoot) blockTowerCap
      (chunk ++ (leBytes 4 f.tower.length ++ (f.tower ++ suffix))) = .ok ((f.maskOpen, f.tower), suffix) := by
  obtain ⟨_, _, hq, hpr, hCols, hColumns, _, _, _, _, _⟩ := hShape
  have hRead := restorePackedMaskR lr H tag g f chunk (leBytes 4 f.tower.length ++ (f.tower ++ suffix)) hq hpr hfit hp
  have hMask := rdMask_enc g f.maskOpen hCan.2.1 hq hpr hCols hColumns hDom []
  simp only [List.append_nil] at hMask
  unfold rdMaskTower
  rw [Rd.bnd_of_ok hRead, hMask]
  dsimp only
  rw [Rd.bnd_of_ok (len32_read _ _ (hLen.2.trans_lt (by decide))),
    Rd.bnd_of_ok (Rd.guard_enc (c := f.tower.length = 0 ∨ blockTowerCap < f.tower.length) _ (by omega)),
    Rd.bnd_of_ok (rdBytes_enc _ _ _ rfl), Rd.bnd_of_ok (Rd.guard_enc (c := ([] : List UInt8) ≠ []) _ (by simp))]
  rfl

/-- Real writer/reader inverse at an admitted frame. The ordinary
canonicality, shape and local cap match the checks of the independent
reader rather than existentially asserting a second parse. -/
theorem decodeInstalledJBlockR_of_encode (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) (wire : List UInt8)
    (hDom : g.maskDom ≤ 2 ^ 64) (hCan : CoreCanon (jCoreOf f)) (hShape : CoreShape g (jCoreOf f))
    (hfit : PackedMaskFitsR lr H tag g f)
    (h : encodeInstalledJBlockR lr H tag g rev2 k f binding start endTag = .ok wire) :
    decodeInstalledJBlockR lr H tag g rev2 k binding start wire = .ok (f, endTag) := by
  unfold encodeInstalledJBlockR at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨lim, hl, h⟩ := h
  split at h
  · cases h
  · rename_i hShapeChecks
    have ⟨hgt, hv⟩ : g.slots.length = g.terms.length ∧ jValidates g blockTowerCap f = true := by
      simpa using hShapeChecks
    rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨mask, hPack, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hSize
      cases h
      have hLen : 0 < f.tower.length ∧ f.tower.length ≤ blockTowerCap := by
        simp only [jValidates, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hn : f.tower ≠ [] := by simpa [List.isEmpty_iff] using hv.1.2
        exact ⟨List.length_pos_iff.mpr hn, hv.2⟩
      have hsl : f.slots.length = (g.slots.zip g.terms).length := by
        rw [List.length_zip, ← hgt, min_self]
        exact hShape.1
      have hzip : ∀ (i : ℕ) (p : SlotProof) (s : (ℕ × ℕ × ℕ) × ℕ), f.slots[i]? = some p →
          (g.slots.zip g.terms)[i]? = some s → p.rounds.length = s.1.1 + s.1.2.1 ∧
            (∀ r ∈ p.rounds, r.length = s.1.2.2 + 1) ∧ p.terms.length = s.2 := by
        intro i p s hp hs
        obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.mp hs
        exact hShape.2.1 i p s.1 s.2 hp ha hb
      unfold decodeInstalledJBlockR jDecode
      dsimp only
      rw [hl]
      dsimp only
      rw [ite_eq_right hSize]
      have hk : k.val + 1 < segments := by unfold segments; omega
      have hd : rdDig endTag.toList = .ok (endTag, []) := by simpa using rdDig_enc endTag []
      unfold rdJBody
      simp only [List.append_assoc]
      rw [Rd.bnd_of_ok (jointHeader_read _ _ _ _ _ hk), Rd.bnd_of_ok (rdDig_enc _ _),
        Rd.bnd_of_ok (rdDig_enc _ _), Rd.bnd_of_ok (rdDig_enc _ _),
        Rd.bnd_of_ok (rdSlots_enc _ _ _ hsl hCan.1 hzip),
        Rd.bnd_of_ok (jointMaskTower_readR lr H tag g f hDom hCan hShape hLen hfit mask endTag.toList hPack),
        Rd.bnd_of_ok hd]
      simp [Rd.ret, hv]


/-- **A successful leaf-rule mask pack always fits the native reader's cap** (twin of
`EmittedBlockStep.packedMaskFits`). -/
theorem packedMaskFitsR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) :
    PackedMaskFitsR lr H tag g f := by
  intro lim compact hLim hPack
  exact pack_within_native_extentR lr H tag (maskColumns g) f.maskRoot (f.maskOpen.columns.flatMap encColumn)
    compact lim hLim hPack

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block frame; premise: it is `BlockFrameProps`' small frame; conclusion: it validates at the
small geometry and has `CoreShape` there (the shape inputs of `decodeInstalledJBlockR_of_encode`); failure control:
with an empty tower it does not validate. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JFrame
  premises f := f = BlockFrameProps.goodFrame
  honestAccepts f := jValidates BlockFrameProps.smallGeom 4 f = true
    ∧ CoreShape BlockFrameProps.smallGeom (jCoreOf f)
    ∧ jValidates BlockFrameProps.smallGeom 4 { f with tower := [] } = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨BlockFrameProps.goodFrame, rfl, BlockFrameProps.goodFrame_validates, BlockFrameProps.goodFrame_shape,
    BlockFrameProps.emptyTower_refused⟩

end ZK60.Lib.SegmentRun.JHonest.BlockWireRJ
