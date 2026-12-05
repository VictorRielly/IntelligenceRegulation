/-
J native block-frame writer. The three roots and slots use the ordinary
encoding, then there is exactly one retained M and one opaque compact
A/H tower. The tower verifier, not this envelope reader, checks the
payload's opening equations.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
import ZK60Formal.HonestShieldCore

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockWire

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Blk (JFrame jMagic jLimit jValidates jDecode)

def blockTowerCap : ℕ := 2 ^ 20

def maskColumns (g : Geom) : RetainedFrontier.Columns := ⟨g.maskChecks, g.mRows, g.maskPath⟩

def retainedMaskExtent (g : Geom) : Except String ℕ :=
  OutWire.jOutColumnsLimit g.maskChecks g.mRows g.maskPath

private def packMask (H : HIn → Dig) (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening) :
    Except String (List UInt8) := do
  let extent ← retainedMaskExtent g
  let clear := encFp2s opening.q ++ encFp2s opening.prox
  let ordinary := opening.columns.flatMap encColumn
  if ordinary.length ≠ extent then .error "native opening length" else
    let compact ← RetainedFrontier.pack H tag (maskColumns g) root ordinary
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      .ok (clear ++ leBytes 4 compact.length ++ compact)

/-- The two u32 lengths belong to the retained M and tower respectively;
there are no legacy A/H or carried endpoint opening bytes in a block. -/
def encodeInstalledJBlock (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) : Except String (List UInt8) := do
  let index := k.val + 1
  let limit ← jLimit g blocks index rev2 blockTowerCap
  if g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f then
    .error "joint compact block opening shape"
  else
    let mask ← packMask H tag g f.maskRoot f.maskOpen
    let bytes := jMagic ++ binding.toList ++ le64 (UInt64.ofNat segments) ++ le64 (UInt64.ofNat index) ++
      start.toList ++ f.aRoot.toList ++ f.hRoot.toList ++ f.maskRoot.toList ++ f.slots.flatMap encSlot ++
        mask ++ leBytes 4 f.tower.length ++ f.tower ++ endTag.toList
    if limit < bytes.length then .error "joint classifier block exceeds expected extent" else .ok bytes

def decodeInstalledJBlock (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (binding start : Dig) (bytes : List UInt8) : Except String (JFrame × Dig) :=
  let i := k.val + 1
  jDecode g (jLimit g blocks i rev2 blockTowerCap) segments i binding start
    (retainedMaskExtent g) (RetainedFrontier.expand H tag (maskColumns g)) blockTowerCap bytes

private def fDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fH (q : HIn) : Dig := fDig (q.msg.headD 0 * 11 + q.msg[32]?.getD 0 * 23)
private def fTag : MTag := MTag.legacy
private def fColumn : Column := ⟨0, [Fp.new 5], fDig 19, []⟩
private def fMaskRoot : Dig := saltLeaf fH fTag (colDigest fH fTag fColumn.col) fColumn.salt
private def fBlock : Geom := ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 2 ^ 22⟩
private def fFrame : JFrame :=
  ⟨fDig 21, fDig 22, fMaskRoot, [⟨Fp2.one, [], [Fp2.zero]⟩],
    ⟨[Fp2.one], [Fp2.zero], [fColumn]⟩, [42, 61, 37]⟩

private def fixture (rev2 : Bool) : Except String (List UInt8 × Dig × Dig) := do
  let k : Fin blocks := ⟨0, by decide⟩
  let bytes ← encodeInstalledJBlock fH fTag fBlock rev2 k fFrame (fDig 11) (fDig 12) (fDig 13)
  let (read, endTag) ← decodeInstalledJBlock fH fTag fBlock rev2 k (fDig 11) (fDig 12) bytes
  .ok (read.tower, read.maskRoot, endTag)

set_option maxRecDepth 8192 in
theorem blockTransport_fixture :
    fixture true = .ok ([42,61,37], fMaskRoot, fDig 13) := by
  decide +kernel

theorem blockTransport_wrong_revision :
    fixture false = .error "joint classifier block geometry" := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem blockTransport_wrong_mask_root :
    encodeInstalledJBlock fH fTag fBlock true ⟨0, by decide⟩ { fFrame with maskRoot := fDig 17 }
      (fDig 11) (fDig 12) (fDig 13) = .error "compact proof extent or commitment root differs" := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises rev2 := rev2 = true
  honestAccepts rev2 := fixture rev2 = .ok ([42,61,37], fMaskRoot, fDig 13)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, blockTransport_fixture⟩

/-! Readback of actual successful writer bytes. The byte/parser inputs
still required here are canonical field words, ordinary shape and the
cap that Rust derives for a retained group. These are local facts, not
a predicate assuming that the whole public receipt verifies. -/

open ZK60.J.Blk (rdJHeader rdU32 rdRestore rdMaskTower rdJBody jCoreOf)
open ZK60.HonestShield (encFp2s_length)

private theorem len32_read (n : ℕ) (suffix : List UInt8) (h : n < 2 ^ 32) :
    rdU32 (leBytes 4 n ++ suffix) = .ok (n, suffix) := by
  unfold rdU32
  rw [Rd.bnd_of_ok (rdBytes_enc _ _ _ (leBytes_length _ _)), leNat_leBytes,
    Nat.mod_eq_of_lt (show n < 256 ^ 4 by exact h)]
  rfl

private theorem jointHeader_read (total index : ℕ) (binding start : Dig) (suffix : List UInt8) (hk : index < total) :
    rdJHeader total index binding start (jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat total) ++
      (le64 (UInt64.ofNat index) ++ (start.toList ++ suffix))))) = .ok ((), suffix) := by
  unfold rdJHeader
  rw [Rd.bnd_of_ok (Rd.guard_enc (c := total ≤ index) _ (Nat.not_le.mpr hk)),
    Rd.bnd_of_ok (rdBytes_enc jMagic _ 8 (by decide)), Rd.bnd_of_ok (rdDig_enc _ _),
    Rd.bnd_of_ok (rdU64_enc _ _), Rd.bnd_of_ok (rdU64_enc _ _), Rd.bnd_of_ok (rdDig_enc _ _)]
  exact Rd.guard_enc _ (by simp)

/-- The reader's geometric cap for an actually packed M frontier.
Kept as a separate predicate to isolate the combinatorial size proof. -/
def PackedMaskFits (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) : Prop :=
  ∀ lim packed, retainedMaskExtent g = .ok lim →
    RetainedFrontier.pack H tag (maskColumns g) f.maskRoot (f.maskOpen.columns.flatMap encColumn) = .ok packed →
      packed.length ≤ lim

private theorem restorePackedMask (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame) (chunk suffix : List UInt8)
    (hQ : f.maskOpen.q.length = g.maskVec) (hP : f.maskOpen.prox.length = g.maskVec)
    (hfit : PackedMaskFits H tag g f) (hp : packMask H tag g f.maskRoot f.maskOpen = .ok chunk) :
    rdRestore (2 * g.maskVec * 16) (retainedMaskExtent g) (RetainedFrontier.expand H tag (maskColumns g) f.maskRoot)
      (chunk ++ suffix) = .ok (encMask f.maskOpen, suffix) := by
  unfold packMask at hp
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
      have hx := RetainedFrontier.expand_of_pack H tag (maskColumns g) f.maskRoot _ _ hpack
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

private theorem jointMaskTower_read (H : HIn → Dig) (tag : MTag) (g : Geom) (f : JFrame)
    (hDom : g.maskDom ≤ 2 ^ 64) (hCan : CoreCanon (jCoreOf f)) (hShape : CoreShape g (jCoreOf f))
    (hLen : 0 < f.tower.length ∧ f.tower.length ≤ blockTowerCap)
    (hfit : PackedMaskFits H tag g f) (chunk suffix : List UInt8)
    (hp : packMask H tag g f.maskRoot f.maskOpen = .ok chunk) :
    rdMaskTower g (retainedMaskExtent g) (RetainedFrontier.expand H tag (maskColumns g) f.maskRoot) blockTowerCap
      (chunk ++ (leBytes 4 f.tower.length ++ (f.tower ++ suffix))) = .ok ((f.maskOpen, f.tower), suffix) := by
  obtain ⟨_, _, hq, hpr, hCols, hColumns, _, _, _, _, _⟩ := hShape
  have hRead := restorePackedMask H tag g f chunk (leBytes 4 f.tower.length ++ (f.tower ++ suffix)) hq hpr hfit hp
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
theorem decodeInstalledJBlock_of_encode (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) (wire : List UInt8)
    (hDom : g.maskDom ≤ 2 ^ 64) (hCan : CoreCanon (jCoreOf f)) (hShape : CoreShape g (jCoreOf f))
    (hfit : PackedMaskFits H tag g f)
    (h : encodeInstalledJBlock H tag g rev2 k f binding start endTag = .ok wire) :
    decodeInstalledJBlock H tag g rev2 k binding start wire = .ok (f, endTag) := by
  unfold encodeInstalledJBlock at h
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
      unfold decodeInstalledJBlock jDecode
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
        Rd.bnd_of_ok (jointMaskTower_read H tag g f hDom hCan hShape hLen hfit mask endTag.toList hPack),
        Rd.bnd_of_ok hd]
      simp [Rd.ret, hv]

end ZK60.Lib.SegmentRun.JHonest.BlockWire
