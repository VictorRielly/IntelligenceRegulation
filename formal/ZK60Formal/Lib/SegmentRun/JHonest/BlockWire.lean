/-
J native block-frame writer. The three roots and slots use the ordinary
encoding, then there is exactly one retained M and one opaque compact
A/H tower. The tower verifier, not this envelope reader, checks the
payload's opening equations.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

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

end ZK60.Lib.SegmentRun.JHonest.BlockWire
