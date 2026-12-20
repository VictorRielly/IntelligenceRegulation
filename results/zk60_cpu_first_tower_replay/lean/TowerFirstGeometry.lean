import TowerFirstJoinFacts
import TowerFirstBatDef

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000

namespace TowerFold

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Dig MTag)
open ZK60.B6b.TowerExec (Role)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open CpuMerkleAuthenticate (RustDigest)

def installedBatGeometry : first_bat.BatchGeometry :=
  ⟨2097152#usize, 21#u32, 21#u32, 1048576#usize, 275#usize, 15#usize, 33#usize, 32768#usize⟩

def installedAuthGeometry (aLeaf hLeaf : RustDigest) (aNode hNode : Option RustDigest) : old_columns.FirstShapes :=
  ⟨⟨2097152#usize, 36#usize, 21#usize, aLeaf, aNode⟩,
    ⟨2097152#usize, 40#usize, 21#usize, hLeaf, hNode⟩, 7#usize⟩

theorem installed_bat_geometry_agrees (key : Dig) :
    TowerBatch.BatGeometryAgrees installedBatGeometry (blockFirstGeometry key 21).a
      (blockFirstGeometry key 21).w2 (blockFirstGeometry key 21).uWords 21 := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 15 = 1 + 2 * ZK60.B6b.rowVars 76
    decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel
  · decide +kernel
  · change 1048576 + 275 + (1 + 2 * ZK60.B6b.rowVars 76) + 275 ≤ 33 * 32768
    decide +kernel
  · change 33 * 32768 ≤ Usize.max
    scalar_tac

theorem installed_auth_geometry_agrees (key : Dig) (tags : Role → MTag)
    (aLeaf hLeaf : RustDigest) (aNode hNode : Option RustDigest)
    (aLeafMatches : (tags .a).leaf = some (toExecDig aLeaf))
    (hLeafMatches : (tags .h).leaf = some (toExecDig hLeaf))
    (aNodeMatches : (tags .a).node = aNode.map toExecDig)
    (hNodeMatches : (tags .h).node = hNode.map toExecDig) :
    TowerColumn.FirstShapesAgree tags (blockFirstGeometry key 21) (installedAuthGeometry aLeaf hLeaf aNode hNode) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, aLeafMatches, aNodeMatches⟩,
    ⟨rfl, rfl, rfl, hLeafMatches, hNodeMatches⟩, ?_, ?_, ?_⟩
  · change 32 + 8 * (36#usize).val ≤ Usize.max
    scalar_tac
  · change 32 + 8 * ((40#usize).val + 2) ≤ Usize.max
    scalar_tac
  · change (7#usize).val ≤ Usize.numBits
    rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel

#print axioms installed_bat_geometry_agrees
#print axioms installed_auth_geometry_agrees

end TowerFold
