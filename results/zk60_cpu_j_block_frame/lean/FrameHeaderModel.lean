import ZK60Formal.JBlockDec

set_option autoImplicit false
set_option Elab.async false

namespace JointFrame

open ZK60.Exec (Dig le64 le64_length)
open ZK60.Exec.Block
open ZK60.J.Blk (jMagic rdJHeader runHeader)

def headerPrefix (total index : Nat) (binding start : Dig) : List UInt8 :=
  jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat total) ++ (le64 (UInt64.ofNat index) ++ start.toList)))

theorem headerPrefix_length (total index : Nat) (binding start : Dig) :
    (headerPrefix total index binding start).length = runHeader := by
  simp [headerPrefix, jMagic, runHeader, le64_length]

theorem header_read_iff (total index : Nat) (binding start : Dig) (bytes rest : List UInt8) :
    rdJHeader total index binding start bytes = .ok ((), rest) ↔
      index < total ∧ bytes = headerPrefix total index binding start ++ rest := by
  constructor
  · intro read
    unfold rdJHeader at read
    obtain ⟨guarded, c0, schedule, read0⟩ := Rd.bnd_ok read
    obtain ⟨inside, rfl⟩ := Rd.guard_ok schedule
    obtain ⟨magic, c1, takeMagic, read1⟩ := Rd.bnd_ok read0
    obtain ⟨bind, c2, takeBinding, read2⟩ := Rd.bnd_ok read1
    obtain ⟨count, c3, takeCount, read3⟩ := Rd.bnd_ok read2
    obtain ⟨position, c4, takeIndex, read4⟩ := Rd.bnd_ok read3
    obtain ⟨first, c5, takeStart, compared⟩ := Rd.bnd_ok read4
    obtain ⟨matched, rfl⟩ := Rd.guard_ok compared
    push Not at matched
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matched
    refine ⟨Nat.lt_of_not_ge inside, ?_⟩
    rw [(rdBytes_ok takeMagic).1, rdDig_ok takeBinding, rdU64_ok takeCount,
      rdU64_ok takeIndex, rdDig_ok takeStart]
    simp only [headerPrefix, List.append_assoc]
  · rintro ⟨inside, rfl⟩
    unfold rdJHeader headerPrefix
    simp only [List.append_assoc]
    rw [Rd.bnd_of_ok (Rd.guard_enc (c := total ≤ index) _ (Nat.not_le.mpr inside)),
      Rd.bnd_of_ok (rdBytes_enc jMagic _ 8 (by decide)), Rd.bnd_of_ok (rdDig_enc _ _),
      Rd.bnd_of_ok (rdU64_enc _ _), Rd.bnd_of_ok (rdU64_enc _ _), Rd.bnd_of_ok (rdDig_enc _ _)]
    exact Rd.guard_enc _ (by simp)

end JointFrame

#print axioms JointFrame.header_read_iff
