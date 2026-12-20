import CpuMerkleAuthenticate.Funs
import TranscriptBridge
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommitSalted

set_option maxHeartbeats 95000
set_option Elab.async false

namespace CpuMerkleAuthenticate

open Aeneas Aeneas.Std Result ControlFlow cpu_merkle_authenticate
open ZK60.Exec (Dig HIn MTag P64 colBytes)
open D102.TranscriptBridge (toExecBytes toExecFp u64_to_le_bytes_eq ofExecDig_toExecDig)

abbrev RustDigest := Array Std.U8 32#usize

/-- The sole hash interface for the translated verifier. It identifies the
    returned digest with Lean's hash of precisely this key and byte string. -/
def HashAgrees {Backend : Type} (impl : MerkleHash Backend) (backend : Backend)
    (H : HIn → Dig) : Prop :=
  ∀ key bytes, ∃ result, impl.digest backend key bytes = ok result ∧
    toExecDig result = H ⟨key.map toExecDig, toExecBytes bytes.val⟩

theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem add_index (j : Std.Usize) (n : Nat) (below : j.val < n)
    (limit : n ≤ Usize.max) :
    ∃ next, j + 1#usize = ok next ∧ next.val = j.val + 1 := by
  have fits : j.val + (1#usize).val ≤ Usize.max := by
    change j.val + 1 ≤ Usize.max
    omega
  obtain ⟨next, run, size⟩ := spec_success (Usize.add_spec fits)
  exact ⟨next, run, size⟩

private theorem extend_bytes (out : alloc.vec.Vec Std.U8) (prev : Slice Std.U8)
    (fits : out.length + prev.length ≤ Usize.max) :
    ∃ result, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out prev = ok result ∧
      result.val = out.val ++ prev.val := by
  obtain ⟨cloned, runClone, clonedVal, _⟩ := spec_success
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := prev.val) (fun _ _ => rfl))
  let result := alloc.vec.Vec.from (out.val ++ prev.val) (by simpa using fits)
  refine ⟨result, ?_, by simp [result]⟩
  simp only [alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, runClone]
  simp [result, clonedVal]

private theorem append_digest (out : alloc.vec.Vec Std.U8) (prev : RustDigest)
    (fits : out.length + 32 ≤ Usize.max) :
    ∃ result, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out prev.to_slice = ok result ∧
      result.val = out.val ++ prev.val := by
  have length : prev.to_slice.length = 32 := Array.length_to_slice prev
  obtain ⟨result, run, value⟩ := extend_bytes out prev.to_slice (by rwa [length])
  exact ⟨result, run, by simpa only [Array.val_to_slice] using value⟩

private theorem canonical_loop (words : Slice Std.U64) (remaining : Nat) :
    ∀ (j : Std.Usize), j.val + remaining = words.length →
      all_canonical_loop words j =
        ok (((words.val.drop j.val).map toExecFp).all (fun w => decide (w.v.toNat < P64.toNat))) := by
  induction remaining with
  | zero =>
    intro j size
    have doneHere : ¬ j < Slice.len words := by change ¬ j.val < words.length; omega
    have dropped : words.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    unfold all_canonical_loop
    rw [loop]
    simp [all_canonical_loop.body, doneHere, dropped]
  | succ remaining ih =>
    intro j size
    have nextHere : j < Slice.len words := by change j.val < words.length; omega
    have bound : j.val < words.length := nextHere
    obtain ⟨word, runWord, wordVal⟩ := spec_success (Slice.index_usize_spec words j bound)
    have modulo : MODULUS.val = P64.toNat := by rw [cpu_merkle_authenticate.MODULUS]; rfl
    have wordModel : (toExecFp word).v.toNat = word.val := rfl
    have reads : words.val.drop j.val = word :: words.val.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, ← wordVal]
    by_cases bad : word ≥ MODULUS
    · have badVal : MODULUS.val ≤ word.val := bad
      have notGood : ¬ (toExecFp word).v.toNat < P64.toNat := by
        rw [wordModel, ← modulo]
        exact Nat.not_lt.mpr bad
      unfold all_canonical_loop
      rw [loop]
      simp [all_canonical_loop.body, nextHere, runWord, badVal, reads, notGood]
    · have goodVal : word.val < MODULUS.val := Nat.lt_of_not_ge bad
      have good : (toExecFp word).v.toNat < P64.toNat := by
        rw [wordModel, ← modulo]
        exact Nat.lt_of_not_ge bad
      obtain ⟨next, runNext, nextVal⟩ := add_index j words.length bound words.length_ineq
      have runBody : all_canonical_loop.body words j = ok (cont next) := by
        simp [all_canonical_loop.body, nextHere, runWord, goodVal, runNext]
      unfold all_canonical_loop
      rw [loop]
      simp only [runBody, bind_ok]
      change all_canonical_loop words next = _
      simpa [reads, good, nextVal] using ih next (by omega)

theorem canonical_refines (words : Slice Std.U64) :
    all_canonical words = ok ((words.val.map toExecFp).all (fun w => decide (w.v.toNat < P64.toNat))) := by
  simpa [all_canonical] using canonical_loop words words.length 0#usize (by simp)

private theorem payload_loop (words : Slice Std.U64) (remaining : Nat) :
    ∀ (bytes : alloc.vec.Vec Std.U8) (j : Std.Usize), j.val + remaining = words.length →
      bytes.length + 8 * remaining ≤ Usize.max →
      ∃ out, leaf_payload_loop words bytes j = ok out ∧
        toExecBytes out.val = toExecBytes bytes.val ++ colBytes ((words.val.drop j.val).map toExecFp) := by
  induction remaining with
  | zero =>
    intro bytes j size _
    have doneHere : ¬ j < Slice.len words := by change ¬ j.val < words.length; omega
    have dropped : words.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨bytes, ?_, by simp [dropped, colBytes]⟩
    unfold leaf_payload_loop
    rw [loop]
    simp [leaf_payload_loop.body, doneHere]
  | succ remaining ih =>
    intro bytes j size fits
    have nextHere : j < Slice.len words := by change j.val < words.length; omega
    have bound : j.val < words.length := nextHere
    obtain ⟨word, runWord, wordVal⟩ := spec_success (Slice.index_usize_spec words j bound)
    let frame := core.num.U64.to_le_bytes word
    have frameLen : frame.to_slice.length = 8 := Array.length_to_slice frame
    obtain ⟨more, runBytes, moreVal⟩ := extend_bytes bytes frame.to_slice (by rw [frameLen]; omega)
    have moreLen : more.length = bytes.length + 8 := by
      change more.val.length = bytes.val.length + 8
      rw [moreVal, List.length_append]
      congr 1
    obtain ⟨next, runNext, nextVal⟩ := add_index j words.length bound words.length_ineq
    obtain ⟨out, runRest, outVal⟩ := ih more next (by omega) (by omega)
    have runBody : leaf_payload_loop.body words bytes j = ok (cont (more, next)) := by
      simp [leaf_payload_loop.body, nextHere, runWord, lift, frame, runBytes, runNext]
    refine ⟨out, ?_, ?_⟩
    · unfold leaf_payload_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · have reads : words.val.drop j.val = word :: words.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons bound, ← wordVal]
      have wordBytes : toExecBytes frame.val = (toExecFp word).toBytes :=
        u64_to_le_bytes_eq word
      simpa [reads, moreVal, wordBytes, nextVal, List.append_assoc, colBytes] using outVal

theorem leaf_payload_refines (salt : RustDigest) (words : Slice Std.U64)
    (fits : 32 + 8 * words.length ≤ Usize.max) :
    ∃ bytes, leaf_payload salt words = ok bytes ∧
      toExecBytes bytes.val = (toExecDig salt).toList ++ colBytes (words.val.map toExecFp) := by
  let empty := alloc.vec.Vec.new Std.U8
  obtain ⟨saltBytes, runSalt, saltVal⟩ := append_digest empty salt (by
    have space : 32 ≤ Usize.max := by omega
    simpa [empty] using space)
  have prefixLen : saltBytes.length = 32 := by
    change saltBytes.val.length = 32
    simp [saltVal, empty, salt.property]
  obtain ⟨bytes, runLoop, bytesVal⟩ :=
    payload_loop words words.length saltBytes 0#usize (by simp) (by rwa [prefixLen])
  refine ⟨bytes, ?_, ?_⟩
  · simp [leaf_payload, lift, empty, runSalt, runLoop]
  · simpa [saltVal, empty] using bytesVal

theorem hash_parent_refines {Backend : Type} {impl : MerkleHash Backend} {backend : Backend}
    {H : HIn → Dig} (hashLaw : HashAgrees impl backend H)
    (key : Option RustDigest) (left right : RustDigest) :
    ∃ result, hash_parent impl backend key left right = ok result ∧
      toExecDig result = ZK60.Exec.hashPair H ⟨none, none, key.map toExecDig⟩
        (toExecDig left) (toExecDig right) := by
  let empty := alloc.vec.Vec.with_capacity Std.U8 64#usize
  have limit : 64 ≤ Usize.max := by scalar_tac
  obtain ⟨first, runFirst, firstVal⟩ := append_digest empty left (by
    have space : 32 ≤ Usize.max := by omega
    simpa [empty, alloc.vec.Vec.with_capacity] using space)
  have firstLen : first.length = 32 := by
    change first.val.length = 32
    simp [firstVal, empty, alloc.vec.Vec.with_capacity, left.property]
  obtain ⟨bytes, runBytes, bytesVal⟩ := append_digest first right (by
    rw [firstLen]
    exact limit)
  obtain ⟨result, runHash, resultVal⟩ := hashLaw key bytes.deref
  refine ⟨result, ?_, ?_⟩
  · simp [hash_parent, lift, empty, runFirst, runBytes, runHash]
  · rw [resultVal]
    simp [ZK60.Exec.hashPair, alloc.vec.Vec.deref, bytesVal, firstVal, empty,
      alloc.vec.Vec.with_capacity]

end CpuMerkleAuthenticate
