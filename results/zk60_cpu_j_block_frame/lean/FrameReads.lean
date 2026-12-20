import FrameCursor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec.Block
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.take_result WireFieldReader.fp2_result WireFieldReader.proposed_fp2_vec_result
  WireFieldReader.observeResult WireFieldReader.observeFp2 WireFieldReader.modelFp2 from WireFieldReaderBridge
open alloc.vec (Vec)

def modelPair (word : Fp2) : ZK60.Exec.Fp2 :=
  ⟨⟨UInt64.ofNat word.c0.val⟩, ⟨UInt64.ofNat word.c1.val⟩⟩

def modelPairs (values : Vec Fp2) : List ZK60.Exec.Fp2 := values.val.map modelPair

def readView {α β : Type} (model : α → β) (bytes : Slice U8)
    (r : core.result.Result α String) (pos : Nat) : Except String (β × List UInt8) :=
  observeAt model bytes (WireFieldReader.observeResult id r, pos)

theorem take_step_bounded (bytes : Slice U8) (pos count : Nat) (inside : pos ≤ bytes.length) :
    (WireFieldReader.takeSpec bytes pos count).2 ≤ bytes.length := by
  by_cases fits : pos + count ≤ bytes.length <;> simp [WireFieldReader.takeSpec, fits, inside]

theorem many_step_bounded {α : Type}
    (read : Slice U8 → Nat → Except String α × Nat)
    (bounded : ∀ bytes pos, pos ≤ bytes.length → (read bytes pos).2 ≤ bytes.length)
    (bytes : Slice U8) (count : Nat) :
    ∀ pos, pos ≤ bytes.length → ∀ front,
      (WireFieldReader.readManySpec read bytes count front pos).2 ≤ bytes.length := by
  induction count with
  | zero => intro pos inside _; exact inside
  | succ remaining ih =>
    intro pos inside front
    have nextFits := bounded bytes pos inside
    unfold WireFieldReader.readManySpec
    cases step : read bytes pos with
    | mk result ending =>
      rw [step] at nextFits
      cases result with
      | error _ => exact nextFits
      | ok value => exact ih ending nextFits (front ++ [value])

theorem native_take_view (bytes : Slice U8) (pos count : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.take count ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView (fun a => toExecBytes a.val) bytes r next.val = rdBytes count.val (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, ran, modeled⟩ := WireFieldReader.take_result count bytes pos
  have fits := take_step_bounded bytes pos.val count.val inside
  rw [← modeled] at fits
  have law := congrArg (observeAt toExecBytes bytes) modeled
  rw [take_current bytes pos.val count.val inside] at law
  refine ⟨r, next, ran, fits, ?_⟩
  cases r <;> exact law

theorem native_digest_view (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.take 32#usize ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView frameDigest bytes r next.val = rdDig (remainingBytes bytes pos.val) := by
  have count : (32#usize).val = 32 := by scalar_tac
  obtain ⟨r, next, ran, fits, modeled⟩ := native_take_view bytes pos 32#usize inside
  refine ⟨r, next, ran, fits, ?_⟩
  have modeledFixed :
      readView (fun a => toExecBytes a.val) bytes r next.val = rdBytes 32 (remainingBytes bytes pos.val) := by
    simpa only [count] using modeled
  unfold rdDig
  rw [Rd.bnd, ← modeledFixed]
  cases r with
  | Err _ => rfl
  | Ok digest =>
    have h : ZK60.Exec.digOf? (toExecBytes digest.val) = some (frameDigest digest) :=
      ZK60.Exec.digOf?_toList (frameDigest digest)
    simp [readView, observeAt, WireFieldReader.observeResult, Except.map, Rd.bnd, Rd.ret, h]

theorem native_pair_view (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.fp2 ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView modelPair bytes r next.val = rdFp2 (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, ran, modeled⟩ := WireFieldReader.fp2_result bytes pos
  have fits := fp2_step_bounded bytes pos.val inside
  rw [← modeled] at fits
  have law := congrArg (observeAt id bytes) modeled
  rw [fp2_current bytes pos.val inside] at law
  refine ⟨r, next, ran, fits, ?_⟩
  cases r <;> exact law

theorem native_pairs_view (bytes : Slice U8) (pos count : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.proposed_fp2_vec ⟨bytes, pos⟩ count = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView modelPairs bytes r next.val = rdMany rdFp2 count.val (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, ran, modeled⟩ := WireFieldReader.proposed_fp2_vec_result bytes pos count
  have fits := many_step_bounded WireFieldReader.fp2Spec fp2_step_bounded bytes count.val pos.val inside []
  rw [← modeled] at fits
  have law := congrArg (observeAt id bytes) modeled
  rw [read_many_current WireFieldReader.fp2Spec rdFp2 fp2_step_bounded fp2_current bytes count.val pos.val inside []] at law
  have flatten : (rdMany rdFp2 count.val (remainingBytes bytes pos.val)).map (fun result => ([] ++ result.1, result.2)) =
      rdMany rdFp2 count.val (remainingBytes bytes pos.val) := by
    cases casesResult : rdMany rdFp2 count.val (remainingBytes bytes pos.val) with
    | error err => rfl
    | ok result => cases result; rfl
  rw [flatten] at law
  refine ⟨r, next, ran, fits, ?_⟩
  cases r <;> exact law

end JointFrame

#print axioms JointFrame.native_take_view
#print axioms JointFrame.native_digest_view
#print axioms JointFrame.native_pair_view
#print axioms JointFrame.native_pairs_view
