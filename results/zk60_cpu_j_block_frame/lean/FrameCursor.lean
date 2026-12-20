import FrameHeaderModel
import WireFieldReaderBridge
import TranscriptBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig leNat leNat_lt ofLE64)
open ZK60.Exec.Block
open D102.TranscriptBridge (toExecBytes)

def remainingBytes (bytes : Slice U8) (pos : Nat) : List UInt8 :=
  (toExecBytes bytes.val).drop pos

def frameDigest (digest : Array U8 32#usize) : Dig :=
  ⟨toExecBytes digest.val, by simp [toExecBytes]⟩

def observeAt {α β : Type} (model : α → β) (bytes : Slice U8) (result : Except String α × Nat) :
    Except String (β × List UInt8) :=
  result.1.map (fun value => (model value, remainingBytes bytes result.2))

theorem remaining_len (bytes : Slice U8) (pos : Nat) :
    (remainingBytes bytes pos).length = bytes.length - pos := by simp [remainingBytes, toExecBytes]

theorem take_current (bytes : Slice U8) (pos count : Nat) (inside : pos ≤ bytes.length) :
    observeAt toExecBytes bytes (WireFieldReader.takeSpec bytes pos count) =
      rdBytes count (remainingBytes bytes pos) := by
  have window : (remainingBytes bytes pos).take count = toExecBytes ((bytes.val.drop pos).take count) := by
    simp only [remainingBytes, toExecBytes, List.map_drop, List.map_take]
  have tail : (remainingBytes bytes pos).drop count = remainingBytes bytes (pos + count) := by
    simp only [remainingBytes, List.drop_drop]
  by_cases fits : pos + count ≤ bytes.length
  · have full : ((remainingBytes bytes pos).take count).length = count := by
      rw [List.length_take, remaining_len]
      exact Nat.min_eq_left (by omega)
    rw [window] at full
    simp only [observeAt, WireFieldReader.takeSpec, fits, ↓reduceIte, rdBytes, window, full, tail,
      Except.map]
  · have short : ((remainingBytes bytes pos).take count).length ≠ count := by
      rw [List.length_take, remaining_len]
      omega
    simp only [observeAt, WireFieldReader.takeSpec, fits, ↓reduceIte, rdBytes, short, Except.map, truncMsg]

theorem fp_step_bounded (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    (WireFieldReader.fpSpec bytes pos).2 ≤ bytes.length := by
  by_cases fits : pos + 8 ≤ bytes.length
  · simp [WireFieldReader.fpSpec, WireFieldReader.take8Spec, WireFieldReader.takeSpec, fits]
    split <;> exact fits
  · simp [WireFieldReader.fpSpec, WireFieldReader.take8Spec, WireFieldReader.takeSpec, fits, inside]

theorem fp_current (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    observeAt id bytes (WireFieldReader.fpSpec bytes pos) = rdFp (remainingBytes bytes pos) := by
  unfold rdFp rdU64
  by_cases fits : pos + 8 ≤ bytes.length
  · let word := (bytes.val.drop pos).take 8
    have raw : rdBytes 8 (remainingBytes bytes pos) =
        .ok (toExecBytes word, remainingBytes bytes (pos + 8)) := by
      rw [← take_current bytes pos 8 inside]
      simp [observeAt, WireFieldReader.takeSpec, word, fits, Except.map]
    have len : (toExecBytes word).length = 8 := by
      simp [toExecBytes, word, Nat.min_eq_left (show 8 ≤ bytes.length - pos by omega)]
    have range : leNat (toExecBytes word) < 2 ^ 64 := by
      have h := leNat_lt (toExecBytes word)
      rwa [len] at h
    have number : Rd.bnd (rdBytes 8) (fun b => Rd.ret (ofLE64 b)) (remainingBytes bytes pos) =
        .ok (ofLE64 (toExecBytes word), remainingBytes bytes (pos + 8)) := by
      rw [Rd.bnd_of_ok raw]
      rfl
    rw [Rd.bnd_of_ok number]
    simp only [WireFieldReader.fpSpec, WireFieldReader.take8Spec, WireFieldReader.takeSpec, fits, ↓reduceIte]
    change observeAt id bytes
      (if leNat (toExecBytes word) < ZK60.Circuit.gP
        then (.ok (⟨UInt64.ofNat (leNat (toExecBytes word))⟩ : ZK60.Exec.Fp), pos + 8)
        else (.error "private block wire: noncanonical field word", pos + 8)) = _
    have exactWord : (UInt64.ofNat (leNat (toExecBytes word))).toNat = leNat (toExecBytes word) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt range]
    by_cases canonical : leNat (toExecBytes word) < ZK60.Circuit.gP <;>
      simp [observeAt, ofLE64, exactWord, Rd.ret, Rd.fail, canonical, Except.map, noncanonMsg]
  · have raw : rdBytes 8 (remainingBytes bytes pos) = .error truncMsg := by
      rw [← take_current bytes pos 8 inside]
      simp [observeAt, WireFieldReader.takeSpec, fits, Except.map, truncMsg]
    simp [WireFieldReader.fpSpec, WireFieldReader.take8Spec, WireFieldReader.takeSpec, fits, raw,
      observeAt, Rd.bnd, Except.map, truncMsg]

theorem fp2_step_bounded (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    (WireFieldReader.fp2Spec bytes pos).2 ≤ bytes.length := by
  have first := fp_step_bounded bytes pos inside
  unfold WireFieldReader.fp2Spec
  cases r0 : WireFieldReader.fpSpec bytes pos with
  | mk outcome next =>
    rw [r0] at first
    cases outcome with
    | error err => exact first
    | ok v =>
      have second := fp_step_bounded bytes next first
      cases r1 : WireFieldReader.fpSpec bytes next with
      | mk outcome1 after =>
        rw [r1] at second
        cases outcome1 <;> simpa only [r1] using second

theorem fp2_current (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    observeAt id bytes (WireFieldReader.fp2Spec bytes pos) = rdFp2 (remainingBytes bytes pos) := by
  have first := fp_current bytes pos inside
  have bound := fp_step_bounded bytes pos inside
  unfold WireFieldReader.fp2Spec rdFp2
  cases r0 : WireFieldReader.fpSpec bytes pos with
  | mk outcome next =>
    rw [r0] at first bound
    cases outcome with
    | error err =>
      rw [Rd.bnd, ← first]
      rfl
    | ok v =>
      have second := fp_current bytes next bound
      have firstOk : rdFp (remainingBytes bytes pos) = .ok (v, remainingBytes bytes next) := first.symm
      rw [Rd.bnd_of_ok firstOk, Rd.bnd, ← second]
      cases r1 : WireFieldReader.fpSpec bytes next with
      | mk outcome1 after =>
        cases outcome1 <;> simp [r1, observeAt, Rd.ret, Except.map]

theorem read_many_current {α : Type}
    (read : Slice U8 → Nat → Except String α × Nat) (reader : Rd α)
    (bounded : ∀ bytes pos, pos ≤ bytes.length → (read bytes pos).2 ≤ bytes.length)
    (correct : ∀ bytes pos, pos ≤ bytes.length →
      observeAt id bytes (read bytes pos) = reader (remainingBytes bytes pos))
    (bytes : Slice U8) (count : Nat) :
    ∀ (pos : Nat) (_inside : pos ≤ bytes.length) (front : List α),
      observeAt id bytes (WireFieldReader.readManySpec read bytes count front pos) =
        (rdMany reader count (remainingBytes bytes pos)).map (fun result => (front ++ result.1, result.2)) := by
  induction count with
  | zero =>
    intro pos inside front
    simp [observeAt, WireFieldReader.readManySpec, rdMany, Rd.ret, Except.map]
  | succ n ih =>
    intro pos inside front
    have step := correct bytes pos inside
    have bound := bounded bytes pos inside
    unfold WireFieldReader.readManySpec rdMany
    cases result : read bytes pos with
    | mk outcome next =>
      rw [result] at step bound
      cases outcome with
      | error err =>
        rw [Rd.bnd, ← step]
        rfl
      | ok item =>
        have readOne : reader (remainingBytes bytes pos) = .ok (item, remainingBytes bytes next) := step.symm
        rw [Rd.bnd_of_ok readOne]
        change observeAt id bytes (WireFieldReader.readManySpec read bytes n (front ++ [item]) next) = _
        rw [ih next bound (front ++ [item])]
        unfold Rd.bnd
        cases rdMany reader n (remainingBytes bytes next) <;> simp [Except.map, Rd.ret, List.append_assoc]

end JointFrame

#print axioms JointFrame.take_current
#print axioms JointFrame.fp2_current
#print axioms JointFrame.read_many_current
