import FrameReads

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace JointFrame

open Aeneas.Std
open ZK60.Exec (Dig digOf? leNat leNat_lt ofLE64)
open ZK60.Exec.Block
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.digestSpec from WireFieldReaderBridge
open WireFieldReader (DecodedColumn takeSpec take8Spec fpSpec columnSpec readManySpec)

def columnDigest (raw : List U8) : Dig :=
  (digOf? (toExecBytes raw)).getD ⟨List.replicate 32 0, by simp⟩

def columnModel (column : DecodedColumn) : Column :=
  ⟨column.1, column.2.1, columnDigest column.2.2.1, column.2.2.2.map columnDigest⟩

private theorem digest_spec_current (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    observeAt columnDigest bytes (takeSpec bytes pos 32) = rdDig (remainingBytes bytes pos) := by
  unfold rdDig
  rw [Rd.bnd, ← take_current bytes pos 32 inside]
  by_cases fits : pos + 32 ≤ bytes.length
  · let raw := (bytes.val.drop pos).take 32
    have size : (toExecBytes raw).length = 32 := by
      simp [raw, toExecBytes, Nat.min_eq_left (show 32 ≤ bytes.length - pos by omega)]
    have someDigest : digOf? (toExecBytes raw) = some (columnDigest raw) := by
      simp only [columnDigest, digOf?, size, ↓reduceDIte]
      rfl
    simp only [takeSpec, fits, ↓reduceIte, observeAt, Except.map]
    change .ok (columnDigest raw, remainingBytes bytes (pos + 32)) =
      (match digOf? (toExecBytes raw) with
        | some digest => Rd.ret digest
        | none => Rd.fail truncMsg) (remainingBytes bytes (pos + 32))
    rw [someDigest]
    rfl
  · simp [takeSpec, fits, observeAt, Rd.bnd, Except.map]

private theorem read64_spec_current (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    observeAt (fun raw => ofLE64 (toExecBytes raw)) bytes (take8Spec bytes pos) =
      rdU64 (remainingBytes bytes pos) := by
  unfold rdU64 take8Spec
  rw [Rd.bnd, ← take_current bytes pos 8 inside]
  cases r : takeSpec bytes pos 8 with
  | mk outcome next => cases outcome <;> rfl

private def mapRead {α β : Type} (f : α → β) (read : Slice U8 → Nat → Except String α × Nat)
    (bytes : Slice U8) (pos : Nat) : Except String β × Nat :=
  ((read bytes pos).1.map f, (read bytes pos).2)

private theorem read_many_map {α β : Type} (f : α → β) (read : Slice U8 → Nat → Except String α × Nat)
    (bytes : Slice U8) (count : Nat) :
    ∀ (pos : Nat) (front : List α),
      readManySpec (mapRead f read) bytes count (front.map f) pos =
        let run := readManySpec read bytes count front pos
        (run.1.map (List.map f), run.2) := by
  induction count with
  | zero => intros; rfl
  | succ n ih =>
    intro pos front
    unfold readManySpec
    simp only [mapRead]
    cases read bytes pos with
    | mk result after =>
      cases result with
      | error err => rfl
      | ok x =>
        simpa only [List.map_append, List.map_singleton, Except.map] using ih after (front ++ [x])

private theorem digest_list_current (bytes : Slice U8) (pos count : Nat) (inside : pos ≤ bytes.length) :
    observeAt (List.map columnDigest) bytes (readManySpec (fun b p => takeSpec b p 32) bytes count [] pos) =
      rdMany rdDig count (remainingBytes bytes pos) := by
  let raw := fun (b : Slice U8) p => takeSpec b p 32
  have reads (b : Slice U8) (p) (h : p ≤ b.length) :
      observeAt id b (mapRead columnDigest raw b p) = rdDig (remainingBytes b p) := by
    rw [← digest_spec_current b p h]
    cases actual : takeSpec b p 32 with
    | mk result after => cases result <;> simp [raw, mapRead, actual, observeAt, Except.map]
  have bounded (b : Slice U8) (p) (h : p ≤ b.length) :
      (mapRead columnDigest raw b p).2 ≤ b.length := take_step_bounded b p 32 h
  have many := read_many_current (mapRead columnDigest raw) rdDig bounded reads bytes count pos inside []
  rw [show ([] : List Dig) = ([] : List (List U8)).map columnDigest from rfl,
    read_many_map columnDigest raw bytes count pos []] at many
  cases outcome : readManySpec raw bytes count [] pos with
  | mk result after =>
    cases result <;>
      cases target : rdMany rdDig count (remainingBytes bytes pos) <;>
      simpa [outcome, target, observeAt, Except.map] using many

theorem column_spec_bounded (bytes : Slice U8) (pos rows bound path : Nat) (inside : pos ≤ bytes.length) :
    (columnSpec bytes pos rows bound path).2 ≤ bytes.length := by
  have first := take_step_bounded bytes pos 8 inside
  unfold columnSpec
  cases h0 : take8Spec bytes pos with
  | mk result next =>
    change (take8Spec bytes pos).2 ≤ bytes.length at first
    rw [h0] at first
    cases result with
    | error _ => exact first
    | ok raw =>
      dsimp only
      split
      · exact first
      · have rowRoom := many_step_bounded fpSpec fp_step_bounded bytes rows next first []
        cases h1 : readManySpec fpSpec bytes rows [] next with
        | mk words afterRows =>
          rw [h1] at rowRoom
          cases words with
          | error _ => exact rowRoom
          | ok values =>
            have saltRoom := take_step_bounded bytes afterRows 32 rowRoom
            cases h2 : takeSpec bytes afterRows 32 with
            | mk salt afterSalt =>
              rw [h2] at saltRoom
              cases salt with
              | error _ => simpa only [WireFieldReader.digestSpec, h2] using saltRoom
              | ok saltBytes =>
                have pathRoom := many_step_bounded WireFieldReader.digestSpec
                  (fun b p h => take_step_bounded b p 32 h) bytes path afterSalt saltRoom []
                cases h3 : readManySpec WireFieldReader.digestSpec bytes path [] afterSalt with
                | mk siblings afterPath =>
                  rw [h3] at pathRoom
                  cases siblings <;> simpa only [WireFieldReader.digestSpec, h2, h3] using pathRoom

private theorem fp_list_current (bytes : Slice U8) (pos rows : Nat) (inside : pos ≤ bytes.length) :
    observeAt id bytes (readManySpec fpSpec bytes rows [] pos) =
      rdMany rdFp rows (remainingBytes bytes pos) := by
  have listEq := read_many_current fpSpec rdFp fp_step_bounded fp_current bytes rows pos inside []
  cases h : rdMany rdFp rows (remainingBytes bytes pos) with
  | error _ => rw [h] at listEq; exact listEq
  | ok vals => rw [h] at listEq; cases vals; exact listEq

theorem column_spec_current (bytes : Slice U8) (pos rows bound path : Nat) (inside : pos ≤ bytes.length) :
    observeAt columnModel bytes (columnSpec bytes pos rows bound path) =
      rdColumn rows bound path (remainingBytes bytes pos) := by
  have first := read64_spec_current bytes pos inside
  have firstFit := take_step_bounded bytes pos 8 inside
  change (take8Spec bytes pos).2 ≤ bytes.length at firstFit
  unfold columnSpec rdColumn
  cases indexRead : take8Spec bytes pos with
  | mk result next =>
    rw [indexRead] at first firstFit
    cases result with
    | error message =>
      rw [Rd.bnd, ← first]
      rfl
    | ok raw =>
      let index := leNat (toExecBytes raw)
      have full : (toExecBytes raw).length = 8 := by
        unfold take8Spec takeSpec at indexRead
        split at indexRead
        · rename_i fits
          have exactRaw : raw = (bytes.val.drop pos).take 8 := by
            injection indexRead with rawEq _
            exact (Except.ok.inj rawEq).symm
          rw [exactRaw]
          simp [toExecBytes, Nat.min_eq_left (show 8 ≤ bytes.length - pos by omega)]
        · cases indexRead
      have indexFits : index < 2 ^ 64 := by
        have h := leNat_lt (toExecBytes raw)
        rwa [full] at h
      have indexValue : (ofLE64 (toExecBytes raw)).toNat = index := by
        unfold ofLE64
        change (UInt64.ofNat index).toNat = index
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt indexFits]
      have firstOk : rdU64 (remainingBytes bytes pos) =
          .ok (ofLE64 (toExecBytes raw), remainingBytes bytes next) := first.symm
      rw [Rd.bnd_of_ok firstOk, indexValue]
      change observeAt columnModel bytes
        (if index ≥ bound then (.error "private block wire: column index", next) else _) = _
      by_cases range : bound ≤ index
      · simp [range, observeAt, Rd.guard, Rd.bnd, colIdxMsg, Except.map]
      · have guard : Rd.guard (bound ≤ index) colIdxMsg (remainingBytes bytes next) =
          .ok ((), remainingBytes bytes next) := Rd.guard_enc _ range
        simp only [GE.ge, range, ↓reduceIte]
        rw [Rd.bnd_of_ok guard]
        have fieldList := fp_list_current bytes next rows firstFit
        have afterRowsFits := many_step_bounded fpSpec fp_step_bounded bytes rows next firstFit []
        rw [Rd.bnd, ← fieldList]
        cases rowRead : readManySpec fpSpec bytes rows [] next with
        | mk rowResult afterRows =>
          rw [rowRead] at afterRowsFits
          cases rowResult with
          | error message => rfl
          | ok words =>
            have salt := digest_spec_current bytes afterRows afterRowsFits
            have saltFit : (WireFieldReader.digestSpec bytes afterRows).2 ≤ bytes.length :=
              take_step_bounded bytes afterRows 32 afterRowsFits
            change observeAt columnModel bytes _ = Rd.bnd rdDig _ (remainingBytes bytes afterRows)
            rw [Rd.bnd, ← salt]
            cases saltRead : WireFieldReader.digestSpec bytes afterRows with
            | mk saltResult afterSalt =>
              rw [saltRead] at saltFit
              have saltRaw : takeSpec bytes afterRows 32 = (saltResult, afterSalt) := saltRead
              cases saltResult with
              | error message => simp only [saltRaw, saltRead, observeAt, Except.map]
              | ok saltBytes =>
                rw [saltRaw]
                have paths := digest_list_current bytes afterSalt path saltFit
                change observeAt columnModel bytes _ = Rd.bnd (rdMany rdDig path) _ (remainingBytes bytes afterSalt)
                rw [Rd.bnd, ← paths]
                cases pathRead : readManySpec WireFieldReader.digestSpec bytes path [] afterSalt with
                | mk pathResult afterPath =>
                  have pathRaw : readManySpec (fun b p => takeSpec b p 32) bytes path [] afterSalt =
                      (pathResult, afterPath) := pathRead
                  cases pathResult <;>
                    simp [saltRead, pathRaw, pathRead, observeAt, columnModel, Rd.ret, Except.map, index, toExecBytes] <;> rfl

end JointFrame

#print axioms JointFrame.column_spec_bounded
#print axioms JointFrame.column_spec_current
