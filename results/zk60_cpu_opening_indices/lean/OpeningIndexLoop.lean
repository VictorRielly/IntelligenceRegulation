import OpeningIndexInner

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace SlotVerify.OpeningIndex

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig)
open private nat_isPowerOfTwo_eq_isPow2 from TranscriptBridge

private theorem outer_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) :
    ∀ (rounds : ℕ) (self : Transcript) (n bound : Std.Usize)
      (out : alloc.vec.Vec Std.Usize) (fuel : ℕ),
      ZK60.Exec.isPow2 bound.val = true →
      out.length ≤ n.val →
      (n.val - out.length + 3) / 4 = rounds →
      rounds ≤ fuel →
      self.counter.val + rounds ≤ U64.max →
      let r := ZK60.Exec.idxLoop H bound.val fuel (modelTr self)
        (n.val - out.length) (out.val.map UScalar.val)
      ∃ out' : alloc.vec.Vec Std.Usize,
        opening_indices.indices_loop step self hash n bound out = ok (out', nativeTr r.2) ∧
        out'.val.map UScalar.val = r.1 ∧ out'.length = n.val ∧
        (nativeTr r.2).counter.val = self.counter.val + rounds := by
  intro rounds
  induction rounds with
  | zero =>
    intro self n bound out fuel _ hle hrounds _ _
    have hrem0 : n.val - out.length = 0 := by omega
    have hlen_eq : out.length = n.val := by omega
    have hnotlt : ¬ (alloc.vec.Vec.len out < n) := by
      change ¬ (out.length < n.val); omega
    have hrun : opening_indices.indices_loop step self hash n bound out = ok (out, self) := by
      unfold opening_indices.indices_loop; rw [loop]
      dsimp only [opening_indices.indices_loop.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    have hidx : ZK60.Exec.idxLoop H bound.val fuel (modelTr self) 0 (out.val.map UScalar.val) =
        (out.val.map UScalar.val, modelTr self) := by
      cases fuel <;> simp [ZK60.Exec.idxLoop]
    refine ⟨out, ?_, ?_, hlen_eq, ?_⟩
    · simpa [hrem0, hidx] using hrun
    · simp [hrem0, hidx]
    · simp [hrem0, hidx]
  | succ rounds ih =>
    intro self n bound out fuel hpow hle hrounds hfuel hctr
    have hrem_pos : 0 < n.val - out.length := by omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hlt : alloc.vec.Vec.len out < n := by change out.length < n.val; omega
      have hctr1 : self.counter.val < U64.max := by omega
      set sq := (modelTr self).squeeze H
      have h0 : (0#usize).val = 0 := by scalar_tac
      rcases inner_refines 4 n bound out sq.1 0#usize hpow (by omega) (by omega) hle with
        ⟨out1, hout1_ok, hout1_map⟩
      simp only [h0, List.drop_zero] at hout1_map
      set vals := (ZK60.Exec.chunks8 sq.1).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))
      have hvals_len : vals.length = 4 := by simp [vals, ZK60.Exec.chunks8]
      have hout1_len : out1.length = out.length + min (n.val - out.length) 4 := by
        have h1 : (out1.val.map UScalar.val).length = out1.length := List.length_map _
        rw [← h1, hout1_map, List.length_append, List.length_map, List.length_take, hvals_len]
      have sqCounter : (nativeTr sq.2).counter.val = self.counter.val + 1 := squeeze_counter H self hctr1
      have hctr_next : (nativeTr sq.2).counter.val + rounds ≤ U64.max := by omega
      have hstep : opening_indices.indices_loop step self hash n bound out =
          opening_indices.indices_loop step (nativeTr sq.2) hash n bound out1 := by
        conv_lhs =>
          unfold opening_indices.indices_loop; rw [loop]
          dsimp only [opening_indices.indices_loop.body]
        simp only [hlt, ↓reduceIte]
        rw [squeeze_refines step hash H agrees self hctr1, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hout1_ok, bind_ok, bind_ok]
        rfl
      by_cases hle4 : n.val - out.length ≤ 4
      · have hout1_eq_n : out1.length = n.val := by omega
        have hnotlt1 : ¬ (alloc.vec.Vec.len out1 < n) := by
          change ¬ (out1.length < n.val); omega
        have hrun1 : opening_indices.indices_loop step (nativeTr sq.2) hash n bound out1 =
            ok (out1, nativeTr sq.2) := by
          unfold opening_indices.indices_loop; rw [loop]
          dsimp only [opening_indices.indices_loop.body]
          simp only [hnotlt1, ↓reduceIte, bind_ok]
        have hidx_eq : ZK60.Exec.idxLoop H bound.val (fuel + 1) (modelTr self)
            (n.val - out.length) (out.val.map UScalar.val) =
            (out.val.map UScalar.val ++ vals.take (n.val - out.length), sq.2) := by
          conv_lhs => unfold ZK60.Exec.idxLoop
          simp only [show n.val - out.length ≠ 0 by omega, ↓reduceIte, hle4]
          rfl
        refine ⟨out1, ?_, ?_, hout1_eq_n, ?_⟩
        · rw [hstep, hrun1]; simp [hidx_eq]
        · simp [hidx_eq, hout1_map]
        · have roundsZero : rounds = 0 := by omega
          simpa only [hidx_eq, roundsZero, Nat.zero_add] using sqCounter
      · have hrem_next : n.val - out1.length = n.val - out.length - 4 := by omega
        have htake4 : vals.take (n.val - out.length) = vals :=
          List.take_of_length_le (by omega)
        rw [htake4] at hout1_map
        rcases ih (nativeTr sq.2) n bound out1 fuel hpow (by omega) (by omega) (by omega) hctr_next with
          ⟨out', hout'_ok, hout'_map, hout'_length, tailCounter⟩
        have hidx_eq : ZK60.Exec.idxLoop H bound.val (fuel + 1) (modelTr self)
            (n.val - out.length) (out.val.map UScalar.val) =
            ZK60.Exec.idxLoop H bound.val fuel (modelTr (nativeTr sq.2))
              (n.val - out1.length) (out1.val.map UScalar.val) := by
          conv_lhs => unfold ZK60.Exec.idxLoop
          simp only [show n.val - out.length ≠ 0 by omega, ↓reduceIte, hle4,
            modelTr_nativeTr, hrem_next, hout1_map]
          rfl
        refine ⟨out', ?_, ?_, hout'_length, ?_⟩
        · rw [hstep]; simpa [hidx_eq] using hout'_ok
        · simpa [hidx_eq] using hout'_map
        · rw [sqCounter] at tailCounter
          simpa only [hidx_eq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tailCounter

theorem indices_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (t : Transcript) (n bound : Usize) (power : ZK60.Exec.isPow2 bound.val = true)
    (room : t.counter.val + (n.val + 3) / 4 ≤ U64.max) :
    ∃ (out : alloc.vec.Vec Usize) (indices : List Nat) (ending : ZK60.Exec.Tr),
      (modelTr t).challengeIndices H n.val bound.val = some (indices, ending) ∧
      opening_indices.indices step t hash n bound = ok (out, nativeTr ending) ∧
      out.val.map UScalar.val = indices ∧ out.length = n.val ∧
      ending.counter.toNat = t.counter.val + (n.val + 3) / 4 := by
  unfold opening_indices.indices core.num.Usize.is_power_of_two UScalar.is_power_of_two
  have checked : decide bound.val.isPowerOfTwo = true := by
    rw [nat_isPowerOfTwo_eq_isPow2]
    exact power
  simp only [checked, massert, ↓reduceIte, bind_ok]
  obtain ⟨out, ran, values, length, counter⟩ := outer_refines step hash H agrees ((n.val + 3) / 4) t n bound
    (alloc.vec.Vec.with_capacity Usize n) n.val power
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) (by omega) room
  refine ⟨out, _, _, ?_, ran, values, length, counter⟩
  simp [ZK60.Exec.Tr.challengeIndices, power, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

theorem indices_not_power_of_two {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (t : Transcript) (n bound : Usize)
    (power : ZK60.Exec.isPow2 bound.val = false) :
    opening_indices.indices step t hash n bound = fail .assertionFailure ∧
      (modelTr t).challengeIndices H n.val bound.val = none := by
  unfold opening_indices.indices core.num.Usize.is_power_of_two UScalar.is_power_of_two
  have checked : decide bound.val.isPowerOfTwo = false := by
    rw [nat_isPowerOfTwo_eq_isPow2]
    exact power
  simp [checked, massert, ZK60.Exec.Tr.challengeIndices, power]

end SlotVerify.OpeningIndex

#print axioms SlotVerify.OpeningIndex.indices_refines
#print axioms SlotVerify.OpeningIndex.indices_not_power_of_two
