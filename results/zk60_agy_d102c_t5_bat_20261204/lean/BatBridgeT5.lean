/-
D102(c) Target 5 Bridge (`BatBridgeT5.lean`):
End-to-end Aeneas/Charon Rust-to-Lean equivalence for Sol's D101 Target 5
microtile suffix-grouping optimization (`a6fb204c4`, `bat_kernel.rs`):
  1. Exact 16-limb `suffix_eq` specification (`suffix_eq_eq`).
  2. Preflight soundness (`preflight_groups_sound`): whenever `preflight_groups`
     returns `ok (some (groups, keys))`, every `ValidGroupedPlan` invariant holds.
  3. Baseline per-tile worker (`add_terms_tile_eq_spec`).
  4. Grouped per-tile worker (`add_grouped_tile_eq_spec`): high-prefix `add_eq_slice`
     deposits into `scales[g][b]`, ungrouped fallback, and low-suffix `add_eq_slice`
     flushes with `!scale.is_zero()` zero-skip.
  5. Bit-for-bit `Slice field.Fp2` equivalence (`add_grouped_tile_eq_add_terms_tile`
     and `add_grouped_tile_of_preflight_eq_add_terms_tile`).
  6. Concrete non-vacuity witness on `K = AdjoinRoot (X^2 - 7)` with a full 4,096-word
     tile, two sharing depth-8 terms, and one cancelling depth-8 pair exercising the
     `!scale.is_zero()` skip (`t5_grouped_concrete_witness`).
-/
import BatBridgeT5Core

namespace D102.BatBridgeT5

open Aeneas Aeneas.Std Result
open bat_t5_spike
open ZK60.Circuit (GF)
open ZK60.Kernel.Bat (eqWeight)

/-- Computable `DecidableEq` on `field.Fp2` (uses only `UScalar` equality; zero classical axioms). -/
instance : DecidableEq field.Fp2 := fun a b =>
  if h0 : a.c0 = b.c0 then
    if h1 : a.c1 = b.c1 then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (fun h => h1 (congrArg field.Fp2.c1 h))
  else isFalse (fun h => h0 (congrArg field.Fp2.c0 h))

private theorem uscalar_rem_val_ok {ty} (x y : UScalar ty) (h : y.val ≠ 0) :
    ∃ z : UScalar ty, x % y = ok z ∧ z.val = x.val % y.val := by
  show ∃ z, UScalar.rem x y = ok z ∧ _
  unfold UScalar.rem
  have hne : (y.val != 0) = true := by simp [h]
  simp only [hne, ↓reduceIte]
  exact ⟨_, rfl, BitVec.toNat_umod⟩

private theorem vec_index_usize_ok {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]'h) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  exact slice_index_usize_ok v.slice i h

private theorem ok_none_ne_some {α : Type _} {x : α} (h : (ok (none : Option α)) = ok (some x)) : False := by
  simp only [ok.injEq] at h; cases h

private theorem loop_step_done {α β : Type _} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (ControlFlow.done y)) : loop body x = ok y := by
  rw [loop, h, bind_ok]

private theorem loop_step_cont {α β : Type _} {body : α → Result (ControlFlow α β)} {x x' : α} {y : β}
    (h : body x = ok (ControlFlow.cont x')) (hnext : loop body x' = ok y) : loop body x = ok y := by
  rw [loop, h, bind_ok]; exact hnext

private theorem ite_true_of {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr (fun hc => (hc h).elim)

/-! ### Layer 2A: Exact 16-limb `suffix_eq` specification -/

private theorem suffix_eq_loop_eq :
    ∀ (rem : ℕ) (a b : Slice field.Fp2) (i : Std.Usize),
      a.length = b.length →
      i.val ≤ a.length →
      a.length - i.val = rem →
      suffix_eq_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro a b i hlen hi hrem
    have hnotlt : ¬ (i < Slice.len a) := by change ¬ (i.val < a.length); omega
    have hbody : suffix_eq_loop.body a b i = ok (ControlFlow.done true) := by
      unfold suffix_eq_loop.body; simp only [hnotlt, ↓reduceIte]
    unfold suffix_eq_loop; rw [loop_step_done hbody]
    have ha : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at *; omega)
    have hb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at *; omega)
    simp [ha, hb]
  | succ rem ih =>
    intro a b i hlen hi hrem
    have hlt : i < Slice.len a := by change i.val < a.length; omega
    have hilt_a : i.val < a.length := by omega
    have hilt_b : i.val < b.length := by omega
    set fa := a.val[i.val]'hilt_a
    set fb := b.val[i.val]'hilt_b
    have hda : a.val.drop i.val = fa :: a.val.drop (i.val + 1) := (List.getElem_cons_drop hilt_a).symm
    have hdb : b.val.drop i.val = fb :: b.val.drop (i.val + 1) := (List.getElem_cons_drop hilt_b).symm
    by_cases hc0 : fa.c0 ≠ fb.c0
    · have hne : (fa.c0 != fb.c0) = true := by simp [hc0]
      have hbody : suffix_eq_loop.body a b i = ok (ControlFlow.done false) := by
        unfold suffix_eq_loop.body; simp only [hlt, ↓reduceIte]
        rw [slice_index_usize_ok a i hilt_a, bind_ok, slice_index_usize_ok b i hilt_b, bind_ok]
        change (if (fa.c0 != fb.c0) = true then ok (ControlFlow.done false) else _) = _
        simp only [hne, ↓reduceIte]
      unfold suffix_eq_loop; rw [loop_step_done hbody]
      have hneq : fa ≠ fb := fun h => hc0 (congrArg field.Fp2.c0 h)
      simp [hda, hdb, hneq]
    · push Not at hc0
      have heq0 : (fa.c0 != fb.c0) = false := by simp [hc0]
      by_cases hc1 : fa.c1 ≠ fb.c1
      · have hne1 : (fa.c1 != fb.c1) = true := by simp [hc1]
        have hbody : suffix_eq_loop.body a b i = ok (ControlFlow.done false) := by
          unfold suffix_eq_loop.body; simp only [hlt, ↓reduceIte]
          rw [slice_index_usize_ok a i hilt_a, bind_ok, slice_index_usize_ok b i hilt_b, bind_ok]
          change (if (fa.c0 != fb.c0) = true then _ else if (fa.c1 != fb.c1) = true then ok (ControlFlow.done false) else _) = _
          simp only [heq0, Bool.false_eq_true, ↓reduceIte, hne1]
        unfold suffix_eq_loop; rw [loop_step_done hbody]
        have hneq : fa ≠ fb := fun h => hc1 (congrArg field.Fp2.c1 h)
        simp [hda, hdb, hneq]
      · push Not at hc1
        have heq1 : (fa.c1 != fb.c1) = false := by simp [hc1]
        have h1 : (1#usize).val = 1 := by scalar_tac
        have hadd_le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
          have ha : a.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact a.property
          omega
        rcases uscalar_add_val_ok i 1#usize hadd_le with ⟨i1, hi1_ok, hi1_val⟩
        rw [h1] at hi1_val
        have hbody : suffix_eq_loop.body a b i = ok (ControlFlow.cont i1) := by
          unfold suffix_eq_loop.body; simp only [hlt, ↓reduceIte]
          rw [slice_index_usize_ok a i hilt_a, bind_ok, slice_index_usize_ok b i hilt_b, bind_ok]
          change (if (fa.c0 != fb.c0) = true then _ else if (fa.c1 != fb.c1) = true then _ else _) = _
          simp only [heq0, Bool.false_eq_true, ↓reduceIte, heq1]
          rw [hi1_ok, bind_ok]
        unfold suffix_eq_loop
        rw [loop_step_cont hbody (ih a b i1 hlen (by omega) (by omega)), hi1_val]
        have hfeq : fa = fb := by
          revert hc0 hc1; cases fa; cases fb; intro h0 h1; simp_all
        simp [hda, hdb, hfeq]

theorem suffix_eq_eq (a b : Slice field.Fp2) :
    suffix_eq a b = ok (decide (a.val = b.val)) := by
  unfold suffix_eq
  by_cases hlen : Slice.len a ≠ Slice.len b
  · have hne : (Slice.len a != Slice.len b) = true := by simp [hlen]
    simp only [hne, ↓reduceIte]
    have hneq : a.val ≠ b.val := by
      intro h
      apply hlen
      apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
      change a.val.length = b.val.length; rw [h]
    simp [hneq]
  · push Not at hlen
    have heq : (Slice.len a != Slice.len b) = false := by simp [hlen]
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have hlen_nat : a.length = b.length := by
      have := congrArg UScalar.val hlen; simpa using this
    have h0 : (0#usize).val = 0 := by scalar_tac
    rw [suffix_eq_loop_eq a.length a b 0#usize hlen_nat (by omega) (by omega)]
    simp [h0]

/-! ### Layer 2B: `ValidGroupedPlan` and `preflight_groups_sound` -/

def ValidTerm (weights_len : ℕ) (points_buf : Slice field.Fp2) (t : Term) : Prop :=
  t.column.val + t.len.val ≤ weights_len ∧
  (t.has_point = true →
    t.point_start.val + t.point_len.val ≤ points_buf.length ∧
    t.point_len.val < UScalarTy.Usize.numBits ∧
    t.len.val = 2 ^ t.point_len.val)

def ValidGroupedTerm (weights_len : ℕ) (points_buf : Slice field.Fp2)
    (keys : List (Array field.Fp2 8#usize)) (t : Term) (g : Std.U8) : Prop :=
  ValidTerm weights_len points_buf t ∧
  (g ≠ UNGROUPED →
    ∃ hg : g.val < keys.length,
      t.has_point = true ∧
      8 ≤ t.point_len.val ∧
      t.len.val ∣ t.column.val ∧
      (points_buf.val.slice t.point_start.val (t.point_start.val + t.point_len.val)).drop
        (t.point_len.val - 8) = (keys[g.val]'hg).val)

def ValidGroupedPlan (weights_len : ℕ) (terms : Slice Term) (points_buf : Slice field.Fp2)
    (groups : Slice Std.U8) (keys : Slice (Array field.Fp2 8#usize)) : Prop :=
  4096 ∣ weights_len ∧
  weights_len ≤ UScalar.max .Usize ∧
  groups.length = terms.length ∧
  keys.length ≤ 32 ∧
  ∀ (i : ℕ) (hi : i < terms.length) (hig : i < groups.length),
    ValidGroupedTerm weights_len points_buf keys.val (terms.val[i]'hi) (groups.val[i]'hig)

private theorem preflight_inner_spec :
    ∀ (rem : ℕ) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
      (suffix : Slice field.Fp2) (k : Std.Usize),
      k.val ≤ keys.length →
      keys.length - k.val = rem →
      ∃ opt : Option Std.Usize,
        preflight_groups_loop0_loop0 keys suffix k = ok opt ∧
        ∀ g, opt = some g → ∃ hg : g.val < keys.length, (keys.val[g.val]'hg).val = suffix.val := by
  intro rem
  induction rem with
  | zero =>
    intro keys suffix k hk hrem
    have hnotlt : ¬ (k < alloc.vec.Vec.len keys) := by change ¬ (k.val < keys.length); omega
    have hbody : preflight_groups_loop0_loop0.body keys suffix k = ok (ControlFlow.done none) := by
      unfold preflight_groups_loop0_loop0.body; simp only [hnotlt, ↓reduceIte]
    refine ⟨none, ?_, fun _ h => by cases h⟩
    unfold preflight_groups_loop0_loop0; exact loop_step_done hbody
  | succ rem ih =>
    intro keys suffix k hk hrem
    have hlt : k < alloc.vec.Vec.len keys := by change k.val < keys.length; omega
    have hklt : k.val < keys.val.length := by simp only [alloc.vec.Vec.length] at *; omega
    by_cases hmatch : (Array.to_slice (keys.val[k.val]'hklt)).val = suffix.val
    · have hbody : preflight_groups_loop0_loop0.body keys suffix k = ok (ControlFlow.done (some k)) := by
        unfold preflight_groups_loop0_loop0.body; simp only [hlt, ↓reduceIte]
        rw [vec_index_usize_ok keys k hklt, bind_ok]
        simp only [lift, bind_ok]
        rw [suffix_eq_eq, bind_ok]
        simp only [hmatch, decide_true, ↓reduceIte]
      refine ⟨some k, ?_, fun g hg => ?_⟩
      · unfold preflight_groups_loop0_loop0; exact loop_step_done hbody
      · cases hg; exact ⟨hklt, by simpa [Array.val_to_slice] using hmatch⟩
    · have h1 : (1#usize).val = 1 := by scalar_tac
      have hadd_le : k.val + (1#usize).val ≤ UScalar.max .Usize := by
        have hkmax : keys.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact keys.property
        omega
      rcases uscalar_add_val_ok k 1#usize hadd_le with ⟨k1, hk1_ok, hk1_val⟩
      rw [h1] at hk1_val
      have hbody : preflight_groups_loop0_loop0.body keys suffix k = ok (ControlFlow.cont k1) := by
        unfold preflight_groups_loop0_loop0.body; simp only [hlt, ↓reduceIte]
        rw [vec_index_usize_ok keys k hklt, bind_ok]
        simp only [lift, bind_ok]
        rw [suffix_eq_eq, bind_ok]
        simp only [hmatch, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hk1_ok, bind_ok]
      rcases ih keys suffix k1 (by omega) (by omega) with ⟨opt, hopt_ok, hopt_sound⟩
      refine ⟨opt, ?_, hopt_sound⟩
      unfold preflight_groups_loop0_loop0; exact loop_step_cont hbody hopt_ok

private theorem list_slice_drop_eq {α : Type _} (l : List α) (a b k : ℕ) :
    (l.slice a b).drop k = (l.drop (a + k)).take (b - a - k) := by
  simp only [List.slice, List.drop_take, List.drop_drop]

private theorem preflight_outer_sound :
    ∀ (rem : ℕ) (weights_len : Std.Usize) (terms : Slice Term) (points_buf : Slice field.Fp2)
      (keys : alloc.vec.Vec (Array field.Fp2 8#usize)) (groups : alloc.vec.Vec Std.U8)
      (shared : Bool) (idx : Std.Usize)
      (groups' : alloc.vec.Vec Std.U8) (keys' : alloc.vec.Vec (Array field.Fp2 8#usize)),
      (hidx : idx.val ≤ terms.length) →
      terms.length - idx.val = rem →
      (hglen : groups.length = idx.val) →
      keys.length ≤ 32 →
      (∀ k ∈ keys.val, ∀ x ∈ k.val, x ∈ points_buf.val) →
      (∀ (i : ℕ) (hi : i < idx.val),
        ValidGroupedTerm weights_len.val points_buf keys.val
          (terms.val[i]'(by change i < terms.length; omega))
          (groups.val[i]'(by change i < groups.length; omega))) →
      preflight_groups_loop0 weights_len terms points_buf keys groups shared idx =
        ok (some (groups', keys')) →
      ∃ (_hg'len : groups'.length = terms.length),
      keys'.length ≤ 32 ∧
      (∀ k ∈ keys'.val, ∀ x ∈ k.val, x ∈ points_buf.val) ∧
      ∀ (i : ℕ) (hi : i < terms.length) (hig : i < groups'.length),
        ValidGroupedTerm weights_len.val points_buf keys'.val
          (terms.val[i]'hi) (groups'.val[i]'hig) := by
  intro rem
  induction rem with
  | zero =>
    intro weights_len terms points_buf keys groups shared idx groups' keys' hidx hrem hglen hklen hkmem hinv hok
    unfold preflight_groups_loop0 at hok; rw [loop] at hok
    conv at hok => lhs; arg 1; dsimp only [preflight_groups_loop0.body]
    have hnotlt : ¬ (idx < Slice.len terms) := by change ¬ (idx.val < terms.length); omega
    simp only [hnotlt, ↓reduceIte] at hok
    cases shared
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
    · simp only [↓reduceIte, bind_ok, ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨by omega, hklen, hkmem, fun i hi _ => hinv i (by omega)⟩
  | succ rem ih =>
    intro weights_len terms points_buf keys groups shared idx groups' keys' hidx hrem hglen hklen hkmem hinv hok
    unfold preflight_groups_loop0 at hok; rw [loop] at hok
    conv at hok => lhs; arg 1; dsimp only [preflight_groups_loop0.body]
    have hlt : idx < Slice.len terms := by change idx.val < terms.length; omega
    have hilt : idx.val < terms.length := by omega
    simp only [hlt, ↓reduceIte] at hok
    rw [slice_index_usize_ok terms idx hilt, bind_ok] at hok
    set t := terms.val[idx.val]'hilt
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_idx : idx.val + (1#usize).val ≤ UScalar.max .Usize := by
      have htmax : terms.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact terms.property
      omega
    rcases uscalar_add_val_ok idx 1#usize hadd_idx with ⟨idx1, hidx1_ok, hidx1_val⟩
    rw [h1] at hidx1_val
    rw [hidx1_ok, bind_ok] at hok
    simp only [lift, bind_ok] at hok
    -- checked_add t.column t.len
    cases hca : Usize.checked_add t.column t.len with
    | none =>
      simp only [hca, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        bind_ok] at hok
      exact (ok_none_ne_some hok).elim
    | some endVal =>
      have hend_eq : t.column.val + t.len.val = endVal.val := by
        have hspec := Usize.checked_add_bv_spec t.column t.len
        rw [hca] at hspec; exact hspec.2.1.symm
      simp only [hca, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hok
      by_cases hgt : endVal > weights_len
      · simp only [hgt, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
      · simp only [hgt, ↓reduceIte] at hok
        have hcol_le : t.column.val + t.len.val ≤ weights_len.val := by
          have : ¬ (weights_len.val < endVal.val) := hgt; omega
        have hpush_groups : ∀ (gbyte : Std.U8),
            ∃ groups1 : alloc.vec.Vec Std.U8,
              alloc.vec.Vec.push groups gbyte = ok groups1 ∧
              groups1.val = groups.val ++ [gbyte] := by
          intro gbyte
          have hglt : groups.length < UScalar.max .Usize := by
            have htmax : terms.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact terms.property
            omega
          unfold alloc.vec.Vec.push
          have hle : groups.val.length + 1 ≤ Usize.max := by
            rw [← usize_max_eq]; simp only [alloc.vec.Vec.length] at hglt; exact hglt
          have hcond : (groups.val.length + 1 ≤ U32.max || groups.val.length + 1 ≤ Usize.max) = true := by simp [hle]
          simp only [hcond, ↓reduceDIte]
          exact ⟨_, rfl, by simp [List.concat_eq_append]⟩
        -- Case split on t.has_point
        cases hpt : t.has_point
        · -- has_point = false
          simp only [hpt, Bool.false_eq_true, ↓reduceIte] at hok
          rcases hpush_groups UNGROUPED with ⟨groups1, hg1_ok, hg1_val⟩
          rw [hg1_ok, bind_ok, bind_ok] at hok
          dsimp only at hok
          have hg1_len : groups1.length = idx1.val := by
            change groups1.val.length = idx1.val; simp only [alloc.vec.Vec.length] at hglen
            simp [hg1_val, hglen, hidx1_val]
          refine ih weights_len terms points_buf keys groups1 shared idx1 groups' keys'
            (by omega) (by omega) hg1_len hklen hkmem ?_ hok
          intro i hi
          have hgl : groups.val.length = idx.val := hglen
          have hg1l : groups1.val.length = idx.val + 1 := by simp [hg1_val, hgl]
          by_cases hil : i < idx.val
          · have hge : groups1.val[i]'(by omega) = groups.val[i]'(by omega) := by
              simp [hg1_val, List.getElem_append_left (by omega : i < groups.val.length)]
            rw [hge]; exact hinv i hil
          · have hi_eq : i = idx.val := by omega
            subst hi_eq
            have hge : groups1.val[idx.val]'(by omega) = UNGROUPED := by
              simp [hg1_val, hgl]
            rw [hge]
            refine ⟨⟨hcol_le, fun hc => by rw [hpt] at hc; cases hc⟩, fun hc => (hc rfl).elim⟩
        · -- has_point = true
          simp only [hpt, ↓reduceIte] at hok
          cases hca2 : Usize.checked_add t.point_start t.point_len with
          | none =>
            simp only [hca2, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              bind_ok] at hok
            exact (ok_none_ne_some hok).elim
          | some ptEnd =>
            have hptEnd_eq : t.point_start.val + t.point_len.val = ptEnd.val := by
              have hspec := Usize.checked_add_bv_spec t.point_start t.point_len
              rw [hca2] at hspec; exact hspec.2.1.symm
            simp only [hca2, bind_ok] at hok
            by_cases hptgt : ptEnd > Slice.len points_buf
            · simp only [hptgt, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
            · simp only [hptgt, ↓reduceIte] at hok
              have hpt_le : t.point_start.val + t.point_len.val ≤ points_buf.length := by
                have : ¬ (points_buf.length < ptEnd.val) := hptgt; omega
              rcases slice_index_range_ok points_buf t.point_start ptEnd (by omega) (by omega) with
                ⟨ptSlice, hpt_ok, hpt_val, hpt_len⟩
              rw [hpt_ok, bind_ok] at hok
              have hpt_len_eq : ptSlice.length = t.point_len.val := by omega
              have hbits_val : (UScalar.cast .Usize core.num.Usize.BITS).val = UScalarTy.Usize.numBits := by
                rw [UScalar.cast_val_eq]
                have hb : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
                  simp [core.num.Usize.BITS]
                rw [hb]
                have hlt : UScalarTy.Usize.numBits < 2 ^ UScalarTy.Usize.numBits := Nat.lt_two_pow_self
                exact Nat.mod_eq_of_lt hlt
              by_cases hge_bits : Slice.len ptSlice ≥ UScalar.cast .Usize core.num.Usize.BITS
              · simp only [hge_bits, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
              · simp only [hge_bits, ↓reduceIte] at hok
                have hpl_lt_bits : t.point_len.val < UScalarTy.Usize.numBits := by
                  have : ¬ (UScalarTy.Usize.numBits ≤ ptSlice.length) := by
                    rw [← hbits_val]; exact hge_bits
                  omega
                rcases uscalar_shl_usize_val_ok 1#usize (Slice.len ptSlice)
                    (by rw [Slice.len_val, hpt_len_eq]; exact hpl_lt_bits) with
                  ⟨shlVal, hshl_ok, hshl_val⟩
                rw [hshl_ok, bind_ok] at hok
                have hshl_eq : shlVal.val = 2 ^ t.point_len.val := by
                  rw [hshl_val]
                  have h1u : (1#usize).val = 1 := by scalar_tac
                  simp only [h1u, Nat.one_mul, Slice.len_val, hpt_len_eq]
                  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hpl_lt_bits)
                by_cases hshl_ne : shlVal ≠ t.len
                · have hne : (shlVal != t.len) = true := by simp [hshl_ne]
                  simp only [hne, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
                · push Not at hshl_ne
                  have heq_len : (shlVal != t.len) = false := by simp [hshl_ne]
                  simp only [heq_len, Bool.false_eq_true, ↓reduceIte] at hok
                  have htlen_pow : t.len.val = 2 ^ t.point_len.val := by
                    rw [← hshl_ne]; exact hshl_eq
                  have hvt : ValidTerm weights_len.val points_buf t :=
                    ⟨hcol_le, fun _ => ⟨hpt_le, hpl_lt_bits, htlen_pow⟩⟩
                  by_cases hshort : Slice.len ptSlice < SUFFIX_LOG
                  · -- short term: UNGROUPED
                    simp only [hshort, ↓reduceIte] at hok
                    rcases hpush_groups UNGROUPED with ⟨groups1, hg1_ok, hg1_val⟩
                    rw [hg1_ok, bind_ok, bind_ok] at hok
                    dsimp only at hok
                    have hg1_len : groups1.length = idx1.val := by
                      change groups1.val.length = idx1.val; simp only [alloc.vec.Vec.length] at hglen
                      simp [hg1_val, hglen, hidx1_val]
                    refine ih weights_len terms points_buf keys groups1 shared idx1 groups' keys'
                      (by omega) (by omega) hg1_len hklen hkmem ?_ hok
                    intro i hi
                    have hgl : groups.val.length = idx.val := hglen
                    have hg1l : groups1.val.length = idx.val + 1 := by simp [hg1_val, hgl]
                    by_cases hil : i < idx.val
                    · have hge : groups1.val[i]'(by omega) = groups.val[i]'(by omega) := by
                        simp [hg1_val, List.getElem_append_left (by omega : i < groups.val.length)]
                      rw [hge]; exact hinv i hil
                    · have hi_eq : i = idx.val := by omega
                      subst hi_eq
                      have hge : groups1.val[idx.val]'(by omega) = UNGROUPED := by
                        simp [hg1_val, hgl]
                      rw [hge]; exact ⟨hvt, fun hc => (hc rfl).elim⟩
                  · -- long term: point_len >= 8
                    simp only [hshort, ↓reduceIte] at hok
                    have hge8 : 8 ≤ t.point_len.val := by
                      have : ¬ (ptSlice.length < SUFFIX_LOG.val) := hshort
                      rw [hpt_len_eq, SUFFIX_LOG_val] at this; omega
                    have htlen_pos : t.len.val ≠ 0 := by rw [htlen_pow]; exact (Nat.two_pow_pos _).ne'
                    rcases uscalar_rem_val_ok t.column t.len htlen_pos with ⟨remVal, hrem_ok, hrem_val⟩
                    rw [hrem_ok, bind_ok] at hok
                    by_cases hrem_ne : remVal ≠ 0#usize
                    · have hne : (remVal != 0#usize) = true := by simp [hrem_ne]
                      simp only [hne, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
                    · push Not at hrem_ne
                      have heq0 : (remVal != 0#usize) = false := by simp [hrem_ne]
                      simp only [heq0, Bool.false_eq_true, ↓reduceIte] at hok
                      have hdvd : t.len.val ∣ t.column.val := by
                        apply Nat.dvd_of_mod_eq_zero
                        rw [← hrem_val, hrem_ne]; scalar_tac
                      rcases uscalar_sub_val_ok (Slice.len ptSlice) SUFFIX_LOG
                          (by rw [Slice.len_val, hpt_len_eq, SUFFIX_LOG_val]; omega) with
                        ⟨subOff, hsub_ok, hsub_val⟩
                      rw [Slice.len_val, hpt_len_eq, SUFFIX_LOG_val] at hsub_val
                      rw [hsub_ok, bind_ok] at hok
                      have hsuf_ok : ∃ suf : Slice field.Fp2,
                          core.slice.index.Slice.index
                            (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp2)
                            ptSlice { start := subOff } = ok suf ∧
                          suf.val = ptSlice.val.drop (t.point_len.val - 8) ∧
                          suf.length = 8 := by
                        simp only [core.slice.index.Slice.index,
                          core.slice.index.SliceIndexRangeFromUsizeSlice.index]
                        have hle : subOff.val ≤ ptSlice.length := by omega
                        simp only [hle, ↓reduceIte]
                        refine ⟨_, rfl, by simp [Slice.getElem!_val_drop, hsub_val], ?_⟩
                        simp only [Slice.length] at hpt_len_eq ⊢
                        simp [hsub_val, hpt_len_eq]; omega
                      rcases hsuf_ok with ⟨suf, hsuf_ok, hsuf_val, hsuf_len⟩
                      rw [hsuf_ok, bind_ok] at hok
                      have h0u : (0#usize).val = 0 := by scalar_tac
                      rcases preflight_inner_spec keys.length keys suf 0#usize (by omega) (by omega) with
                        ⟨opt, hfound, hfound_sound⟩
                      rw [hfound, bind_ok] at hok
                      cases opt with
                      | some g =>
                        dsimp only at hok
                        rcases hfound_sound g rfl with ⟨hg_lt, hg_eq⟩
                        set gbyte : Std.U8 := UScalar.cast .U8 g
                        have hgbyte_val : gbyte.val = g.val := by
                          rw [UScalar.cast_val_eq]
                          change g.val % 256 = g.val
                          exact Nat.mod_eq_of_lt (by omega)
                        rcases hpush_groups gbyte with ⟨groups1, hg1_ok, hg1_val⟩
                        rw [hg1_ok, bind_ok, bind_ok] at hok
                        dsimp only at hok
                        have hg1_len : groups1.length = idx1.val := by
                          change groups1.val.length = idx1.val; simp only [alloc.vec.Vec.length] at hglen
                          simp [hg1_val, hglen, hidx1_val]
                        refine ih weights_len terms points_buf keys groups1 true idx1 groups' keys'
                          (by omega) (by omega) hg1_len hklen hkmem ?_ hok
                        intro i hi
                        have hgl : groups.val.length = idx.val := hglen
                        have hg1l : groups1.val.length = idx.val + 1 := by simp [hg1_val, hgl]
                        by_cases hil : i < idx.val
                        · have hge : groups1.val[i]'(by omega) = groups.val[i]'(by omega) := by
                            simp [hg1_val, List.getElem_append_left (by omega : i < groups.val.length)]
                          rw [hge]; exact hinv i hil
                        · have hi_eq : i = idx.val := by omega
                          subst hi_eq
                          have hge : groups1.val[idx.val]'(by omega) = gbyte := by
                            simp [hg1_val, hgl]
                          rw [hge]
                          refine ⟨hvt, fun _ => ⟨by rw [hgbyte_val]; exact hg_lt, hpt, hge8, hdvd, ?_⟩⟩
                          rw [← hptEnd_eq] at hpt_val
                          rw [← hpt_val, ← hsuf_val]
                          simpa [hgbyte_val] using hg_eq.symm
                      | none =>
                        dsimp only at hok
                        by_cases hfull : alloc.vec.Vec.len keys = MAX_GROUPS
                        · simp only [hfull, ↓reduceIte, bind_ok] at hok; exact (ok_none_ne_some hok).elim
                        · simp only [hfull, ↓reduceIte] at hok
                          have hk_lt32 : keys.length < 32 := by
                            have hne : keys.length ≠ 32 := by
                              intro hc; apply hfull; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
                              change keys.length = MAX_GROUPS.val; rw [MAX_GROUPS_val]; exact hc
                            omega
                          have hsufl : suf.val.length = 8 := hsuf_len
                          have hsidx : ∀ (j : Std.Usize) (hj : j.val < 8),
                              Slice.index_usize suf j = ok (suf.val[j.val]'(by omega)) :=
                            fun j hj => slice_index_usize_ok suf j (by omega)
                          have h0v : (0#usize).val = 0 := by scalar_tac
                          have h1v : (1#usize).val = 1 := by scalar_tac
                          have h2v : (2#usize).val = 2 := by scalar_tac
                          have h3v : (3#usize).val = 3 := by scalar_tac
                          have h4v : (4#usize).val = 4 := by scalar_tac
                          have h5v : (5#usize).val = 5 := by scalar_tac
                          have h6v : (6#usize).val = 6 := by scalar_tac
                          have h7v : (7#usize).val = 7 := by scalar_tac
                          rw [hsidx 0#usize (by omega), bind_ok,
                              hsidx 1#usize (by omega), bind_ok,
                              hsidx 2#usize (by omega), bind_ok,
                              hsidx 3#usize (by omega), bind_ok,
                              hsidx 4#usize (by omega), bind_ok,
                              hsidx 5#usize (by omega), bind_ok,
                              hsidx 6#usize (by omega), bind_ok,
                              hsidx 7#usize (by omega), bind_ok] at hok
                          set newKey : Array field.Fp2 8#usize := Array.make 8#usize
                            [suf.val[(0#usize).val]'(by omega), suf.val[(1#usize).val]'(by omega),
                             suf.val[(2#usize).val]'(by omega), suf.val[(3#usize).val]'(by omega),
                             suf.val[(4#usize).val]'(by omega), suf.val[(5#usize).val]'(by omega),
                             suf.val[(6#usize).val]'(by omega), suf.val[(7#usize).val]'(by omega)]
                          have hnewKey_val : newKey.val = suf.val := by
                            refine List.ext_getElem (by simp [newKey, hsufl]) (fun j hj1 hj2 => ?_)
                            have hj8 : j < 8 := by simpa [newKey] using hj1
                            simp only [newKey, Array.make_val, h0v, h1v, h2v, h3v, h4v, h5v, h6v, h7v]
                            interval_cases j <;> rfl
                          have hpush_k : ∃ keys1 : alloc.vec.Vec (Array field.Fp2 8#usize),
                              alloc.vec.Vec.push keys newKey = ok keys1 ∧
                              keys1.val = keys.val ++ [newKey] := by
                            have hklt : keys.length < UScalar.max .Usize := by
                              have := usize_max_ge_4096; omega
                            unfold alloc.vec.Vec.push
                            have hle : keys.val.length + 1 ≤ Usize.max := by
                              rw [← usize_max_eq]; simp only [alloc.vec.Vec.length] at hklt; exact hklt
                            have hcond : (keys.val.length + 1 ≤ U32.max || keys.val.length + 1 ≤ Usize.max) = true := by simp [hle]
                            simp only [hcond, ↓reduceDIte]
                            exact ⟨_, rfl, by simp [List.concat_eq_append]⟩
                          rcases hpush_k with ⟨keys1, hk1_ok, hk1_val⟩
                          rw [hk1_ok, bind_ok] at hok
                          set gbyte : Std.U8 := UScalar.cast .U8 (alloc.vec.Vec.len keys)
                          have hgbyte_val : gbyte.val = keys.length := by
                            rw [UScalar.cast_val_eq]
                            simp only [alloc.vec.Vec.len_val]
                            change keys.length % 256 = keys.length
                            exact Nat.mod_eq_of_lt (by omega)
                          rcases hpush_groups gbyte with ⟨groups1, hg1_ok, hg1_val⟩
                          rw [hg1_ok, bind_ok, bind_ok] at hok
                          dsimp only at hok
                          have hg1_len : groups1.length = idx1.val := by
                            change groups1.val.length = idx1.val; simp only [alloc.vec.Vec.length] at hglen
                            simp [hg1_val, hglen, hidx1_val]
                          have hk1_len : keys1.length = keys.length + 1 := by
                            change keys1.val.length = keys.val.length + 1; simp [hk1_val]
                          have hk1_mem : ∀ k ∈ keys1.val, ∀ x ∈ k.val, x ∈ points_buf.val := by
                            intro k hk x hx
                            rw [hk1_val, List.mem_append, List.mem_singleton] at hk
                            rcases hk with hk | rfl
                            · exact hkmem k hk x hx
                            · rw [hnewKey_val, hsuf_val] at hx
                              have hx1 := List.mem_of_mem_drop hx
                              rw [hpt_val] at hx1
                              simp only [List.slice] at hx1
                              exact List.mem_of_mem_drop (List.mem_of_mem_take hx1)
                          refine ih weights_len terms points_buf keys1 groups1 shared idx1 groups' keys'
                            (by omega) (by omega) hg1_len (by omega) hk1_mem ?_ hok
                          intro i hi
                          have hgl : groups.val.length = idx.val := hglen
                          have hg1l : groups1.val.length = idx.val + 1 := by simp [hg1_val, hgl]
                          have hkl : keys.val.length = keys.length := rfl
                          have hk1l : keys1.val.length = keys.length + 1 := hk1_len
                          by_cases hil : i < idx.val
                          · have hge : groups1.val[i]'(by omega) = groups.val[i]'(by omega) := by
                              simp [hg1_val, List.getElem_append_left (by omega : i < groups.val.length)]
                            rw [hge]
                            rcases hinv i hil with ⟨hvt_i, hgr_i⟩
                            refine ⟨hvt_i, fun hne => ?_⟩
                            rcases hgr_i hne with ⟨hg_i, hpt_i, h8_i, hdvd_i, hsuf_i⟩
                            refine ⟨by omega, hpt_i, h8_i, hdvd_i, ?_⟩
                            have hke : keys1.val[(groups.val[i]'(by omega)).val]'(by omega) =
                                keys.val[(groups.val[i]'(by omega)).val]'hg_i := by
                              simp [hk1_val, List.getElem_append_left hg_i]
                            rw [hke]; exact hsuf_i
                          · have hi_eq : i = idx.val := by omega
                            subst hi_eq
                            have hge : groups1.val[idx.val]'(by omega) = gbyte := by
                              simp [hg1_val, hgl]
                            rw [hge]
                            refine ⟨hvt, fun _ => ⟨by omega, hpt, hge8, hdvd, ?_⟩⟩
                            have hke : keys1.val[gbyte.val]'(by omega) = newKey := by
                              have hge_len : gbyte.val = keys.val.length := hgbyte_val
                              simp only [hk1_val, hge_len, List.getElem_append_right (le_refl _),
                                Nat.sub_self, List.getElem_cons_zero]
                            rw [hke, hnewKey_val, ← hptEnd_eq] at *
                            rw [← hpt_val, ← hsuf_val]

theorem preflight_groups_sound_aux (weights_len : Std.Usize) (terms : Slice Term)
    (points_buf : Slice field.Fp2)
    (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
    (hok : preflight_groups weights_len terms points_buf = ok (some (groups, keys))) :
    ValidGroupedPlan weights_len.val terms points_buf groups.deref keys.deref ∧
    (∀ k ∈ keys.deref.val, ∀ x ∈ k.val, x ∈ points_buf.val) := by
  unfold preflight_groups at hok
  rcases TILE_WORDS_ok with ⟨tw, htw_ok, htw_val⟩
  rw [htw_ok, bind_ok] at hok
  rcases uscalar_rem_val_ok weights_len tw (by omega) with ⟨remVal, hrem_ok, hrem_val⟩
  rw [htw_val] at hrem_val
  rw [hrem_ok, bind_ok] at hok
  by_cases hne : remVal ≠ 0#usize
  · have hne' : (remVal != 0#usize) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hok; exact (ok_none_ne_some hok).elim
  · push Not at hne
    have heq0 : (remVal != 0#usize) = false := by simp [hne]
    simp only [heq0, Bool.false_eq_true, ↓reduceIte] at hok
    have hdvd : 4096 ∣ weights_len.val := by
      apply Nat.dvd_of_mod_eq_zero; rw [← hrem_val, hne]; scalar_tac
    have h0 : (0#usize).val = 0 := by scalar_tac
    rcases preflight_outer_sound terms.length weights_len terms points_buf
        (alloc.vec.Vec.with_capacity (Array field.Fp2 8#usize) MAX_GROUPS)
        (alloc.vec.Vec.with_capacity Std.U8 (Slice.len terms)) false 0#usize groups keys
        (by omega) (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0])
        (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
        (fun i hi => by omega) hok with ⟨hglen, hklen, hkmem, hall⟩
    have hw_le : weights_len.val ≤ UScalar.max .Usize := by
      simp only [UScalar.max]; have := weights_len.hBounds; omega
    refine ⟨⟨hdvd, hw_le, ?_, ?_, ?_⟩, ?_⟩
    · simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]; exact hglen
    · simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]; exact hklen
    · intro i hi hig
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      exact hall i hi (by simpa [alloc.vec.Vec.deref, Slice.length, Slice.from_val] using hig)
    · simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hkmem

theorem preflight_groups_sound (weights_len : Std.Usize) (terms : Slice Term)
    (points_buf : Slice field.Fp2)
    (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
    (hok : preflight_groups weights_len terms points_buf = ok (some (groups, keys))) :
    ValidGroupedPlan weights_len.val terms points_buf groups.deref keys.deref :=
  (preflight_groups_sound_aux weights_len terms points_buf groups keys hok).1

theorem preflight_groups_keys_mem (weights_len : Std.Usize) (terms : Slice Term)
    (points_buf : Slice field.Fp2)
    (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
    (hok : preflight_groups weights_len terms points_buf = ok (some (groups, keys))) :
    ∀ k ∈ keys.deref.val, ∀ x ∈ k.val, x ∈ points_buf.val :=
  (preflight_groups_sound_aux weights_len terms points_buf groups keys hok).2

/-! ### Layer 3: Mathematical Specs & Equivalence of `add_terms_tile` and `add_grouped_tile` -/

section TileEquiv

variable {K : Type} [Field K] [Algebra GF K] (U : K)

def termContribK (points_buf : List field.Fp2) (t : Term) (pos : ℕ) : K :=
  if t.column.val ≤ pos ∧ pos < t.column.val + t.len.val then
    if t.has_point then
      elemK U t.amount *
        eqWeight ((points_buf.slice t.point_start.val (t.point_start.val + t.point_len.val)).map (elemK U))
          (pos - t.column.val)
    else
      elemK U t.amount
  else 0

def termsSumK (points_buf : List field.Fp2) (ts : List Term) (pos : ℕ) : K :=
  (ts.map (fun t => termContribK U points_buf t pos)).sum

def groupHighContribK (points_buf : List field.Fp2) (t : Term) (g_term : Std.U8)
    (g_target : ℕ) (start b : ℕ) : K :=
  if g_term ≠ UNGROUPED ∧ g_term.val = g_target ∧
     t.column.val ≤ start + b * 256 ∧ start + b * 256 < t.column.val + t.len.val then
    elemK U t.amount *
      eqWeight ((points_buf.slice t.point_start.val (t.point_start.val + (t.point_len.val - 8))).map (elemK U))
        ((start + b * 256 - t.column.val) / 256)
  else 0

def termsUngroupedSumK (points_buf : List field.Fp2) (ts : List Term) (gs : List Std.U8) (pos : ℕ) : K :=
  ((ts.zip gs).map (fun p => if p.2 = UNGROUPED then termContribK U points_buf p.1 pos else 0)).sum

def termsGroupHighSumK (points_buf : List field.Fp2) (ts : List Term) (gs : List Std.U8)
    (g_target start b : ℕ) : K :=
  ((ts.zip gs).map (fun p => groupHighContribK U points_buf p.1 p.2 g_target start b)).sum

/-- Helper: `elemK` of a `setSlice!` updated list at index `k`. -/
private theorem getElem_setSlice_cases {α : Type _} (l sub : List α) (a k : ℕ)
    (_ha : a + sub.length ≤ l.length) (hk : k < l.length) :
    (l.setSlice! a sub)[k]'(by simp [hk]) =
      if h : a ≤ k ∧ k < a + sub.length then sub[k - a]'(by omega) else l[k]'hk := by
  have hget : (l.setSlice! a sub)[k]? =
      some (if h : a ≤ k ∧ k < a + sub.length then sub[k - a]'(by omega) else l[k]'hk) := by
    by_cases h1 : k < a
    · rw [List.setSlice!_getElem?_prefix l sub a k h1, List.getElem?_eq_getElem hk]
      have hnot : ¬ (a ≤ k ∧ k < a + sub.length) := by omega
      simp [hnot]
    · by_cases h2 : k < a + sub.length
      · rw [List.setSlice!_getElem?_middle l sub a k ⟨by omega, by omega, hk⟩,
          List.getElem?_eq_getElem (by omega)]
        have hyes : a ≤ k ∧ k < a + sub.length := ⟨by omega, h2⟩
        simp [hyes]
      · rw [List.setSlice!_getElem?_suffix l sub a k (by omega), List.getElem?_eq_getElem hk]
        have hnot : ¬ (a ≤ k ∧ k < a + sub.length) := by omega
        simp [hnot]
  rw [List.getElem?_eq_getElem (by simp [hk])] at hget
  exact Option.some.inj hget

private theorem getElem_eq_setSlice_cases {α : Type _} {l' l sub : List α} {a k : ℕ}
    (heq : l' = l.setSlice! a sub) (ha : a + sub.length ≤ l.length) (hk : k < l.length) :
    l'[k]'(by rw [heq]; simp [hk]) =
      if h : a ≤ k ∧ k < a + sub.length then sub[k - a]'(by omega) else l[k]'hk := by
  subst heq; exact getElem_setSlice_cases l sub a k ha hk

private theorem canonList_setSlice {l sub : List field.Fp2} {a : ℕ}
    (ha : a + sub.length ≤ l.length) (hl : canonList l) (hsub : canonList sub) :
    canonList (l.setSlice! a sub) := by
  intro y hy
  rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
  have hkl : k < l.length := by simpa using hk
  rw [getElem_setSlice_cases l sub a k ha hkl]
  split_ifs with h
  · exact hsub _ (List.getElem_mem _)
  · exact hl _ (List.getElem_mem _)

private theorem canonList_slice {l : List field.Fp2} {a b : ℕ} (hl : canonList l) :
    canonList (l.slice a b) := by
  intro y hy
  simp only [List.slice] at hy
  exact hl y (List.mem_of_mem_drop (List.mem_of_mem_take hy))

/-- Shared single-term direct update step (`add_eq_slice` or `add_const_slice` on a slice range),
used by both `add_terms_tile_loop` and the ungrouped branch of `add_grouped_tile_loop0`. -/
private theorem apply_term_range_step (hU : U ^ 2 = algebraMap GF K 7)
    {α : Type _} (wrap : Slice field.Fp2 → α)
    (weights_len : ℕ) (dst : Slice field.Fp2) (start endU lo hiU : Std.Usize)
    (points_buf : Slice field.Fp2) (t : Term)
    (hend : endU.val = start.val + dst.length)
    (hlo_val : lo.val = max start.val t.column.val)
    (hhi_val : hiU.val = min endU.val (t.column.val + t.len.val))
    (hlo_lt_hi : lo.val < hiU.val)
    (hvt : ValidTerm weights_len points_buf t)
    (hcdst : canonList dst.val) (hcpt : canonList points_buf.val)
    (hcamt : (toExecFp2 t.amount).Canon) :
    ∃ dst1 : Slice field.Fp2,
      (do
        let i4 ← lo - start
        let i5 ← hiU - start
        let (range, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2) dst
            { start := i4, «end» := i5 }
        if t.has_point
        then
          let i6 ← t.point_start + t.point_len
          let point ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2) points_buf
              { start := t.point_start, «end» := i6 }
          let i7 ← lo - t.column
          let range1 ← add_eq_slice range i7 t.len point t.amount
          ok (wrap (index_mut_back range1))
        else
          let range1 ← add_const_slice range t.amount
          ok (wrap (index_mut_back range1))) = ok (wrap dst1) ∧
      ∃ (hlen : dst1.length = dst.length),
      canonList dst1.val ∧
      ∀ (k : ℕ) (hk : k < dst.length),
        elemK U (dst1.val[k]'(by change k < dst1.length; omega)) =
          elemK U (dst.val[k]'hk) + termContribK U points_buf.val t (start.val + k) := by
  rcases uscalar_sub_val_ok lo start (by omega) with ⟨i4, hi4_ok, hi4_val⟩
  rcases uscalar_sub_val_ok hiU start (by omega) with ⟨i5, hi5_ok, hi5_val⟩
  rcases slice_index_mut_range_ok dst i4 i5 (by omega) (by omega) with
    ⟨range, back, hmut_ok, hrange_val, hrange_len, hback⟩
  rw [hi4_ok, bind_ok, hi5_ok, bind_ok, hmut_ok, bind_ok_pair]
  cases hpt : t.has_point
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcrange : canonList range.val := by rw [hrange_val]; exact canonList_slice hcdst
    rcases add_const_slice_eq U range t.amount hcrange hcamt with
      ⟨range1, hr1_ok, hr1_len, hcr1, hr1_k⟩
    rw [hr1_ok, bind_ok]
    have hlen_r1 : range1.val.length = i5.val - i4.val := by simp only [Slice.length] at hr1_len hrange_len; omega
    have hlen_d : dst.val.length = dst.length := rfl
    refine ⟨back range1, rfl, by simp [Slice.length, hback], ?_, ?_⟩
    · rw [hback]; exact canonList_setSlice (by omega) hcdst hcr1
    · intro k hk
      have hk_eq := getElem_eq_setSlice_cases (hback range1) (by omega) hk
      simp only [hk_eq]
      by_cases hin : i4.val ≤ k ∧ k < i4.val + range1.val.length
      · simp only [hin, and_self, ↓reduceDIte]
        have h1 := hr1_k (k - i4.val) (by simp only [Slice.length] at hrange_len ⊢; omega)
        have hrv : range.val[k - i4.val]'(by simp only [Slice.length] at hrange_len ⊢; omega) = dst.val[k]'hk := by
          simp only [hrange_val, List.slice, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [h1, hrv]
        have htin : t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val := by omega
        simp [termContribK, htin, hpt]
      · simp only [hin, ↓reduceDIte]
        have htout : ¬ (t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val) := by omega
        simp [termContribK, htout]
  · simp only [↓reduceIte]
    rcases hvt.2 hpt with ⟨hpt_le, _, htlen_pow⟩
    have hpt_max : t.point_start.val + t.point_len.val ≤ UScalar.max .Usize := by
      have hpmax : points_buf.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact points_buf.property
      omega
    rcases uscalar_add_val_ok t.point_start t.point_len hpt_max with ⟨i6, hi6_ok, hi6_val⟩
    rcases slice_index_range_ok points_buf t.point_start i6 (by omega) (by omega) with
      ⟨point, hpoint_ok, hpoint_val, hpoint_len⟩
    rcases uscalar_sub_val_ok lo t.column (by omega) with ⟨i7, hi7_ok, hi7_val⟩
    have hcpoint : canonList point.val := by rw [hpoint_val]; exact canonList_slice hcpt
    have hcrange : canonList range.val := by rw [hrange_val]; exact canonList_slice hcdst
    rcases add_eq_slice_eq_eqWeight U hU point range i7 t.len t.amount
        (by rw [htlen_pow]; congr 1; omega) (by omega) (by omega) hcpoint hcrange hcamt with
      ⟨range1, hr1_ok, hr1_len, hcr1, hr1_k⟩
    rw [hi6_ok, bind_ok, hpoint_ok, bind_ok, hi7_ok, bind_ok, hr1_ok, bind_ok]
    have hlen_r1 : range1.val.length = i5.val - i4.val := by simp only [Slice.length] at hr1_len hrange_len; omega
    have hlen_d : dst.val.length = dst.length := rfl
    refine ⟨back range1, rfl, by simp [Slice.length, hback], ?_, ?_⟩
    · rw [hback]; exact canonList_setSlice (by omega) hcdst hcr1
    · intro k hk
      have hk_eq := getElem_eq_setSlice_cases (hback range1) (by omega) hk
      simp only [hk_eq]
      by_cases hin : i4.val ≤ k ∧ k < i4.val + range1.val.length
      · simp only [hin, and_self, ↓reduceDIte]
        have h1 := hr1_k (k - i4.val) (by simp only [Slice.length] at hrange_len ⊢; omega)
        have hrv : range.val[k - i4.val]'(by simp only [Slice.length] at hrange_len ⊢; omega) = dst.val[k]'hk := by
          simp only [hrange_val, List.slice, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [h1, hrv]
        have htin : t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val := by omega
        have hsub : i7.val + (k - i4.val) = start.val + k - t.column.val := by omega
        simp [termContribK, htin, hpt, hpoint_val, hi6_val, hsub]
      · simp only [hin, ↓reduceDIte]
        have htout : ¬ (t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val) := by omega
        simp [termContribK, htout]

/-! #### Baseline per-tile worker `add_terms_tile` -/

private theorem add_terms_tile_loop_eq (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (rem : ℕ) (weights_len : ℕ) (dst : Slice field.Fp2) (start endU : Std.Usize)
      (terms : Slice Term) (points_buf : Slice field.Fp2) (i : Std.Usize),
      i.val ≤ terms.length →
      terms.length - i.val = rem →
      endU.val = start.val + dst.length →
      endU.val ≤ weights_len →
      weights_len ≤ UScalar.max .Usize →
      canonList dst.val →
      canonList points_buf.val →
      (∀ t ∈ terms.val, ValidTerm weights_len points_buf t ∧ (toExecFp2 t.amount).Canon) →
      ∃ out : Slice field.Fp2,
        add_terms_tile_loop dst start terms points_buf endU i = ok out ∧
        ∃ (hlen : out.length = dst.length),
        canonList out.val ∧
        ∀ (k : ℕ) (hk : k < dst.length),
          elemK U (out.val[k]'(by change k < out.length; omega)) =
            elemK U (dst.val[k]'hk) + termsSumK U points_buf.val (terms.val.drop i.val) (start.val + k) := by
  intro rem
  induction rem with
  | zero =>
    intro weights_len dst start endU terms points_buf i hi hrem hend hwl hwmax hcdst hcpt hterms
    have hnotlt : ¬ (i < Slice.len terms) := by change ¬ (i.val < terms.length); omega
    have hbody : add_terms_tile_loop.body start terms points_buf endU dst i = ok (ControlFlow.done dst) := by
      unfold add_terms_tile_loop.body; simp only [hnotlt, ↓reduceIte]
    have hrun : add_terms_tile_loop dst start terms points_buf endU i = ok dst := by
      unfold add_terms_tile_loop; exact loop_step_done hbody
    refine ⟨dst, hrun, rfl, hcdst, fun k hk => ?_⟩
    have hd : terms.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at *; omega)
    simp [termsSumK, hd]
  | succ rem ih =>
    intro weights_len dst start endU terms points_buf i hi hrem hend hwl hwmax hcdst hcpt hterms
    have hlt : i < Slice.len terms := by change i.val < terms.length; omega
    have hilt : i.val < terms.length := by omega
    set t := terms.val[i.val]'hilt
    rcases hterms t (List.getElem_mem hilt) with ⟨hvt, hcamt⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_i : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have htmax : terms.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact terms.property
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_i with ⟨i2, hi2_ok, hi2_val⟩
    rw [h1] at hi2_val
    rcases uscalar_add_val_ok t.column t.len (by have := hvt.1; omega) with ⟨tEnd, htEnd_ok, htEnd_val⟩
    set lo := core.cmp.impls.OrdUsize.max start t.column
    set hiU := core.cmp.impls.OrdUsize.min endU tEnd
    have hlo_val : lo.val = max start.val t.column.val := by simp [lo]
    have hhi_val : hiU.val = min endU.val (t.column.val + t.len.val) := by simp [hiU, htEnd_val]
    have hdrop : terms.val.drop i.val = t :: terms.val.drop (i.val + 1) :=
      (List.getElem_cons_drop hilt).symm
    by_cases hge : lo ≥ hiU
    · rcases ih weights_len dst start endU terms points_buf i2 (by omega) (by omega) hend hwl hwmax
          hcdst hcpt hterms with ⟨out, hout_ok, hout_len, hcout, hkeq⟩
      have hbody : add_terms_tile_loop.body start terms points_buf endU dst i = ok (ControlFlow.cont (dst, i2)) := by
        unfold add_terms_tile_loop.body
        simp only [hlt, ↓reduceIte]
        rw [slice_index_usize_ok terms i hilt, bind_ok, hi2_ok, bind_ok]
        simp only [lift, bind_ok]
        rw [htEnd_ok, bind_ok]
        change (if lo ≥ hiU then ok (ControlFlow.cont (dst, i2)) else _) = _
        simp only [hge, ↓reduceIte]
      have hrun : add_terms_tile_loop dst start terms points_buf endU i = ok out := by
        unfold add_terms_tile_loop; exact loop_step_cont hbody hout_ok
      refine ⟨out, hrun, hout_len, hcout, fun k hk => ?_⟩
      rw [hkeq k hk, hdrop, hi2_val]
      have hout_t : ¬ (t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val) := by
        have : hiU.val ≤ lo.val := hge; omega
      simp [termsSumK, termContribK, hout_t]
    · have hlo_lt_hi : lo.val < hiU.val := by
        have : ¬ (hiU.val ≤ lo.val) := hge; omega
      rcases apply_term_range_step U hU
          (fun d => (ControlFlow.cont (d, i2) : ControlFlow (Slice field.Fp2 × Std.Usize) (Slice field.Fp2)))
          weights_len dst start endU lo hiU points_buf t
          hend hlo_val hhi_val hlo_lt_hi hvt hcdst hcpt hcamt with
        ⟨dst1, hstep_ok, hdst1_len, hcdst1, hdst1_k⟩
      rcases ih weights_len dst1 start endU terms points_buf i2 (by omega) (by omega)
          (by omega) hwl hwmax hcdst1 hcpt hterms with ⟨out, hout_ok, hout_len, hcout, hkeq⟩
      have hbody : add_terms_tile_loop.body start terms points_buf endU dst i = ok (ControlFlow.cont (dst1, i2)) := by
        unfold add_terms_tile_loop.body
        simp only [hlt, ↓reduceIte]
        rw [slice_index_usize_ok terms i hilt, bind_ok, hi2_ok, bind_ok]
        simp only [lift, bind_ok]
        rw [htEnd_ok, bind_ok]
        change (if lo ≥ hiU then _ else _) = _
        simp only [hge, ↓reduceIte]
        exact hstep_ok
      have hrun : add_terms_tile_loop dst start terms points_buf endU i = ok out := by
        unfold add_terms_tile_loop; exact loop_step_cont hbody hout_ok
      refine ⟨out, hrun, by omega, hcout, fun k hk => ?_⟩
      rw [hkeq k (by omega), hdst1_k k hk, hdrop, hi2_val]
      simp only [termsSumK, List.map_cons, List.sum_cons]; ring

theorem add_terms_tile_eq_spec (hU : U ^ 2 = algebraMap GF K 7)
    (weights_len : ℕ) (dst : Slice field.Fp2) (start : Std.Usize)
    (terms : Slice Term) (points_buf : Slice field.Fp2)
    (hbound : start.val + dst.length ≤ weights_len)
    (hwmax : weights_len ≤ UScalar.max .Usize)
    (hcdst : canonList dst.val) (hcpt : canonList points_buf.val)
    (hterms : ∀ t ∈ terms.val, ValidTerm weights_len points_buf t ∧ (toExecFp2 t.amount).Canon) :
    ∃ out : Slice field.Fp2,
      add_terms_tile dst start terms points_buf = ok out ∧
      ∃ (hlen : out.length = dst.length),
      canonList out.val ∧
      ∀ (k : ℕ) (hk : k < dst.length),
        elemK U (out.val[k]'(by change k < out.length; omega)) =
          elemK U (dst.val[k]'hk) + termsSumK U points_buf.val terms.val (start.val + k) := by
  unfold add_terms_tile
  dsimp only
  rcases uscalar_add_val_ok start (Slice.len dst) (by rw [Slice.len_val]; omega) with ⟨endU, hend_ok, hend_val⟩
  rw [hend_ok, bind_ok]
  have h0 : (0#usize).val = 0 := by scalar_tac
  rcases add_terms_tile_loop_eq U hU terms.length weights_len dst start endU terms points_buf 0#usize
      (by omega) (by omega) (by simpa using hend_val) (by simpa using hend_val.symm ▸ hbound) hwmax
      hcdst hcpt hterms with ⟨out, hok, hlen, hc, hkeq⟩
  refine ⟨out, hok, hlen, hc, fun k hk => ?_⟩
  simpa [h0] using hkeq k hk

/-! #### T5 Grouped per-tile worker `add_grouped_tile` -/

private def canonScales (scales : Array (Array field.Fp2 16#usize) 32#usize) : Prop :=
  ∀ (g : ℕ) (hg : g < 32) (b : ℕ) (hb : b < 16),
    (toExecFp2 ((scales.val[g]'(by rw [scales.property]; scalar_tac)).val[b]'(by
      rw [(scales.val[g]'(by rw [scales.property]; scalar_tac)).property]; scalar_tac))).Canon

private def scaleAt (scales : Array (Array field.Fp2 16#usize) 32#usize)
    (g : ℕ) (hg : g < 32) (b : ℕ) (hb : b < 16) : field.Fp2 :=
  (scales.val[g]'(by rw [scales.property]; scalar_tac)).val[b]'(by
    rw [(scales.val[g]'(by rw [scales.property]; scalar_tac)).property]; scalar_tac)

set_option maxHeartbeats 800000 in
private theorem add_grouped_tile_loop0_eq (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (rem : ℕ) (weights_len : ℕ) (dst : Slice field.Fp2) (start endU : Std.Usize)
      (terms : Slice Term) (points_buf : Slice field.Fp2) (groups : Slice Std.U8)
      (keys : Slice (Array field.Fp2 8#usize))
      (scales : Array (Array field.Fp2 16#usize) 32#usize) (i : Std.Usize),
      i.val ≤ terms.length →
      terms.length - i.val = rem →
      (hdst4 : dst.length = 4096) →
      4096 ∣ start.val →
      endU.val = start.val + 4096 →
      endU.val ≤ weights_len →
      ValidGroupedPlan weights_len terms points_buf groups keys →
      canonList dst.val →
      canonList points_buf.val →
      (∀ t ∈ terms.val, (toExecFp2 t.amount).Canon) →
      canonScales scales →
      ∃ (dst' : Slice field.Fp2) (scales' : Array (Array field.Fp2 16#usize) 32#usize),
        add_grouped_tile_loop0 dst start terms points_buf groups endU scales i = ok (dst', scales') ∧
        ∃ (hlen : dst'.length = 4096),
        canonList dst'.val ∧
        canonScales scales' ∧
        (∀ (k : ℕ) (hk : k < 4096),
          elemK U (dst'.val[k]'(by change k < dst'.length; omega)) =
            elemK U (dst.val[k]'(by change k < dst.length; omega)) +
              termsUngroupedSumK U points_buf.val (terms.val.drop i.val) (groups.val.drop i.val) (start.val + k)) ∧
        (∀ (g : ℕ) (hg : g < 32) (b : ℕ) (hb : b < 16),
          elemK U (scaleAt scales' g hg b hb) =
            elemK U (scaleAt scales g hg b hb) +
              termsGroupHighSumK U points_buf.val (terms.val.drop i.val) (groups.val.drop i.val) g start.val b) := by
  intro rem
  induction rem with
  | zero =>
    intro weights_len dst start endU terms points_buf groups keys scales i hi hrem hdst4 hdiv hend hwl
      hplan hcdst hcpt hamt hcsc
    have hnotlt : ¬ (i < Slice.len terms) := by change ¬ (i.val < terms.length); omega
    have hbody : add_grouped_tile_loop0.body start terms points_buf groups endU dst scales i =
        ok (ControlFlow.done (dst, scales)) := by
      unfold add_grouped_tile_loop0.body; simp only [hnotlt, ↓reduceIte]
    have hrun : add_grouped_tile_loop0 dst start terms points_buf groups endU scales i = ok (dst, scales) := by
      unfold add_grouped_tile_loop0; exact loop_step_done hbody
    refine ⟨dst, scales, hrun, hdst4, hcdst, hcsc, ?_, ?_⟩
    · intro k hk
      have hd : terms.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at *; omega)
      simp [termsUngroupedSumK, hd]
    · intro g hg b hb
      have hd : terms.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at *; omega)
      simp [termsGroupHighSumK, hd]
  | succ rem ih =>
    intro weights_len dst start endU terms points_buf groups keys scales i hi hrem hdst4 hdiv hend hwl
      hplan hcdst hcpt hamt hcsc
    rcases hplan with ⟨hwdvd, hwmax, hglen, hklen, hvtg⟩
    have hlt : i < Slice.len terms := by change i.val < terms.length; omega
    have hilt : i.val < terms.length := by omega
    have hig : i.val < groups.length := by omega
    set t := terms.val[i.val]'hilt
    set grp := groups.val[i.val]'hig
    have hvtg_i : ValidGroupedTerm weights_len points_buf keys.val t grp := hvtg i.val hilt hig
    rcases hvtg_i with ⟨hvt, hgr⟩
    have hcamt : (toExecFp2 t.amount).Canon := hamt t (List.getElem_mem hilt)
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_i : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have htmax : terms.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact terms.property
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_i with ⟨i2, hi2_ok, hi2_val⟩
    rw [h1] at hi2_val
    rcases uscalar_add_val_ok t.column t.len (by have := hvt.1; omega) with ⟨tEnd, htEnd_ok, htEnd_val⟩
    set lo := core.cmp.impls.OrdUsize.max start t.column
    set hiU := core.cmp.impls.OrdUsize.min endU tEnd
    have hlo_val : lo.val = max start.val t.column.val := by simp [lo]
    have hhi_val : hiU.val = min endU.val (t.column.val + t.len.val) := by simp [hiU, htEnd_val]
    have hdrop_t : terms.val.drop i.val = t :: terms.val.drop (i.val + 1) := (List.getElem_cons_drop hilt).symm
    have hdrop_g : groups.val.drop i.val = grp :: groups.val.drop (i.val + 1) := (List.getElem_cons_drop hig).symm
    have hassert_cond : (decide (lo ≥ hiU) || (decide (¬ ((grp != UNGROUPED) = true)) || t.has_point)) = true := by
      by_cases h1c : lo ≥ hiU
      · simp [h1c]
      · by_cases h2c : grp = UNGROUPED
        · simp [h2c]
        · rcases hgr h2c with ⟨_, hpt, _, _, _⟩
          rw [hpt, Bool.or_true, Bool.or_true]
    by_cases hge : lo ≥ hiU
    · rcases ih weights_len dst start endU terms points_buf groups keys scales i2 (by omega) (by omega)
          hdst4 hdiv hend hwl ⟨hwdvd, hwmax, hglen, hklen, hvtg⟩ hcdst hcpt hamt hcsc with
        ⟨dst', scales', hout_ok, hdst'_len, hcdst', hcsc', hdst'_k, hsc'_gb⟩
      have hbody : add_grouped_tile_loop0.body start terms points_buf groups endU dst scales i =
          ok (ControlFlow.cont (dst, scales, i2)) := by
        unfold add_grouped_tile_loop0.body
        simp only [hlt, ↓reduceIte]
        rw [slice_index_usize_ok terms i hilt, bind_ok, slice_index_usize_ok groups i hig, bind_ok,
          hi2_ok, bind_ok]
        simp only [lift, bind_ok]
        rw [htEnd_ok, bind_ok]
        change (do
          massert ((decide (lo ≥ hiU) || (decide (¬ ((grp != UNGROUPED) = true)) || t.has_point)))
          if lo ≥ hiU then ok (ControlFlow.cont (dst, scales, i2)) else _) = _
        rw [hassert_cond, show massert true = ok () from rfl, bind_tc_ok]
        simp only [hge, ↓reduceIte]
      have hrun : add_grouped_tile_loop0 dst start terms points_buf groups endU scales i = ok (dst', scales') := by
        unfold add_grouped_tile_loop0; exact loop_step_cont hbody hout_ok
      refine ⟨dst', scales', hrun, hdst'_len, hcdst', hcsc', ?_, ?_⟩
      · intro k hk
        rw [hdst'_k k hk, hdrop_t, hdrop_g, hi2_val]
        have hout_t : ¬ (t.column.val ≤ start.val + k ∧ start.val + k < t.column.val + t.len.val) := by
          have : hiU.val ≤ lo.val := hge; omega
        simp [termsUngroupedSumK, termContribK, hout_t]
      · intro g hg b hb
        rw [hsc'_gb g hg b hb, hdrop_t, hdrop_g, hi2_val]
        have hout_b : ¬ (t.column.val ≤ start.val + b * 256 ∧ start.val + b * 256 < t.column.val + t.len.val) := by
          have : hiU.val ≤ lo.val := hge; omega
        simp [termsGroupHighSumK, groupHighContribK, hout_b]
    · have hlo_lt_hi : lo.val < hiU.val := by have : ¬ (hiU.val ≤ lo.val) := hge; omega
      by_cases hgr_ne : grp ≠ UNGROUPED
      · -- Grouped long term: deposit into `scales[grp]` via `add_eq_slice`
        rcases hgr hgr_ne with ⟨hg_lt, hpt, hge8, hdvd, hsuf_eq⟩
        rcases hvt.2 hpt with ⟨hpt_le, _, htlen_pow⟩
        have h256_dvd_len : 256 ∣ t.len.val := by
          rw [htlen_pow, show t.point_len.val = (t.point_len.val - 8) + 8 by omega, pow_add]
          exact ⟨2 ^ (t.point_len.val - 8), by norm_num; ring⟩
        have h256_dvd_col : 256 ∣ t.column.val := dvd_trans h256_dvd_len hdvd
        have h256_dvd_start : 256 ∣ start.val := dvd_trans (⟨16, by norm_num⟩ : 256 ∣ 4096) hdiv
        have h256_dvd_end : 256 ∣ endU.val := by
          rw [hend]; exact dvd_add h256_dvd_start ⟨16, by norm_num⟩
        have h256_dvd_lo : 256 ∣ lo.val := by
          rw [hlo_val]; rcases le_total start.val t.column.val with h | h
          · rw [max_eq_right h]; exact h256_dvd_col
          · rw [max_eq_left h]; exact h256_dvd_start
        have h256_dvd_hi : 256 ∣ hiU.val := by
          rw [hhi_val]; rcases le_total endU.val (t.column.val + t.len.val) with h | h
          · rw [min_eq_left h]; exact h256_dvd_end
          · rw [min_eq_right h]; exact dvd_add h256_dvd_col h256_dvd_len
        rcases uscalar_sub_val_ok t.point_len SUFFIX_LOG (by rw [SUFFIX_LOG_val]; omega) with
          ⟨i4, hi4_ok, hi4_val⟩
        rw [SUFFIX_LOG_val] at hi4_val
        have hi5_max : t.point_start.val + i4.val ≤ UScalar.max .Usize := by
          have hpmax : points_buf.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact points_buf.property
          omega
        rcases uscalar_add_val_ok t.point_start i4 hi5_max with ⟨i5, hi5_ok, hi5_val⟩
        rcases slice_index_range_ok points_buf t.point_start i5 (by omega) (by omega) with
          ⟨high, hhigh_ok, hhigh_val, hhigh_len⟩
        have hgrp_lt32 : grp.val < 32 := by
          have : keys.val.length ≤ 32 := hklen; omega
        set grpU : Std.Usize := UScalar.cast .Usize grp
        have hgrpU_val : grpU.val = grp.val := by
          rw [UScalar.cast_val_eq]
          have := usize_numBits_ge_32
          have hpow : 256 < 2 ^ UScalarTy.Usize.numBits := by
            have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) this
            omega
          exact Nat.mod_eq_of_lt (by omega)
        have hsc32 : scales.val.length = 32 := by rw [scales.property]; scalar_tac
        rcases array_index_mut_usize_ok scales grpU (by omega) with ⟨backSc, hmutSc_ok, hbackSc⟩
        set row := scales.val[grpU.val]'(by omega)
        rcases uscalar_sub_val_ok lo start (by omega) with ⟨i6, hi6_ok, hi6_val⟩
        rcases MICROTILE_WORDS_ok with ⟨mw, hmw_ok, hmw_val⟩
        rcases uscalar_div_val_ok i6 mw (by omega) with ⟨i8, hi8_ok, hi8_val⟩
        rcases uscalar_sub_val_ok hiU start (by omega) with ⟨i9, hi9_ok, hi9_val⟩
        rcases uscalar_div_val_ok i9 mw (by omega) with ⟨i10, hi10_ok, hi10_val⟩
        rw [hmw_val] at hi8_val hi10_val
        have h16u : (16#usize).val = 16 := by scalar_tac
        rcases array_index_mut_range_ok row i8 i10 (by omega) (by omega) with
          ⟨sSub, backRow, hmutRow_ok, hsSub_val, hsSub_len, hbackRow⟩
        rcases uscalar_sub_val_ok lo t.column (by omega) with ⟨i11, hi11_ok, hi11_val⟩
        rcases uscalar_div_val_ok i11 mw (by omega) with ⟨i12, hi12_ok, hi12_val⟩
        rcases uscalar_div_val_ok t.len mw (by omega) with ⟨i13, hi13_ok, hi13_val⟩
        rw [hmw_val] at hi12_val hi13_val
        have hhi_span : i13.val = 2 ^ high.length := by
          have heq_len : high.length = t.point_len.val - 8 := by omega
          rw [hi13_val, htlen_pow, heq_len]
          have hpl : t.point_len.val = (t.point_len.val - 8) + 8 := by omega
          conv_lhs => rw [hpl]
          rw [pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num, Nat.mul_div_cancel _ (by omega)]
        have hi8_lt_i10 : i8.val < i10.val := by
          rcases h256_dvd_lo with ⟨ql, hql⟩
          rcases h256_dvd_hi with ⟨qh, hqh⟩
          rcases h256_dvd_start with ⟨qs, hqs⟩
          omega
        have hhi_bound : i12.val + sSub.length ≤ i13.val := by
          rcases h256_dvd_lo with ⟨ql, hql⟩
          rcases h256_dvd_hi with ⟨qh, hqh⟩
          rcases h256_dvd_start with ⟨qs, hqs⟩
          rcases h256_dvd_col with ⟨qc, hqc⟩
          rcases h256_dvd_len with ⟨qlen, hqlen⟩
          omega
        have hcrow : canonList row.val := by
          intro y hy; rcases List.mem_iff_getElem.mp hy with ⟨b, hb, rfl⟩
          have hb16 : b < 16 := by rw [row.property] at hb; scalar_tac
          have := hcsc grpU.val (by omega) b hb16
          simpa [scaleAt, row] using this
        have hcsSub : canonList sSub.val := by rw [hsSub_val]; exact canonList_slice hcrow
        have hchigh : canonList high.val := by rw [hhigh_val]; exact canonList_slice hcpt
        rcases add_eq_slice_eq_eqWeight U hU high sSub i12 i13 t.amount hhi_span (by omega) hhi_bound
            hchigh hcsSub hcamt with ⟨s1, hs1_ok, hs1_len, hcs1, hs1_k⟩
        set row1 := backRow s1
        set scales1 := backSc row1
        have hrow1_val : row1.val = row.val.setSlice! i8.val s1.val := hbackRow s1 (by omega)
        have hscales1_val : scales1.val = scales.val.set grpU.val row1 := hbackSc row1
        have hcsc1 : canonScales scales1 := by
          intro g hg b hb
          by_cases hgg : g = grpU.val
          · subst hgg
            have hget : scales1.val[grpU.val]'(by rw [scales1.property]; scalar_tac) = row1 := by
              simp [hscales1_val]
            have hcr1 : canonList row1.val := by
              rw [hrow1_val]
              have hrow16 : row.val.length = 16 := by rw [row.property]; scalar_tac
              have hs1l : s1.val.length = i10.val - i8.val := by simp only [Slice.length] at hs1_len hsSub_len; omega
              exact canonList_setSlice (by omega) hcrow hcs1
            have := hcr1 _ (List.getElem_mem (by rw [row1.property]; scalar_tac : b < row1.val.length))
            simpa [hget] using this
          · have hget : scales1.val[g]'(by rw [scales1.property]; scalar_tac) =
                scales.val[g]'(by rw [scales.property]; scalar_tac) := by
              simp [hscales1_val, List.getElem_set_ne (Ne.symm hgg)]
            simpa [hget] using hcsc g hg b hb
        rcases ih weights_len dst start endU terms points_buf groups keys scales1 i2 (by omega) (by omega)
            hdst4 hdiv hend hwl ⟨hwdvd, hwmax, hglen, hklen, hvtg⟩ hcdst hcpt hamt hcsc1 with
          ⟨dst', scales', hout_ok, hdst'_len, hcdst', hcsc', hdst'_k, hsc'_gb⟩
        have hbody : add_grouped_tile_loop0.body start terms points_buf groups endU dst scales i =
            ok (ControlFlow.cont (dst, scales1, i2)) := by
          unfold add_grouped_tile_loop0.body
          simp only [hlt, ↓reduceIte]
          rw [slice_index_usize_ok terms i hilt, bind_ok, slice_index_usize_ok groups i hig, bind_ok,
            hi2_ok, bind_ok]
          simp only [lift, bind_ok]
          rw [htEnd_ok, bind_ok]
          have hne_b : (grp != UNGROUPED) = true := by simp [hgr_ne]
          change (do
            massert ((decide (lo ≥ hiU) || (decide (¬ ((grp != UNGROUPED) = true)) || t.has_point)))
            if lo ≥ hiU then _ else if (grp != UNGROUPED) = true then _ else _) = _
          rw [hassert_cond, show massert true = ok () from rfl, bind_tc_ok]
          simp only [hge, ↓reduceIte, hne_b]
          rw [hi4_ok, bind_ok, hi5_ok, bind_ok, hhigh_ok, bind_ok]
          rw [hmutSc_ok, bind_ok_pair, hi6_ok, bind_ok, hmw_ok, bind_ok, hi8_ok, bind_ok,
            hi9_ok, bind_ok, hi10_ok, bind_ok, hmutRow_ok, bind_ok_pair, hi11_ok, bind_ok,
            hi12_ok, bind_ok, hi13_ok, bind_ok, hs1_ok, bind_ok]
        have hrun : add_grouped_tile_loop0 dst start terms points_buf groups endU scales i = ok (dst', scales') := by
          unfold add_grouped_tile_loop0; exact loop_step_cont hbody hout_ok
        refine ⟨dst', scales', hrun, hdst'_len, hcdst', hcsc', ?_, ?_⟩
        · intro k hk
          rw [hdst'_k k hk, hdrop_t, hdrop_g, hi2_val]
          simp [termsUngroupedSumK, hgr_ne]
        · intro g hg b hb
          rw [hsc'_gb g hg b hb, hdrop_t, hdrop_g, hi2_val]
          simp only [termsGroupHighSumK, List.zip_cons_cons, List.map_cons, List.sum_cons]
          by_cases hgg : g = grp.val
          · subst hgg
            have hget : scaleAt scales1 grp.val hg b hb = row1.val[b]'(by rw [row1.property]; scalar_tac) := by
              unfold scaleAt
              have hsc_set : scales1.val[grp.val]'(by rw [scales1.property]; scalar_tac) = row1 := by
                simp [hscales1_val, hgrpU_val]
              simp [hsc_set]
            have hrow16 : row.val.length = 16 := by rw [row.property]; scalar_tac
            have hs1l : s1.val.length = i10.val - i8.val := by simp only [Slice.length] at hs1_len hsSub_len; omega
            have hrow1_b := getElem_eq_setSlice_cases hrow1_val (by omega : i8.val + s1.val.length ≤ row.val.length) (by omega : b < row.val.length)
            rw [hget, hrow1_b]
            have hrow_sc : row.val[b]'(by omega) = scaleAt scales grp.val hg b hb := by
              simp [scaleAt, row, hgrpU_val]
            by_cases hin : i8.val ≤ b ∧ b < i8.val + s1.val.length
            · simp only [hin, and_self, ↓reduceDIte]
              have h1 := hs1_k (b - i8.val) (by simp only [Slice.length] at hsSub_len ⊢; omega)
              have hsv : sSub.val[b - i8.val]'(by simp only [Slice.length] at hsSub_len ⊢; omega) = scaleAt scales grp.val hg b hb := by
                rw [← hrow_sc]
                simp only [hsSub_val, List.slice, List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [h1, hsv]
              rcases h256_dvd_lo with ⟨ql, hql⟩
              rcases h256_dvd_hi with ⟨qh, hqh⟩
              rcases h256_dvd_start with ⟨qs, hqs⟩
              rcases h256_dvd_col with ⟨qc, hqc⟩
              rcases h256_dvd_len with ⟨qlen, hqlen⟩
              have hbin : t.column.val ≤ start.val + b * 256 ∧ start.val + b * 256 < t.column.val + t.len.val := by omega
              have hidx_eq : i12.val + (b - i8.val) = (start.val + b * 256 - t.column.val) / 256 := by omega
              rw [groupHighContribK, ite_true_of ⟨hgr_ne, rfl, hbin⟩]
              simp only [hhigh_val, hi5_val, hi4_val, hidx_eq]
              ring
            · simp only [hin, ↓reduceDIte, hrow_sc]
              rcases h256_dvd_lo with ⟨ql, hql⟩
              rcases h256_dvd_hi with ⟨qh, hqh⟩
              rcases h256_dvd_start with ⟨qs, hqs⟩
              rcases h256_dvd_col with ⟨qc, hqc⟩
              rcases h256_dvd_len with ⟨qlen, hqlen⟩
              have hbout : ¬ (t.column.val ≤ start.val + b * 256 ∧ start.val + b * 256 < t.column.val + t.len.val) := by omega
              simp only [groupHighContribK, hbout, and_false, ↓reduceIte]; ring
          · have hget : scaleAt scales1 g hg b hb = scaleAt scales g hg b hb := by
              unfold scaleAt
              have hsc_set : scales1.val[g]'(by rw [scales1.property]; scalar_tac) =
                  scales.val[g]'(by rw [scales.property]; scalar_tac) := by
                simp [hscales1_val, List.getElem_set_ne (by omega : grpU.val ≠ g)]
              simp [hsc_set]
            rw [hget]
            have hneq_g : grp.val ≠ g := fun h => hgg h.symm
            simp only [groupHighContribK, hneq_g, false_and, and_false, ↓reduceIte]; ring
      · -- Ungrouped term: apply directly to `dst` via shared `apply_term_range_step`
        push Not at hgr_ne
        rcases apply_term_range_step U hU
            (fun d => (ControlFlow.cont (d, scales, i2) :
              ControlFlow (Slice field.Fp2 × Array (Array field.Fp2 16#usize) 32#usize × Std.Usize)
                (Slice field.Fp2 × Array (Array field.Fp2 16#usize) 32#usize)))
            weights_len dst start endU lo hiU points_buf t
            (by omega) hlo_val hhi_val hlo_lt_hi hvt hcdst hcpt hcamt with
          ⟨dst1, hstep_ok, hdst1_len, hcdst1, hdst1_k⟩
        rcases ih weights_len dst1 start endU terms points_buf groups keys scales i2 (by omega) (by omega)
            (by omega) hdiv hend hwl ⟨hwdvd, hwmax, hglen, hklen, hvtg⟩ hcdst1 hcpt hamt hcsc with
          ⟨dst', scales', hout_ok, hdst'_len, hcdst', hcsc', hdst'_k, hsc'_gb⟩
        have hbody : add_grouped_tile_loop0.body start terms points_buf groups endU dst scales i =
            ok (ControlFlow.cont (dst1, scales, i2)) := by
          unfold add_grouped_tile_loop0.body
          simp only [hlt, ↓reduceIte]
          rw [slice_index_usize_ok terms i hilt, bind_ok, slice_index_usize_ok groups i hig, bind_ok,
            hi2_ok, bind_ok]
          simp only [lift, bind_ok]
          rw [htEnd_ok, bind_ok]
          have hne_b : (grp != UNGROUPED) = false := by simp [hgr_ne]
          change (do
            massert ((decide (lo ≥ hiU) || (decide (¬ ((grp != UNGROUPED) = true)) || t.has_point)))
            if lo ≥ hiU then _ else if (grp != UNGROUPED) = true then _ else _) = _
          rw [hassert_cond, show massert true = ok () from rfl, bind_tc_ok]
          simp only [hge, ↓reduceIte, hne_b, Bool.false_eq_true]
          exact hstep_ok
        have hrun : add_grouped_tile_loop0 dst start terms points_buf groups endU scales i = ok (dst', scales') := by
          unfold add_grouped_tile_loop0; exact loop_step_cont hbody hout_ok
        refine ⟨dst', scales', hrun, hdst'_len, hcdst', hcsc', ?_, ?_⟩
        · intro k hk
          rw [hdst'_k k hk, hdst1_k k (by omega), hdrop_t, hdrop_g, hi2_val]
          simp only [termsUngroupedSumK, List.zip_cons_cons, List.map_cons, List.sum_cons,
            hgr_ne, ↓reduceIte]; ring
        · intro g hg b hb
          rw [hsc'_gb g hg b hb, hdrop_t, hdrop_g, hi2_val]
          simp [termsGroupHighSumK, groupHighContribK, hgr_ne]

/-! #### Flush loops (`add_grouped_tile_loop1_loop0` and `add_grouped_tile_loop1`) -/

private theorem add_grouped_tile_flush_inner_eq (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (rem : ℕ) (dst : Slice field.Fp2) (keys : Slice (Array field.Fp2 8#usize))
      (scales : Array (Array field.Fp2 16#usize) 32#usize) (g b : Std.Usize),
      b.val ≤ 16 →
      16 - b.val = rem →
      (hdst4 : dst.length = 4096) →
      (hglt : g.val < keys.length) →
      (hklen : keys.length ≤ 32) →
      canonList dst.val →
      canonList (keys.val[g.val]'(by change g.val < keys.length; omega)).val →
      canonScales scales →
      ∃ dst' : Slice field.Fp2,
        add_grouped_tile_loop1_loop0 dst keys scales g b = ok dst' ∧
        ∃ (hlen : dst'.length = 4096),
        canonList dst'.val ∧
        ∀ (b0 j0 : ℕ) (hb0 : b0 < 16) (hj0 : j0 < 256),
          elemK U (dst'.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst'.length; omega)) =
            elemK U (dst.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst.length; omega)) +
              if b.val ≤ b0 then
                elemK U (scaleAt scales g.val (by omega) b0 hb0) *
                  eqWeight ((keys.val[g.val]'(by change g.val < keys.length; omega)).val.map (elemK U)) j0
              else 0 := by
  intro rem
  induction rem with
  | zero =>
    intro dst keys scales g b hb hrem hdst4 hglt hklen hcdst hckey hcsc
    rcases MICROTILES_PER_TILE_ok with ⟨mpt, hmpt_ok, hmpt_val⟩
    have hnotlt : ¬ (b < mpt) := by change ¬ (b.val < mpt.val); omega
    have hbody : add_grouped_tile_loop1_loop0.body keys scales g dst b = ok (ControlFlow.done dst) := by
      unfold add_grouped_tile_loop1_loop0.body; rw [hmpt_ok, bind_ok]; simp only [hnotlt, ↓reduceIte]
    have hrun : add_grouped_tile_loop1_loop0 dst keys scales g b = ok dst := by
      unfold add_grouped_tile_loop1_loop0; exact loop_step_done hbody
    refine ⟨dst, hrun, hdst4, hcdst, fun b0 j0 hb0 hj0 => ?_⟩
    have hnb : ¬ (b.val ≤ b0) := by omega
    simp [hnb]
  | succ rem ih =>
    intro dst keys scales g b hb hrem hdst4 hglt hklen hcdst hckey hcsc
    rcases MICROTILES_PER_TILE_ok with ⟨mpt, hmpt_ok, hmpt_val⟩
    have hlt : b < mpt := by change b.val < mpt.val; omega
    have hblt : b.val < 16 := by omega
    have hsc32 : scales.val.length = 32 := by rw [scales.property]; scalar_tac
    set row := scales.val[g.val]'(by omega)
    have hrow16 : row.val.length = 16 := by rw [row.property]; scalar_tac
    set sc := row.val[b.val]'(by omega)
    have hsc_eq : sc = scaleAt scales g.val (by omega) b.val hblt := rfl
    have hcsc_b : (toExecFp2 sc).Canon := hcsc g.val (by omega) b.val hblt
    have h1 : (1#usize).val = 1 := by scalar_tac
    have h4096 := usize_max_ge_4096
    rcases uscalar_add_val_ok b 1#usize (by omega) with ⟨b2, hb2_ok, hb2_val⟩
    rw [h1] at hb2_val
    -- One microtile step (zero-skip or depth-8 `add_eq_slice`)
    have hstep : ∃ dst1 : Slice field.Fp2,
        (if decide (sc.c0 = 0#u64 ∧ sc.c1 = 0#u64) = true then ok dst else do
          let i1 ← MICROTILE_WORDS
          let i2 ← b * i1
          let i3 ← b + 1#usize
          let i4 ← i3 * i1
          let (s, index_mut_back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2) dst { start := i2, «end» := i4 }
          let a1 ← Slice.index_usize keys g
          let s1 ← lift (Array.to_slice a1)
          let s2 ← add_eq_slice s 0#usize i1 s1 sc
          ok (index_mut_back s2)) = ok dst1 ∧
        ∃ (hlen : dst1.length = 4096),
        canonList dst1.val ∧
        ∀ (b0 j0 : ℕ) (hb0 : b0 < 16) (hj0 : j0 < 256),
          elemK U (dst1.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst1.length; omega)) =
            elemK U (dst.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst.length; omega)) +
              if b0 = b.val then
                elemK U sc * eqWeight ((keys.val[g.val]'(by simp only [Slice.length] at *; omega)).val.map (elemK U)) j0
              else 0 := by
      by_cases hz : sc.c0 = 0#u64 ∧ sc.c1 = 0#u64
      · simp only [hz, and_self, decide_true, ↓reduceIte]
        have hsc0 : elemK U sc = 0 := (elemK_eq_zero_iff U hU hcsc_b).mpr hz
        refine ⟨dst, rfl, hdst4, hcdst, fun b0 j0 hb0 hj0 => ?_⟩
        by_cases heqb : b0 = b.val <;> simp [heqb, hsc0]
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases MICROTILE_WORDS_ok with ⟨mw, hmw_ok, hmw_val⟩
        rcases uscalar_mul_val_ok b mw (by rw [hmw_val]; omega) with ⟨i2, hi2_ok, hi2_val⟩
        rcases uscalar_mul_val_ok b2 mw (by rw [hmw_val]; omega) with ⟨i4, hi4_ok, hi4_val⟩
        rw [hmw_val] at hi2_val hi4_val
        rcases slice_index_mut_range_ok dst i2 i4 (by omega) (by omega) with
          ⟨sSub, back, hmut_ok, hsSub_val, hsSub_len, hback⟩
        have hcsSub : canonList sSub.val := by rw [hsSub_val]; exact canonList_slice hcdst
        set keyArr := keys.val[g.val]'(by simp only [Slice.length] at *; omega)
        have hkey_len : (Array.to_slice keyArr).length = 8 := by
          simp
        have h0u : (0#usize).val = 0 := by scalar_tac
        rcases add_eq_slice_eq_eqWeight U hU (Array.to_slice keyArr) sSub 0#usize mw sc
            (by rw [hmw_val, hkey_len]; norm_num) (by omega) (by rw [hmw_val]; omega)
            (by simpa [Array.val_to_slice] using hckey) hcsSub hcsc_b with
          ⟨s2, hs2_ok, hs2_len, hcs2, hs2_k⟩
        rw [hmw_ok, bind_ok, hi2_ok, bind_ok, hb2_ok, bind_ok, hi4_ok, bind_ok,
          hmut_ok, bind_ok_pair, slice_index_usize_ok keys g hglt, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok]
        have hdst_vl : dst.val.length = 4096 := hdst4
        have hs2_vl : s2.val.length = 256 := by simp only [Slice.length] at hs2_len hsSub_len; omega
        refine ⟨back s2, rfl, by simp [Slice.length, hback, hdst4], ?_, ?_⟩
        · rw [hback]; exact canonList_setSlice (by omega) hcdst hcs2
        · intro b0 j0 hb0 hj0
          have hk_eq := getElem_eq_setSlice_cases (hback s2) (by omega : i2.val + s2.val.length ≤ dst.val.length) (by omega : b0 * 256 + j0 < dst.val.length)
          simp only [hk_eq]
          by_cases heqb : b0 = b.val
          · subst heqb
            have hin : i2.val ≤ b.val * 256 + j0 ∧ b.val * 256 + j0 < i2.val + s2.val.length := by omega
            simp only [hin, and_self, ↓reduceDIte, ↓reduceIte]
            have h1 := hs2_k j0 (by simp only [Slice.length] at hsSub_len ⊢; omega)
            have hsub_idx : b.val * 256 + j0 - i2.val = j0 := by omega
            have hsv : sSub.val[j0]'(by simp only [Slice.length] at hsSub_len ⊢; omega) =
                dst.val[b.val * 256 + j0]'(by change b.val * 256 + j0 < dst.length; omega) := by
              simp only [hsSub_val, List.slice, List.getElem_take, List.getElem_drop]
              congr 1; omega
            simp only [hsub_idx]
            rw [h1, hsv]
            simp [h0u, Array.val_to_slice, keyArr]
          · have hnot : ¬ (i2.val ≤ b0 * 256 + j0 ∧ b0 * 256 + j0 < i2.val + s2.val.length) := by omega
            simp [hnot, heqb]
    rcases hstep with ⟨dst1, hstep_ok, hdst1_len, hcdst1, hdst1_k⟩
    rcases ih dst1 keys scales g b2 (by omega) (by omega) hdst1_len hglt hklen hcdst1 hckey hcsc with
      ⟨dst', hout_ok, hdst'_len, hcdst', hdst'_k⟩
    have hbody : add_grouped_tile_loop1_loop0.body keys scales g dst b = ok (ControlFlow.cont (dst1, b2)) := by
      unfold add_grouped_tile_loop1_loop0.body
      rw [hmpt_ok, bind_ok]
      simp only [hlt, ↓reduceIte]
      rw [array_index_usize_ok scales g (by omega), bind_ok,
        array_index_usize_ok row b (by omega), bind_ok, fp2_is_zero_eq, bind_ok]
      rw [hstep_ok, bind_ok, hb2_ok, bind_ok]
    have hrun : add_grouped_tile_loop1_loop0 dst keys scales g b = ok dst' := by
      unfold add_grouped_tile_loop1_loop0; exact loop_step_cont hbody hout_ok
    refine ⟨dst', hrun, hdst'_len, hcdst', fun b0 j0 hb0 hj0 => ?_⟩
    rw [hdst'_k b0 j0 hb0 hj0, hdst1_k b0 j0 hb0 hj0, hb2_val, hsc_eq]
    by_cases hltb : b0 < b.val
    · have h1 : ¬ (b.val ≤ b0) := by omega
      have h2 : ¬ (b.val + 1 ≤ b0) := by omega
      have h3 : b0 ≠ b.val := by omega
      simp [h1, h2, h3]
    · by_cases heqb : b0 = b.val
      · subst heqb
        have h2 : ¬ (b.val + 1 ≤ b.val) := by omega
        simp [h2]
      · have h1 : b.val ≤ b0 := by omega
        have h2 : b.val + 1 ≤ b0 := by omega
        simp [h1, h2, heqb]

private theorem add_grouped_tile_flush_outer_eq (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (rem : ℕ) (dst : Slice field.Fp2) (keys : Slice (Array field.Fp2 8#usize))
      (scales : Array (Array field.Fp2 16#usize) 32#usize) (g : Std.Usize),
      g.val ≤ keys.length →
      keys.length - g.val = rem →
      (hklen : keys.length ≤ 32) →
      (hdst4 : dst.length = 4096) →
      canonList dst.val →
      (∀ (idx : ℕ) (hi : idx < keys.length), canonList (keys.val[idx]'hi).val) →
      canonScales scales →
      ∃ dst' : Slice field.Fp2,
        add_grouped_tile_loop1 dst keys scales g = ok dst' ∧
        ∃ (hlen : dst'.length = 4096),
        canonList dst'.val ∧
        ∀ (b0 j0 : ℕ) (hb0 : b0 < 16) (hj0 : j0 < 256),
          elemK U (dst'.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst'.length; omega)) =
            elemK U (dst.val[b0 * 256 + j0]'(by change b0 * 256 + j0 < dst.length; omega)) +
              (((List.range keys.length).drop g.val).map (fun gi =>
                if hgi : gi < keys.length then
                  elemK U (scaleAt scales gi (by omega) b0 hb0) *
                    eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
                else 0)).sum := by
  intro rem
  induction rem with
  | zero =>
    intro dst keys scales g hg hrem hklen hdst4 hcdst hckeys hcsc
    have hnotlt : ¬ (g < Slice.len keys) := by change ¬ (g.val < keys.length); omega
    have hbody : add_grouped_tile_loop1.body keys scales dst g = ok (ControlFlow.done dst) := by
      unfold add_grouped_tile_loop1.body; simp only [hnotlt, ↓reduceIte]
    have hrun : add_grouped_tile_loop1 dst keys scales g = ok dst := by
      unfold add_grouped_tile_loop1; exact loop_step_done hbody
    refine ⟨dst, hrun, hdst4, hcdst, fun b0 j0 hb0 hj0 => ?_⟩
    have hgeq : keys.length = g.val := by omega
    have hd : (List.range keys.length).drop g.val = [] := by
      rw [hgeq]; exact List.drop_eq_nil_of_le (by simp)
    simp [hd]
  | succ rem ih =>
    intro dst keys scales g hg hrem hklen hdst4 hcdst hckeys hcsc
    have hlt : g < Slice.len keys := by change g.val < keys.length; omega
    have hglt : g.val < keys.length := by omega
    have h0 : (0#usize).val = 0 := by scalar_tac
    rcases add_grouped_tile_flush_inner_eq U hU 16 dst keys scales g 0#usize (by omega) (by omega)
        hdst4 hglt hklen hcdst (hckeys g.val hglt) hcsc with ⟨dst1, hdst1_ok, hdst1_len, hcdst1, hdst1_k⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have h4096 := usize_max_ge_4096
    rcases uscalar_add_val_ok g 1#usize (by omega) with ⟨g1, hg1_ok, hg1_val⟩
    rw [h1] at hg1_val
    rcases ih dst1 keys scales g1 (by omega) (by omega) hklen hdst1_len hcdst1 hckeys hcsc with
      ⟨dst', hout_ok, hdst'_len, hcdst', hdst'_k⟩
    have hbody : add_grouped_tile_loop1.body keys scales dst g = ok (ControlFlow.cont (dst1, g1)) := by
      unfold add_grouped_tile_loop1.body
      simp only [hlt, ↓reduceIte]
      rw [hdst1_ok, bind_ok, hg1_ok, bind_ok]
    have hrun : add_grouped_tile_loop1 dst keys scales g = ok dst' := by
      unfold add_grouped_tile_loop1; exact loop_step_cont hbody hout_ok
    refine ⟨dst', hrun, hdst'_len, hcdst', fun b0 j0 hb0 hj0 => ?_⟩
    rw [hdst'_k b0 j0 hb0 hj0, hdst1_k b0 j0 hb0 hj0, hg1_val]
    have hdrop : (List.range keys.length).drop g.val =
        g.val :: (List.range keys.length).drop (g.val + 1) := by
      have hlen_r : g.val < (List.range keys.length).length := by simp [hglt]
      have := (List.getElem_cons_drop hlen_r).symm
      simpa [List.getElem_range] using this
    rw [hdrop, List.map_cons, List.sum_cons]
    simp only [h0, Nat.zero_le, ↓reduceIte, hglt, ↓reduceDIte]
    ring

/-! #### Algebraic grouping identity (`Σ_t a_t·eq_s(j) = (Σ_t a_t)·eq_s(j)`) -/

private theorem range_map_single {α : Type _} [AddCommMonoid α] (n g : ℕ) (hg : g < n) (v : α) :
    ((List.range n).map (fun gi => if gi = g then v else 0)).sum = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    by_cases h : g = n
    · subst h
      have h0 : ((List.range g).map (fun gi => if gi = g then v else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨gi, hgi, rfl⟩
        rw [List.mem_range] at hgi; simp [Nat.ne_of_lt hgi]
      simp [h0]
    · have hlt : g < n := by omega
      rw [ih hlt]; simp [Ne.symm h]

private theorem list_sum_mul_right {R : Type*} [Ring R] {α : Type*} (l : List α) (f : α → R) (c : R) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_sum_add {R : Type*} [AddCommMonoid R] {α : Type*} (l : List α) (f g : α → R) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem list_sum_comm {R : Type*} [AddCommMonoid R] {α β : Type*}
    (l1 : List α) (l2 : List β) (f : α → β → R) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm; apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩; rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, list_sum_add]

private theorem microtile_in_iff {qc qlen qs b0 j0 : ℕ} (hj0 : j0 < 256) :
    (256 * qc ≤ 256 * qs + b0 * 256 ∧ 256 * qs + b0 * 256 < 256 * qc + 256 * qlen) ↔
    (256 * qc ≤ 256 * qs + (b0 * 256 + j0) ∧ 256 * qs + (b0 * 256 + j0) < 256 * qc + 256 * qlen) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : qs + b0 < qc + qlen :=
      Nat.lt_of_mul_lt_mul_left (show 256 * (qs + b0) < 256 * (qc + qlen) by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hle : qc ≤ qs + b0 := by
      by_contra hlt
      have hgt : qs + b0 + 1 ≤ qc := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      linarith
    exact ⟨by linarith, by linarith⟩

private theorem term_split_eq
    (weights_len start b0 j0 : ℕ) (points_buf : Slice field.Fp2)
    (keys : Slice (Array field.Fp2 8#usize)) (t : Term) (g_term : Std.U8)
    (hdiv : 4096 ∣ start) (_hb0 : b0 < 16) (hj0 : j0 < 256)
    (hvtg : ValidGroupedTerm weights_len points_buf keys.val t g_term) :
    termContribK U points_buf.val t (start + (b0 * 256 + j0)) =
      (if g_term = UNGROUPED then termContribK U points_buf.val t (start + (b0 * 256 + j0)) else 0) +
      ((List.range keys.length).map (fun gi =>
        if hgi : gi < keys.length then
          groupHighContribK U points_buf.val t g_term gi start b0 *
            eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
        else 0)).sum := by
  rcases hvtg with ⟨hvt, hgr⟩
  by_cases hgu : g_term = UNGROUPED
  · simp only [hgu, ↓reduceIte]
    have h0 : ((List.range keys.length).map (fun gi =>
        if hgi : gi < keys.length then
          groupHighContribK U points_buf.val t UNGROUPED gi start b0 *
            eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
        else 0)).sum = 0 := by
      apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx
      rcases hx with ⟨gi, _, rfl⟩
      split_ifs <;> simp [groupHighContribK]
    rw [h0, add_zero]
  · simp only [hgu, ↓reduceIte, zero_add]
    rcases hgr hgu with ⟨hg_lt, hpt, hge8, hdvd, hsuf_eq⟩
    rcases hvt.2 hpt with ⟨hpt_le, _, htlen_pow⟩
    have h256_dvd_len : 256 ∣ t.len.val := by
      rw [htlen_pow, show t.point_len.val = (t.point_len.val - 8) + 8 by omega, pow_add]
      exact ⟨2 ^ (t.point_len.val - 8), by norm_num; ring⟩
    have h256_dvd_col : 256 ∣ t.column.val := dvd_trans h256_dvd_len hdvd
    have h256_dvd_start : 256 ∣ start := dvd_trans (⟨16, by norm_num⟩ : 256 ∣ 4096) hdiv
    have hmap_eq :
        ((List.range keys.length).map (fun gi =>
          if hgi : gi < keys.length then
            groupHighContribK U points_buf.val t g_term gi start b0 *
              eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
          else 0)) =
        (List.range keys.length).map (fun gi =>
          if gi = g_term.val then
            groupHighContribK U points_buf.val t g_term g_term.val start b0 *
              eqWeight ((keys.val[g_term.val]'hg_lt).val.map (elemK U)) j0
          else 0) := by
      apply List.map_congr_left
      intro gi hgi_mem
      rw [List.mem_range] at hgi_mem
      by_cases heq : gi = g_term.val
      · subst heq; simp [hgi_mem]
      · simp only [hgi_mem, ↓reduceDIte, heq, ↓reduceIte]
        have hne : g_term.val ≠ gi := fun h => heq h.symm
        simp [groupHighContribK, hne]
    rw [hmap_eq, range_map_single keys.length g_term.val hg_lt]
    rcases h256_dvd_col with ⟨qc, hqc⟩
    rcases h256_dvd_len with ⟨qlen, hqlen⟩
    rcases h256_dvd_start with ⟨qs, hqs⟩
    clear hdiv hdvd
    simp only [Slice.length] at hpt_le
    by_cases hin : t.column.val ≤ start + b0 * 256 ∧ start + b0 * 256 < t.column.val + t.len.val
    · have hin_full : t.column.val ≤ start + (b0 * 256 + j0) ∧
          start + (b0 * 256 + j0) < t.column.val + t.len.val := by
        have hin' : 256 * qc ≤ 256 * qs + b0 * 256 ∧ 256 * qs + b0 * 256 < 256 * qc + 256 * qlen := by
          rw [← hqc, ← hqlen, ← hqs]; exact hin
        rw [hqc, hqlen, hqs]
        exact (microtile_in_iff hj0).mp hin'
      rw [termContribK, ite_true_of hin_full, ite_true_of hpt,
        groupHighContribK, ite_true_of ⟨hgu, rfl, hin⟩]
      set fullPt := points_buf.val.slice t.point_start.val (t.point_start.val + t.point_len.val)
      set hiPt := points_buf.val.slice t.point_start.val (t.point_start.val + (t.point_len.val - 8))
      set loPt := (keys.val[g_term.val]'hg_lt).val
      have hfull_len : fullPt.length = t.point_len.val := by
        simp [fullPt, List.slice, List.length_take, List.length_drop]; omega
      have hhi_len : hiPt.length = t.point_len.val - 8 := by
        simp [hiPt, List.slice, List.length_take, List.length_drop]; omega
      have hlo_len : loPt.length = 8 := by
        rw [(keys.val[g_term.val]'hg_lt).property]; scalar_tac
      have hsplit_pt : fullPt = hiPt ++ loPt := by
        rw [← hsuf_eq]
        have htake : fullPt.take (t.point_len.val - 8) = hiPt := by
          simp only [fullPt, hiPt, List.slice, List.take_take]
          congr 1; omega
        rw [← htake, List.take_append_drop]
      have hq_lt : (start + b0 * 256 - t.column.val) / 256 < 2 ^ (hiPt.map (elemK U)).length := by
        rw [List.length_map, hhi_len]
        have hlen_div : t.len.val / 256 = 2 ^ (t.point_len.val - 8) := by
          rw [htlen_pow]
          have hpl : t.point_len.val = (t.point_len.val - 8) + 8 := by omega
          conv_lhs => rw [hpl]
          rw [pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num, Nat.mul_div_cancel _ (by omega)]
        omega
      have hr_lt : j0 < 2 ^ (loPt.map (elemK U)).length := by
        rw [List.length_map, hlo_len]; norm_num; exact hj0
      have hidx_eq : start + (b0 * 256 + j0) - t.column.val =
          ((start + b0 * 256 - t.column.val) / 256) * 2 ^ (loPt.map (elemK U)).length + j0 := by
        rw [List.length_map, hlo_len]; norm_num; omega
      rw [hsplit_pt, List.map_append, hidx_eq, eqWeight_append _ _ _ _ hq_lt hr_lt, mul_assoc]
    · have hout_full : ¬ (t.column.val ≤ start + (b0 * 256 + j0) ∧
          start + (b0 * 256 + j0) < t.column.val + t.len.val) := by
        intro hc
        apply hin
        have hc' : 256 * qc ≤ 256 * qs + (b0 * 256 + j0) ∧ 256 * qs + (b0 * 256 + j0) < 256 * qc + 256 * qlen := by
          rw [← hqc, ← hqlen, ← hqs]; exact hc
        rw [hqc, hqlen, hqs]
        exact (microtile_in_iff hj0).mpr hc'
      simp [termContribK, hout_full, groupHighContribK, hin]

theorem add_grouped_tile_eq_spec (hU : U ^ 2 = algebraMap GF K 7)
    (weights_len : ℕ) (dst : Slice field.Fp2) (start : Std.Usize)
    (terms : Slice Term) (points_buf : Slice field.Fp2)
    (groups : Slice Std.U8) (keys : Slice (Array field.Fp2 8#usize))
    (hdst4 : dst.length = 4096) (hdiv : 4096 ∣ start.val)
    (hbound : start.val + 4096 ≤ weights_len)
    (hplan : ValidGroupedPlan weights_len terms points_buf groups keys)
    (hcdst : canonList dst.val) (hcpt : canonList points_buf.val)
    (hckeys : ∀ (idx : ℕ) (hi : idx < keys.length), canonList (keys.val[idx]'hi).val)
    (hamt : ∀ t ∈ terms.val, (toExecFp2 t.amount).Canon) :
    ∃ out : Slice field.Fp2,
      add_grouped_tile dst start terms points_buf groups keys = ok out ∧
      ∃ (hlen : out.length = 4096),
      canonList out.val ∧
      ∀ (k : ℕ) (hk : k < 4096),
        elemK U (out.val[k]'(by change k < out.length; omega)) =
          elemK U (dst.val[k]'(by change k < dst.length; omega)) + termsSumK U points_buf.val terms.val (start.val + k) := by
  unfold add_grouped_tile
  dsimp only
  have hwmax := hplan.2.1
  rcases uscalar_add_val_ok start (Slice.len dst) (by simp [hdst4]; omega) with ⟨endU, hend_ok, hend_val⟩
  rw [Slice.len_val, hdst4] at hend_val
  rw [hend_ok, bind_ok]
  set initRow : Array field.Fp2 16#usize := Array.repeat 16#usize field.Fp2.ZERO
  set initScales : Array (Array field.Fp2 16#usize) 32#usize := Array.repeat 32#usize initRow
  have hcinit : canonScales initScales := by
    intro g hg b hb
    have hg' : g < (32#usize).val := by scalar_tac
    have hb' : b < (16#usize).val := by scalar_tac
    have h1 : (initScales.val[g]'(by rw [initScales.property]; exact hg')) = initRow := by
      simp only [initScales, Array.repeat_val, List.getElem_replicate]
    have h2 : (initRow.val[b]'(by rw [initRow.property]; exact hb')) = field.Fp2.ZERO := by
      simp only [initRow, Array.repeat_val, List.getElem_replicate]
    simpa [scaleAt, h1, h2] using canon_zero
  have hinit_zero : ∀ (g : ℕ) (hg : g < 32) (b : ℕ) (hb : b < 16),
      elemK U (scaleAt initScales g hg b hb) = 0 := by
    intro g hg b hb
    have hg' : g < (32#usize).val := by scalar_tac
    have hb' : b < (16#usize).val := by scalar_tac
    have h1 : (initScales.val[g]'(by rw [initScales.property]; exact hg')) = initRow := by
      simp only [initScales, Array.repeat_val, List.getElem_replicate]
    have h2 : (initRow.val[b]'(by rw [initRow.property]; exact hb')) = field.Fp2.ZERO := by
      simp only [initRow, Array.repeat_val, List.getElem_replicate]
    simpa [scaleAt, h1, h2] using elemK_zero U
  have h0 : (0#usize).val = 0 := by scalar_tac
  rcases add_grouped_tile_loop0_eq U hU terms.length weights_len dst start endU terms points_buf
      groups keys initScales 0#usize (by omega) (by omega) hdst4 hdiv hend_val (by omega)
      hplan hcdst hcpt hamt hcinit with
    ⟨dst1, scales1, hloop0_ok, hdst1_len, hcdst1, hcsc1, hdst1_k, hsc1_gb⟩
  rw [hloop0_ok, bind_ok_pair]
  rcases add_grouped_tile_flush_outer_eq U hU keys.length dst1 keys scales1 0#usize
      (by omega) (by omega) hplan.2.2.2.1 hdst1_len hcdst1 hckeys hcsc1 with
    ⟨out, hloop1_ok, hout_len, hcout, hout_k⟩
  refine ⟨out, hloop1_ok, hout_len, hcout, fun k hk => ?_⟩
  set b0 := k / 256
  set j0 := k % 256
  have hb0 : b0 < 16 := by omega
  have hj0 : j0 < 256 := Nat.mod_lt k (by omega)
  have hkbj : b0 * 256 + j0 = k := by have := Nat.div_add_mod k 256; omega
  have h1 := hout_k b0 j0 hb0 hj0
  simp only [hkbj, h0, List.drop_zero] at h1
  rw [h1, hdst1_k k hk]
  simp only [h0, List.drop_zero]
  -- Rewrite scales1 entries into `termsGroupHighSumK` and distribute `* eqWeight`
  have hflush_eq :
      ((List.range keys.length).map (fun gi =>
        if hgi : gi < keys.length then
          elemK U (scaleAt scales1 gi (by have := hplan.2.2.2.1; omega) b0 hb0) *
            eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
        else 0)).sum =
      ((terms.val.zip groups.val).map (fun p =>
        ((List.range keys.length).map (fun gi =>
          if hgi : gi < keys.length then
            groupHighContribK U points_buf.val p.1 p.2 gi start.val b0 *
              eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
          else 0)).sum)).sum := by
    rw [list_sum_comm]
    congr 1
    apply List.map_congr_left
    intro gi hgi_mem
    rw [List.mem_range] at hgi_mem
    have hgi32 : gi < 32 := by have := hplan.2.2.2.1; omega
    have hsc_val := hsc1_gb gi hgi32 b0 hb0
    rw [hinit_zero gi hgi32 b0 hb0, zero_add] at hsc_val
    simp only [h0, List.drop_zero] at hsc_val
    simp only [hgi_mem, ↓reduceDIte, hsc_val, termsGroupHighSumK]
    rw [← list_sum_mul_right]
  rw [hflush_eq, add_assoc]
  congr 1
  unfold termsUngroupedSumK termsSumK
  rw [← list_sum_add]
  have hzip_len : (terms.val.zip groups.val).length = terms.val.length := by
    rw [List.length_zip, show groups.val.length = terms.val.length from hplan.2.2.1, Nat.min_self]
  have hmap_all :
      (terms.val.zip groups.val).map (fun p =>
        (if p.2 = UNGROUPED then termContribK U points_buf.val p.1 (start.val + k) else 0) +
        ((List.range keys.length).map (fun gi =>
          if hgi : gi < keys.length then
            groupHighContribK U points_buf.val p.1 p.2 gi start.val b0 *
              eqWeight ((keys.val[gi]'hgi).val.map (elemK U)) j0
          else 0)).sum) =
      terms.val.map (fun t => termContribK U points_buf.val t (start.val + k)) := by
    refine List.ext_getElem (by simp [hzip_len]) (fun idx hi1 hi2 => ?_)
    have hidx : idx < terms.length := by simpa using hi2
    simp only [List.getElem_map, List.getElem_zip]
    have hspec := (term_split_eq U weights_len start.val b0 j0 points_buf keys
      (terms.val[idx]'hidx) (groups.val[idx]'(by change idx < groups.length; rw [hplan.2.2.1]; exact hidx))
      hdiv hb0 hj0 (hplan.2.2.2.2 idx hidx (by rw [hplan.2.2.1]; exact hidx))).symm
    rw [hkbj] at hspec
    exact hspec
  rw [hmap_all]

/-- **CROWN THEOREM: Exact bit-for-bit `Slice field.Fp2` equality between T5's
`add_grouped_tile` and baseline `add_terms_tile`!**
Uses `elemK_inj` on canonical `Fp2` elements to lift extension-field equality
directly to exact Rust `Fp2` limb equality. -/
theorem add_grouped_tile_eq_add_terms_tile
    (hU : U ^ 2 = algebraMap GF K 7)
    (weights_len : ℕ) (dst : Slice field.Fp2) (start : Std.Usize)
    (terms : Slice Term) (points_buf : Slice field.Fp2)
    (groups : Slice Std.U8) (keys : Slice (Array field.Fp2 8#usize))
    (hdst4 : dst.length = 4096) (hdiv : 4096 ∣ start.val)
    (hbound : start.val + 4096 ≤ weights_len)
    (hplan : ValidGroupedPlan weights_len terms points_buf groups keys)
    (hcdst : canonList dst.val) (hcpt : canonList points_buf.val)
    (hckeys : ∀ (idx : ℕ) (hi : idx < keys.length), canonList (keys.val[idx]'hi).val)
    (hamt : ∀ t ∈ terms.val, (toExecFp2 t.amount).Canon) :
    ∃ out : Slice field.Fp2,
      add_grouped_tile dst start terms points_buf groups keys = ok out ∧
      add_terms_tile dst start terms points_buf = ok out := by
  have hterms_valid : ∀ t ∈ terms.val, ValidTerm weights_len points_buf t ∧ (toExecFp2 t.amount).Canon := by
    intro t ht
    rcases List.mem_iff_getElem.mp ht with ⟨i, hi, rfl⟩
    exact ⟨(hplan.2.2.2.2 i hi (by rw [hplan.2.2.1]; exact hi)).1, hamt _ (List.getElem_mem hi)⟩
  rcases add_grouped_tile_eq_spec U hU weights_len dst start terms points_buf groups keys
      hdst4 hdiv hbound hplan hcdst hcpt hckeys hamt with ⟨outG, hG_ok, hG_len, hcG, hG_k⟩
  rcases add_terms_tile_eq_spec U hU weights_len dst start terms points_buf
      (by omega) hplan.2.1 hcdst hcpt hterms_valid with ⟨outB, hB_ok, hB_len, hcB, hB_k⟩
  have hval_eq : outG.val = outB.val := by
    refine List.ext_getElem (by change outG.length = outB.length; omega) (fun k hk1 hk2 => ?_)
    have hk4 : k < 4096 := by change k < outG.length at hk1; omega
    have hkeq : elemK U (outG.val[k]'hk1) = elemK U (outB.val[k]'hk2) := by
      rw [hG_k k hk4, hB_k k (by omega)]
    exact elemK_inj U hU (hcG _ (List.getElem_mem hk1)) (hcB _ (List.getElem_mem hk2)) hkeq
  have hout_eq : outG = outB := by apply Slice.ext; exact hval_eq
  exact ⟨outG, hG_ok, hout_eq ▸ hB_ok⟩

/-- **END-TO-END COMPOSITION:** Whenever `preflight_groups` accepts `(weights_len, terms, points_buf)`
returning `ok (some (groups, keys))`, every aligned 4,096-word tile yields exact bit-for-bit
`Slice field.Fp2` equality between `add_grouped_tile` and `add_terms_tile`. -/
theorem add_grouped_tile_of_preflight_eq_add_terms_tile
    (hU : U ^ 2 = algebraMap GF K 7)
    (weights_len : Std.Usize) (dst : Slice field.Fp2) (start : Std.Usize)
    (terms : Slice Term) (points_buf : Slice field.Fp2)
    (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
    (hpre : preflight_groups weights_len terms points_buf = ok (some (groups, keys)))
    (hdst4 : dst.length = 4096) (hdiv : 4096 ∣ start.val)
    (hbound : start.val + 4096 ≤ weights_len.val)
    (hcdst : canonList dst.val) (hcpt : canonList points_buf.val)
    (hamt : ∀ t ∈ terms.val, (toExecFp2 t.amount).Canon) :
    ∃ out : Slice field.Fp2,
      add_grouped_tile dst start terms points_buf groups.deref keys.deref = ok out ∧
      add_terms_tile dst start terms points_buf = ok out := by
  have hplan := preflight_groups_sound weights_len terms points_buf groups keys hpre
  have hkmem := preflight_groups_keys_mem weights_len terms points_buf groups keys hpre
  have hckeys : ∀ (idx : ℕ) (hi : idx < keys.deref.length), canonList (keys.deref.val[idx]'hi).val := by
    intro idx hi x hx
    exact hcpt x (hkmem _ (List.getElem_mem hi) x hx)
  exact add_grouped_tile_eq_add_terms_tile U hU weights_len.val dst start terms points_buf
    groups.deref keys.deref hdst4 hdiv hbound hplan hcdst hcpt hckeys hamt

end TileEquiv

/-! ### Layer 4: Concrete Non-Vacuity Witness on `K = AdjoinRoot (X^2 - 7)`

Constructs a concrete 4,096-word zero tile (`weights_len = 4096`, `start = 0`),
a 16-element canonical `points_buf` holding two distinct 8-coordinate suffixes
`s₁ = [1, 0, …, 0]` and `s₂ = [0, 1, 0, …, 0]`, and four depth-8 terms:
- `t0, t1`: share suffix `s₁` with amounts `1` and `1` (combined nonzero scale `2`,
  triggering `shared = true` in `preflight_groups` and a nonzero flush in `add_grouped_tile`);
- `t2, t3`: share suffix `s₂` with opposite amounts `1` and `-1 = P - 1` (combined scale `0`,
  genuinely exercising the `!scale.is_zero()` zero-skip branch in `add_grouped_tile`).

Proves concretely (with zero `sorry` and only standard axioms) that:
1. `preflight_groups` accepts the input and assigns `groups = [0, 0, 1, 1]`, `keys = [s₁, s₂]`;
2. the cancelling pair sums to `Fp2.ZERO` (`is_zero = true`) while the sharing pair sums to nonzero;
3. `add_grouped_tile` and `add_terms_tile` both succeed and produce the **exact same**
   bit-for-bit `Slice field.Fp2` output `out` via `add_grouped_tile_of_preflight_eq_add_terms_tile`
   instantiated on `K = AdjoinRoot (X^2 - C 7 : GF[X])`. -/

section ConcreteWitness

private def fp2NegOne : field.Fp2 :=
  { c0 := ⟨BitVec.ofNat 64 18446744069414584320⟩, c1 := field.Fp.ZERO }

private theorem canon_fp2One : (toExecFp2 field.Fp2.ONE).Canon := by
  rw [FP2_ONE_eq]; exact ⟨by decide, by decide⟩

private theorem canon_fp2NegOne : (toExecFp2 fp2NegOne).Canon := by
  refine ⟨?_, ?_⟩
  · show (UInt64.ofBitVec (BitVec.ofNat 64 18446744069414584320)).toNat < ZK60.Circuit.gP
    rw [ZK60.Exec.Fp.gP_val]; decide
  · simpa [fp2NegOne, toExecFp2, field.Fp2.ZERO] using canon_zero.2

private abbrev Key8 := Array field.Fp2 8#usize

private def witnessKey0 : Array field.Fp2 8#usize :=
  Array.make 8#usize [field.Fp2.ONE, field.Fp2.ZERO, field.Fp2.ZERO, field.Fp2.ZERO,
    field.Fp2.ZERO, field.Fp2.ZERO, field.Fp2.ZERO, field.Fp2.ZERO]

private def witnessKey1 : Array field.Fp2 8#usize :=
  Array.make 8#usize [field.Fp2.ZERO, field.Fp2.ONE, field.Fp2.ZERO, field.Fp2.ZERO,
    field.Fp2.ZERO, field.Fp2.ZERO, field.Fp2.ZERO, field.Fp2.ZERO]

private def witnessPointsList : List field.Fp2 :=
  witnessKey0.val ++ witnessKey1.val

private def witnessPointsBuf : Slice field.Fp2 :=
  Slice.from witnessPointsList (by
    rw [← usize_max_eq]
    have h4 := usize_max_ge_4096
    have hlen : witnessPointsList.length = 16 := by decide
    omega)

private def witnessTermsList : List Term :=
  [ { column := 0#usize, len := 256#usize, has_point := true,
      point_start := 0#usize, point_len := 8#usize, amount := field.Fp2.ONE },
    { column := 0#usize, len := 256#usize, has_point := true,
      point_start := 0#usize, point_len := 8#usize, amount := field.Fp2.ONE },
    { column := 0#usize, len := 256#usize, has_point := true,
      point_start := 8#usize, point_len := 8#usize, amount := field.Fp2.ONE },
    { column := 0#usize, len := 256#usize, has_point := true,
      point_start := 8#usize, point_len := 8#usize, amount := fp2NegOne } ]

private def witnessTerms : Slice Term :=
  Slice.from witnessTermsList (by
    rw [← usize_max_eq]
    have h4 := usize_max_ge_4096
    have hlen : witnessTermsList.length = 4 := rfl
    omega)

private def witnessDst : Slice field.Fp2 :=
  Slice.from (List.replicate 4096 field.Fp2.ZERO) (by
    rw [← usize_max_eq, List.length_replicate]
    exact usize_max_ge_4096)

private theorem witness_keys_ne : witnessKey0.val ≠ witnessKey1.val := by
  intro h
  have h0 := congrArg List.head? h
  simp only [witnessKey0, witnessKey1, Array.make_val, List.head?_cons, Option.some.injEq] at h0
  have hc := congrArg (fun x => x.c0.bv) h0
  revert hc; unfold field.Fp2.ONE field.Fp2.ZERO field.Fp.ONE field.Fp.ZERO; decide

private theorem witness_preflight_ok :
    ∃ (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize)),
      preflight_groups 4096#usize witnessTerms witnessPointsBuf = ok (some (groups, keys)) ∧
      groups.val = [0#u8, 0#u8, 1#u8, 1#u8] ∧
      keys.val = [witnessKey0, witnessKey1] := by
  -- Helper lemmas for concrete Usize arithmetic (valid on both 32-bit and 64-bit Usize)
  have hmax := usize_max_ge_4096
  have hbits := usize_numBits_ge_32
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have h2v : (2#usize).val = 2 := by scalar_tac
  have h3v : (3#usize).val = 3 := by scalar_tac
  have h4v : (4#usize).val = 4 := by scalar_tac
  have h8v : (8#usize).val = 8 := by scalar_tac
  have h16v : (16#usize).val = 16 := by scalar_tac
  have h256v : (256#usize).val = 256 := by scalar_tac
  have h4096v : (4096#usize).val = 4096 := by scalar_tac
  have htlen : witnessTerms.length = 4 := rfl
  have hplen : witnessPointsBuf.length = 16 := by decide
  have hchecked : ∀ (a b : Std.Usize), a.val + b.val ≤ 4096 →
      Usize.checked_add a b = some ⟨BitVec.ofNat _ (a.val + b.val)⟩ := by
    intro a b hab
    have hsp := Usize.checked_add_bv_spec a b
    cases hca : Usize.checked_add a b with
    | none =>
      rw [hca] at hsp
      have : UScalar.max .Usize = Usize.max := usize_max_eq
      omega
    | some z =>
      rw [hca] at hsp
      congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      change z.val = (a.val + b.val) % 2 ^ UScalarTy.Usize.numBits
      rw [hsp.2.1]
      exact (Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max (by omega))).symm
  have hrem0 : ∀ (a b : Std.Usize), a.val = 0 → b.val ≠ 0 → a % b = ok 0#usize := by
    intro a b ha hb
    rcases uscalar_rem_val_ok a b hb with ⟨z, hz_ok, hz_val⟩
    rw [hz_ok]; congr 1
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change z.val = (0#usize).val; rw [hz_val, ha, h0v]; simp
  have hrem4096 : (4096#usize) % (4096#usize) = ok 0#usize := by
    rcases uscalar_rem_val_ok 4096#usize 4096#usize (by omega) with ⟨z, hz_ok, hz_val⟩
    rw [hz_ok]; congr 1
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change z.val = (0#usize).val; rw [hz_val, h4096v, h0v]
  have hshl8 : (1#usize) <<< (8#usize) = ok 256#usize := by
    rcases uscalar_shl_usize_val_ok 1#usize 8#usize (by omega) with ⟨z, hz_ok, hz_val⟩
    rw [hz_ok]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change z.val = (256#usize).val; rw [hz_val, h1v, h8v, h256v]
    have hlt : 1 * 2 ^ 8 < 2 ^ UScalarTy.Usize.numBits := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hbits; omega
    rw [Nat.mod_eq_of_lt hlt]; norm_num
  have hbits_gt8 : ¬ ((8#usize) ≥ UScalar.cast .Usize core.num.Usize.BITS) := by
    have hbv : (UScalar.cast .Usize core.num.Usize.BITS).val = UScalarTy.Usize.numBits := by
      rw [UScalar.cast_val_eq]
      have hb : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
        simp [core.num.Usize.BITS]
      rw [hb]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
    change ¬ (UScalar.cast .Usize core.num.Usize.BITS).val ≤ (8#usize).val
    omega
  have hpush_u8 : ∀ (v : alloc.vec.Vec Std.U8) (x : Std.U8), v.length < 4 →
      ∃ v1, alloc.vec.Vec.push v x = ok v1 ∧ v1.val = v.val ++ [x] := by
    intro v x hv
    unfold alloc.vec.Vec.push
    have hle : v.val.length + 1 ≤ Usize.max := by
      rw [← usize_max_eq]; simp only [alloc.vec.Vec.length] at hv; omega
    have hcond : (v.val.length + 1 ≤ U32.max || v.val.length + 1 ≤ Usize.max) = true := by simp [hle]
    simp only [hcond, ↓reduceDIte]
    exact ⟨_, rfl, by simp [List.concat_eq_append]⟩
  have hpush_key : ∀ (v : alloc.vec.Vec Key8) (x : Key8), v.length < 2 →
      ∃ v1, alloc.vec.Vec.push v x = ok v1 ∧ v1.val = v.val ++ [x] := by
    intro v x hv
    unfold alloc.vec.Vec.push
    have hle : v.val.length + 1 ≤ Usize.max := by
      rw [← usize_max_eq]; simp only [alloc.vec.Vec.length] at hv; omega
    have hcond : (v.val.length + 1 ≤ U32.max || v.val.length + 1 ≤ Usize.max) = true := by simp [hle]
    simp only [hcond, ↓reduceDIte]
    exact ⟨_, rfl, by simp [List.concat_eq_append]⟩
  -- Unfold `preflight_groups`
  unfold preflight_groups
  rcases TILE_WORDS_ok with ⟨tw, htw_ok, htw_val⟩
  have htw_eq : tw = 4096#usize := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change tw.val = (4096#usize).val; omega
  subst htw_eq
  rw [htw_ok, bind_ok, hrem4096, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Initial empty vectors
  set k0 := alloc.vec.Vec.with_capacity (Array field.Fp2 8#usize) MAX_GROUPS
  set g0 := alloc.vec.Vec.with_capacity Std.U8 (Slice.len witnessTerms)
  have hk0_val : k0.val = [] := by simp [k0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  have hg0_val : g0.val = [] := by simp [g0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  have hadd01 : (0#usize) + (1#usize) = ok 1#usize := by
    rcases uscalar_add_val_ok 0#usize 1#usize (by omega) with ⟨z, hz, hzv⟩
    rw [hz]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change z.val = (1#usize).val; omega
  have hadd11 : (1#usize) + (1#usize) = ok 2#usize := by
    rcases uscalar_add_val_ok 1#usize 1#usize (by omega) with ⟨z, hz, hzv⟩
    rw [hz]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change z.val = (2#usize).val; omega
  have hadd21 : (2#usize) + (1#usize) = ok 3#usize := by
    rcases uscalar_add_val_ok 2#usize 1#usize (by omega) with ⟨z, hz, hzv⟩
    rw [hz]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change z.val = (3#usize).val; omega
  have hadd31 : (3#usize) + (1#usize) = ok 4#usize := by
    rcases uscalar_add_val_ok 3#usize 1#usize (by omega) with ⟨z, hz, hzv⟩
    rw [hz]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change z.val = (4#usize).val; omega
  have hsub88 : (8#usize) - SUFFIX_LOG = ok 0#usize := by
    rcases uscalar_sub_val_ok 8#usize SUFFIX_LOG (by rw [SUFFIX_LOG_val]; omega) with ⟨z, hz, hzv⟩
    rw [hz]; congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change z.val = (0#usize).val; rw [hzv, SUFFIX_LOG_val]; omega
  -- Helper for extracting suffix slices from `witnessPointsBuf`
  have hpt0 : ∃ s : Slice field.Fp2,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2)
        witnessPointsBuf { start := 0#usize, «end» := 8#usize } = ok s ∧
      s.val = witnessKey0.val ∧ s.length = 8 := by
    rcases slice_index_range_ok witnessPointsBuf 0#usize 8#usize (by omega) (by omega) with ⟨s, hs, hsv, hsl⟩
    refine ⟨s, hs, ?_, by omega⟩
    rw [hsv]; simp [witnessPointsBuf, witnessPointsList, List.slice, h0v, h8v, witnessKey0]
  have hpt1 : ∃ s : Slice field.Fp2,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp2)
        witnessPointsBuf { start := 8#usize, «end» := 16#usize } = ok s ∧
      s.val = witnessKey1.val ∧ s.length = 8 := by
    rcases slice_index_range_ok witnessPointsBuf 8#usize 16#usize (by omega) (by omega) with ⟨s, hs, hsv, hsl⟩
    refine ⟨s, hs, ?_, by omega⟩
    rw [hsv]; simp [witnessPointsBuf, witnessPointsList, List.slice, h8v, h16v, witnessKey0, witnessKey1]
  rcases hpt0 with ⟨s0, hs0_ok, hs0_val, hs0_len⟩
  rcases hpt1 with ⟨s1, hs1_ok, hs1_val, hs1_len⟩
  have hsuf_id : ∀ (s : Slice field.Fp2), s.length = 8 →
      ∃ sf : Slice field.Fp2,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp2)
          s { start := 0#usize } = ok sf ∧ sf.val = s.val ∧ sf.length = 8 := by
    intro s hs
    simp only [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have hle : (0#usize).val ≤ s.length := by omega
    simp only [hle, ↓reduceIte]
    exact ⟨_, rfl, by simp [Slice.getElem!_val_drop, h0v], by simp [Slice.length, Slice.getElem!_val_drop, h0v, hs]⟩
  rcases hsuf_id s0 hs0_len with ⟨sf0, hsf0_ok, hsf0_val, hsf0_len⟩
  rcases hsuf_id s1 hs1_len with ⟨sf1, hsf1_ok, hsf1_val, hsf1_len⟩
  have hsf0_k0 : sf0.val = witnessKey0.val := by rw [hsf0_val, hs0_val]
  have hsf1_k1 : sf1.val = witnessKey1.val := by rw [hsf1_val, hs1_val]
  have h5v : (5#usize).val = 5 := by scalar_tac
  have h6v : (6#usize).val = 6 := by scalar_tac
  have h7v : (7#usize).val = 7 := by scalar_tac
  have hcopy_arr : ∀ (sf : Slice field.Fp2) (k : Key8) (hlen : sf.val.length = 8), sf.val = k.val →
      Array.make 8#usize
        [sf.val[(0#usize).val]'(by omega), sf.val[(1#usize).val]'(by omega),
         sf.val[(2#usize).val]'(by omega), sf.val[(3#usize).val]'(by omega),
         sf.val[(4#usize).val]'(by omega), sf.val[(5#usize).val]'(by omega),
         sf.val[(6#usize).val]'(by omega), sf.val[(7#usize).val]'(by omega)] = k := by
    intro sf k hlen hsfk
    apply Aeneas.Std.Array.ext
    refine List.ext_getElem (by rw [k.property]; simp [Array.make_val]) (fun j hj1 hj2 => ?_)
    have hj8 : j < 8 := by simpa [Array.make_val] using hj1
    simp only [Array.make_val, h0v, h1v, h2v, h3v, h4v, h5v, h6v, h7v]
    have hg : ∀ (m : ℕ) (hm1 : m < sf.val.length) (hm2 : m < k.val.length), sf.val[m]'hm1 = k.val[m]'hm2 := by
      intro m hm1 hm2; simp [hsfk]
    interval_cases j <;> exact hg _ _ _
  -- Checked-add concrete values
  have hca_256 : Usize.checked_add 0#usize 256#usize = some 256#usize := by
    rw [hchecked 0#usize 256#usize (by omega)]
    congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; change (0 + 256) % 2 ^ UScalarTy.Usize.numBits = (256#usize).val
    rw [h256v]; exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max (by omega))
  have hca_0_8 : Usize.checked_add 0#usize 8#usize = some 8#usize := by
    rw [hchecked 0#usize 8#usize (by omega)]
    congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; change (0 + 8) % 2 ^ UScalarTy.Usize.numBits = (8#usize).val
    rw [h8v]; exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max (by omega))
  have hca_8_8 : Usize.checked_add 8#usize 8#usize = some 16#usize := by
    rw [hchecked 8#usize 8#usize (by omega)]
    congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; change (8 + 8) % 2 ^ UScalarTy.Usize.numBits = (16#usize).val
    rw [h16v]; exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max (by omega))
  -- Push steps
  rcases hpush_key k0 witnessKey0 (by change k0.val.length < 2; simp [hk0_val]) with ⟨k1, hk1_ok, hk1_val⟩
  have hk1_v : k1.val = [witnessKey0] := by simp [hk1_val, hk0_val]
  rcases hpush_u8 g0 0#u8 (by change g0.val.length < 4; simp [hg0_val]) with ⟨g1, hg1_ok, hg1_val⟩
  have hg1_v : g1.val = [0#u8] := by simp [hg1_val, hg0_val]
  rcases hpush_u8 g1 0#u8 (by change g1.val.length < 4; simp [hg1_v]) with ⟨g2, hg2_ok, hg2_val⟩
  have hg2_v : g2.val = [0#u8, 0#u8] := by simp [hg2_val, hg1_v]
  rcases hpush_key k1 witnessKey1 (by change k1.val.length < 2; simp [hk1_v]) with ⟨k2, hk2_ok, hk2_val⟩
  have hk2_v : k2.val = [witnessKey0, witnessKey1] := by simp [hk2_val, hk1_v]
  rcases hpush_u8 g2 1#u8 (by change g2.val.length < 4; simp [hg2_v]) with ⟨g3, hg3_ok, hg3_val⟩
  have hg3_v : g3.val = [0#u8, 0#u8, 1#u8] := by simp [hg3_val, hg2_v]
  rcases hpush_u8 g3 1#u8 (by change g3.val.length < 4; simp [hg3_v]) with ⟨g4, hg4_ok, hg4_val⟩
  have hg4_v : g4.val = [0#u8, 0#u8, 1#u8, 1#u8] := by simp [hg4_val, hg3_v]
  -- Inner key lookup evaluations
  have hfind0 : preflight_groups_loop0_loop0 k0 sf0 0#usize = ok none := by
    have hbody : preflight_groups_loop0_loop0.body k0 sf0 0#usize = ok (ControlFlow.done none) := by
      unfold preflight_groups_loop0_loop0.body
      have hnot : ¬ ((0#usize) < alloc.vec.Vec.len k0) := by change ¬ ((0#usize).val < k0.val.length); simp [hk0_val]
      simp only [hnot, ↓reduceIte]
    unfold preflight_groups_loop0_loop0; exact loop_step_done hbody
  have hfind1 : preflight_groups_loop0_loop0 k1 sf0 0#usize = ok (some 0#usize) := by
    have hbody : preflight_groups_loop0_loop0.body k1 sf0 0#usize = ok (ControlFlow.done (some 0#usize)) := by
      unfold preflight_groups_loop0_loop0.body
      have hlt : (0#usize) < alloc.vec.Vec.len k1 := by change (0#usize).val < k1.val.length; simp [hk1_v, h0v]
      simp only [hlt, ↓reduceIte]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array field.Fp2 8#usize)) k1 0#usize =
          ok witnessKey0 := by
        rw [vec_index_usize_ok k1 0#usize (by simp [hk1_v, h0v])]
        congr 1; simp [hk1_v, h0v]
      rw [hidx, bind_ok]; simp only [lift, bind_ok]
      rw [suffix_eq_eq, bind_ok]
      have heq : (Array.to_slice witnessKey0).val = sf0.val := by rw [Array.val_to_slice, hsf0_k0]
      simp [heq]
    unfold preflight_groups_loop0_loop0; exact loop_step_done hbody
  have hfind2 : preflight_groups_loop0_loop0 k1 sf1 0#usize = ok none := by
    have hbody0 : preflight_groups_loop0_loop0.body k1 sf1 0#usize = ok (ControlFlow.cont 1#usize) := by
      unfold preflight_groups_loop0_loop0.body
      have hlt : (0#usize) < alloc.vec.Vec.len k1 := by change (0#usize).val < k1.val.length; simp [hk1_v, h0v]
      simp only [hlt, ↓reduceIte]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array field.Fp2 8#usize)) k1 0#usize =
          ok witnessKey0 := by
        rw [vec_index_usize_ok k1 0#usize (by simp [hk1_v, h0v])]
        congr 1; simp [hk1_v, h0v]
      rw [hidx, bind_ok]; simp only [lift, bind_ok]
      rw [suffix_eq_eq, bind_ok]
      have hne : (Array.to_slice witnessKey0).val ≠ sf1.val := by
        rw [Array.val_to_slice, hsf1_k1]; exact witness_keys_ne
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hadd01, bind_ok]
    have hbody1 : preflight_groups_loop0_loop0.body k1 sf1 1#usize = ok (ControlFlow.done none) := by
      unfold preflight_groups_loop0_loop0.body
      have hnot : ¬ ((1#usize) < alloc.vec.Vec.len k1) := by change ¬ ((1#usize).val < k1.val.length); simp [hk1_v, h1v]
      simp only [hnot, ↓reduceIte]
    unfold preflight_groups_loop0_loop0
    exact loop_step_cont hbody0 (loop_step_done hbody1)
  have hfind3 : preflight_groups_loop0_loop0 k2 sf1 0#usize = ok (some 1#usize) := by
    have hbody0 : preflight_groups_loop0_loop0.body k2 sf1 0#usize = ok (ControlFlow.cont 1#usize) := by
      unfold preflight_groups_loop0_loop0.body
      have hlt0 : (0#usize) < alloc.vec.Vec.len k2 := by change (0#usize).val < k2.val.length; simp [hk2_v, h0v]
      simp only [hlt0, ↓reduceIte]
      have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array field.Fp2 8#usize)) k2 0#usize =
          ok witnessKey0 := by
        rw [vec_index_usize_ok k2 0#usize (by simp [hk2_v, h0v])]
        congr 1; simp [hk2_v, h0v]
      rw [hidx0, bind_ok]; simp only [lift, bind_ok]
      rw [suffix_eq_eq, bind_ok]
      have hne : (Array.to_slice witnessKey0).val ≠ sf1.val := by
        rw [Array.val_to_slice, hsf1_k1]; exact witness_keys_ne
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hadd01, bind_ok]
    have hbody1 : preflight_groups_loop0_loop0.body k2 sf1 1#usize = ok (ControlFlow.done (some 1#usize)) := by
      unfold preflight_groups_loop0_loop0.body
      have hlt1 : (1#usize) < alloc.vec.Vec.len k2 := by change (1#usize).val < k2.val.length; simp [hk2_v, h1v]
      simp only [hlt1, ↓reduceIte]
      have hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array field.Fp2 8#usize)) k2 1#usize =
          ok witnessKey1 := by
        rw [vec_index_usize_ok k2 1#usize (by simp [hk2_v, h1v])]
        congr 1; simp [hk2_v, h1v]
      rw [hidx1, bind_ok]; simp only [lift, bind_ok]
      rw [suffix_eq_eq, bind_ok]
      have heq : (Array.to_slice witnessKey1).val = sf1.val := by rw [Array.val_to_slice, hsf1_k1]
      simp [heq]
    unfold preflight_groups_loop0_loop0
    exact loop_step_cont hbody0 (loop_step_done hbody1)
  -- Cast helpers
  have hcast0 : UScalar.cast .U8 (alloc.vec.Vec.len k0) = 0#u8 := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U8 (alloc.vec.Vec.len k0)).val = (0#u8).val
    rw [UScalar.cast_val_eq]; change k0.val.length % 2 ^ 8 = (0#u8).val; simp [hk0_val]
  have hcast0' : UScalar.cast .U8 0#usize = 0#u8 := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U8 0#usize).val = (0#u8).val
    rw [UScalar.cast_val_eq]; change (0#usize).val % 2 ^ 8 = (0#u8).val; simp [h0v]
  have hcast1 : UScalar.cast .U8 (alloc.vec.Vec.len k1) = 1#u8 := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U8 (alloc.vec.Vec.len k1)).val = (1#u8).val
    rw [UScalar.cast_val_eq]; change k1.val.length % 2 ^ 8 = (1#u8).val; simp [hk1_v]
  have hcast1' : UScalar.cast .U8 1#usize = 1#u8 := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U8 1#usize).val = (1#u8).val
    rw [UScalar.cast_val_eq]; change (1#usize).val % 2 ^ 8 = (1#u8).val; simp [h1v]
  have hslen0 : Slice.len s0 = 8#usize := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change s0.length = (8#usize).val; omega
  have hslen1 : Slice.len s1 = 8#usize := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq; change s1.length = (8#usize).val; omega
  have hnot_short8 : ¬ ((8#usize) < SUFFIX_LOG) := by
    change ¬ ((8#usize).val < SUFFIX_LOG.val); rw [SUFFIX_LOG_val]; omega
  have hnot_gt256 : ¬ ((256#usize) > 4096#usize) := by
    change ¬ ((4096#usize).val < (256#usize).val); omega
  have hnot_gt8 : ¬ ((8#usize) > Slice.len witnessPointsBuf) := by
    change ¬ (witnessPointsBuf.length < (8#usize).val); omega
  have hnot_gt16 : ¬ ((16#usize) > Slice.len witnessPointsBuf) := by
    change ¬ (witnessPointsBuf.length < (16#usize).val); omega
  have hk0_ne_max : alloc.vec.Vec.len k0 ≠ MAX_GROUPS := by
    intro h; have := congrArg UScalar.val h; rw [MAX_GROUPS_val] at this
    change k0.val.length = 32 at this; simp [hk0_val] at this
  have hk1_ne_max : alloc.vec.Vec.len k1 ≠ MAX_GROUPS := by
    intro h; have := congrArg UScalar.val h; rw [MAX_GROUPS_val] at this
    change k1.val.length = 32 at this; simp [hk1_v] at this
  refine ⟨g4, k2, ?_, hg4_v, hk2_v⟩
  -- Step 0 (t0 -> pushes witnessKey0, group 0, shared = false)
  have hstep0 : preflight_groups_loop0.body 4096#usize witnessTerms witnessPointsBuf k0 g0 false 0#usize =
      ok (ControlFlow.cont (k1, g1, false, 1#usize)) := by
    unfold preflight_groups_loop0.body
    have hlt0 : (0#usize) < Slice.len witnessTerms := by change (0#usize).val < witnessTerms.length; omega
    simp only [hlt0, ↓reduceIte]
    rw [slice_index_usize_ok witnessTerms 0#usize (by omega), bind_ok, hadd01, bind_ok]
    simp only [witnessTerms, witnessTermsList, Slice.from_val, h0v, List.getElem_cons_zero,
      lift, bind_ok, hca_256, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      hnot_gt256, ↓reduceIte, hca_0_8, hnot_gt8]
    rw [hs0_ok, bind_ok]; simp only [hslen0, hbits_gt8, ↓reduceIte]
    rw [hshl8, bind_ok]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_short8]
    rw [hrem0 0#usize 256#usize h0v (by omega), bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub88, bind_ok, hsf0_ok, bind_ok, hfind0, bind_ok]
    simp only [hk0_ne_max, ↓reduceIte]
    rw [slice_index_usize_ok sf0 0#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 1#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 2#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 3#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 4#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 5#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 6#usize (by omega), bind_ok,
        slice_index_usize_ok sf0 7#usize (by omega), bind_ok,
        hcopy_arr sf0 witnessKey0 hsf0_len hsf0_k0, hk1_ok, bind_ok]
    simp only [hcast0]
    rw [hg1_ok, bind_ok]
  -- Step 1 (t1 -> matches group 0, shared = true)
  have hstep1 : preflight_groups_loop0.body 4096#usize witnessTerms witnessPointsBuf k1 g1 false 1#usize =
      ok (ControlFlow.cont (k1, g2, true, 2#usize)) := by
    unfold preflight_groups_loop0.body
    have hlt1 : (1#usize) < Slice.len witnessTerms := by change (1#usize).val < witnessTerms.length; omega
    simp only [hlt1, ↓reduceIte]
    rw [slice_index_usize_ok witnessTerms 1#usize (by omega), bind_ok, hadd11, bind_ok]
    simp only [witnessTerms, witnessTermsList, Slice.from_val, h1v, List.getElem_cons_succ, List.getElem_cons_zero,
      lift, bind_ok, hca_256, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      hnot_gt256, ↓reduceIte, hca_0_8, hnot_gt8]
    rw [hs0_ok, bind_ok]; simp only [hslen0, hbits_gt8, ↓reduceIte]
    rw [hshl8, bind_ok]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_short8]
    rw [hrem0 0#usize 256#usize h0v (by omega), bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub88, bind_ok, hsf0_ok, bind_ok, hfind1, bind_ok]
    simp only [hcast0']
    rw [hg2_ok, bind_ok]
  -- Step 2 (t2 -> pushes witnessKey1, group 1, shared = true)
  have hstep2 : preflight_groups_loop0.body 4096#usize witnessTerms witnessPointsBuf k1 g2 true 2#usize =
      ok (ControlFlow.cont (k2, g3, true, 3#usize)) := by
    unfold preflight_groups_loop0.body
    have hlt2 : (2#usize) < Slice.len witnessTerms := by change (2#usize).val < witnessTerms.length; omega
    simp only [hlt2, ↓reduceIte]
    rw [slice_index_usize_ok witnessTerms 2#usize (by omega), bind_ok, hadd21, bind_ok]
    simp only [witnessTerms, witnessTermsList, Slice.from_val, h2v, List.getElem_cons_succ, List.getElem_cons_zero,
      lift, bind_ok, hca_256, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      hnot_gt256, ↓reduceIte, hca_8_8, hnot_gt16]
    rw [hs1_ok, bind_ok]; simp only [hslen1, hbits_gt8, ↓reduceIte]
    rw [hshl8, bind_ok]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_short8]
    rw [hrem0 0#usize 256#usize h0v (by omega), bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub88, bind_ok, hsf1_ok, bind_ok, hfind2, bind_ok]
    simp only [hk1_ne_max, ↓reduceIte]
    rw [slice_index_usize_ok sf1 0#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 1#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 2#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 3#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 4#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 5#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 6#usize (by omega), bind_ok,
        slice_index_usize_ok sf1 7#usize (by omega), bind_ok,
        hcopy_arr sf1 witnessKey1 hsf1_len hsf1_k1, hk2_ok, bind_ok]
    simp only [hcast1]
    rw [hg3_ok, bind_ok]
  -- Step 3 (t3 -> matches group 1, shared = true)
  have hstep3 : preflight_groups_loop0.body 4096#usize witnessTerms witnessPointsBuf k2 g3 true 3#usize =
      ok (ControlFlow.cont (k2, g4, true, 4#usize)) := by
    unfold preflight_groups_loop0.body
    have hlt3 : (3#usize) < Slice.len witnessTerms := by change (3#usize).val < witnessTerms.length; omega
    simp only [hlt3, ↓reduceIte]
    rw [slice_index_usize_ok witnessTerms 3#usize (by omega), bind_ok, hadd31, bind_ok]
    simp only [witnessTerms, witnessTermsList, Slice.from_val, h3v, List.getElem_cons_succ, List.getElem_cons_zero,
      lift, bind_ok, hca_256, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      hnot_gt256, ↓reduceIte, hca_8_8, hnot_gt16]
    rw [hs1_ok, bind_ok]; simp only [hslen1, hbits_gt8, ↓reduceIte]
    rw [hshl8, bind_ok]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_short8]
    rw [hrem0 0#usize 256#usize h0v (by omega), bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsub88, bind_ok, hsf1_ok, bind_ok, hfind3, bind_ok]
    simp only [hcast1']
    rw [hg4_ok, bind_ok]
  -- Step 4 (termination: idx = 4 == terms.len, shared = true -> some (g4, k2))
  have hstep4 : preflight_groups_loop0.body 4096#usize witnessTerms witnessPointsBuf k2 g4 true 4#usize =
      ok (ControlFlow.done (some (g4, k2))) := by
    unfold preflight_groups_loop0.body
    have hnot4 : ¬ ((4#usize) < Slice.len witnessTerms) := by change ¬ ((4#usize).val < witnessTerms.length); omega
    simp only [hnot4, ↓reduceIte]
  unfold preflight_groups_loop0
  exact loop_step_cont hstep0 (loop_step_cont hstep1 (loop_step_cont hstep2 (loop_step_cont hstep3 (loop_step_done hstep4))))

private theorem ofExecFp2_eq_zero_of_toNat (s : ZK60.Exec.Fp2)
    (h0 : s.c0.v.toNat = 0) (h1 : s.c1.v.toNat = 0) :
    ofExecFp2 s = field.Fp2.ZERO := by
  unfold ofExecFp2 field.Fp2.ZERO field.Fp.ZERO
  apply congrArg₂ field.Fp2.mk
  · apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change s.c0.v.toBitVec.toNat = (0#u64).bv.toNat
    rw [show s.c0.v.toBitVec.toNat = s.c0.v.toNat from rfl, h0]; rfl
  · apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change s.c1.v.toBitVec.toNat = (0#u64).bv.toNat
    rw [show s.c1.v.toBitVec.toNat = s.c1.v.toNat from rfl, h1]; rfl

open Polynomial in
/-- **Concrete non-vacuity witness on `K = AdjoinRoot (X^2 - 7)`:**
On a full 4,096-word tile with two sharing depth-8 terms (group 0, nonzero combined scale `2`)
and one cancelling depth-8 pair (group 1, combined scale `0` exercising the `!scale.is_zero()` skip):
1. `preflight_groups` accepts and produces `groups = [0, 0, 1, 1]`, `keys = [s₁, s₂]`;
2. the cancelling pair sums to `Fp2.ZERO` (`is_zero = true`) while the sharing pair sums to nonzero;
3. `add_grouped_tile` and `add_terms_tile` both succeed and return the **exact same**
   bit-for-bit `Slice field.Fp2` output `out`. -/
theorem t5_grouped_concrete_witness :
    ∃ (groups : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec (Array field.Fp2 8#usize))
      (out : Slice field.Fp2),
      preflight_groups 4096#usize witnessTerms witnessPointsBuf = ok (some (groups, keys)) ∧
      groups.val = [0#u8, 0#u8, 1#u8, 1#u8] ∧
      keys.length = 2 ∧
      (field.Fp2.add field.Fp2.ONE fp2NegOne = ok field.Fp2.ZERO ∧
        field.Fp2.is_zero field.Fp2.ZERO = ok true) ∧
      (∃ s2, field.Fp2.add field.Fp2.ONE field.Fp2.ONE = ok s2 ∧
        field.Fp2.is_zero s2 = ok false) ∧
      add_grouped_tile witnessDst 0#usize witnessTerms witnessPointsBuf groups.deref keys.deref = ok out ∧
      add_terms_tile witnessDst 0#usize witnessTerms witnessPointsBuf = ok out := by
  have : Fact (Irreducible (X ^ 2 - C 7 : GF[X])) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (fun b hb => ZK60.Exec.seven_not_square b (by rw [← hb]; ring))⟩
  obtain ⟨_, hroot⟩ := ZK60.Hiding.adjoinRoot_finrank (F := GF) (κ := 7) ZK60.Exec.seven_not_square
  let K := AdjoinRoot (X ^ 2 - C 7 : GF[X])
  let U : K := AdjoinRoot.root (X ^ 2 - C 7 : GF[X])
  have hU : U ^ 2 = algebraMap GF K 7 := hroot
  rcases witness_preflight_ok with ⟨groups, keys, hpre, hgv, hkv⟩
  have hcdst : canonList witnessDst.val := by
    intro x hx
    simp only [witnessDst, Slice.from_val, List.mem_replicate] at hx
    rw [hx.2]; exact canon_zero
  have hcpt : canonList witnessPointsBuf.val := by
    intro x hx
    simp only [witnessPointsBuf, Slice.from_val, witnessPointsList, witnessKey0, witnessKey1,
      Array.make_val, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
                   (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact canon_fp2One | exact canon_zero
  have hamt : ∀ t ∈ witnessTerms.val, (toExecFp2 t.amount).Canon := by
    intro t ht
    simp only [witnessTerms, Slice.from_val, witnessTermsList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact canon_fp2One
    · exact canon_fp2One
    · exact canon_fp2One
    · exact canon_fp2NegOne
  have hcancel : field.Fp2.add field.Fp2.ONE fp2NegOne = ok field.Fp2.ZERO := by
    rw [fp2_add_eq]
    apply congrArg ok
    have hc1_0 : (toExecFp field.Fp2.ONE.c0).Canon := canon_fp2One.1
    have hc1_1 : (toExecFp field.Fp2.ONE.c1).Canon := canon_fp2One.2
    have hc2_0 : (toExecFp fp2NegOne.c0).Canon := canon_fp2NegOne.1
    have hc2_1 : (toExecFp fp2NegOne.c1).Canon := canon_fp2NegOne.2
    have h0 : ((toExecFp field.Fp2.ONE.c0).add (toExecFp fp2NegOne.c0)).v.toNat = 0 := by
      rw [ZK60.Exec.Fp.add_toNat _ _ hc1_0 hc2_0, ZK60.Exec.Fp.gP_val]
      have ha : (toExecFp field.Fp2.ONE.c0).v.toNat = 1 := by unfold field.Fp2.ONE field.Fp.ONE; decide
      have hb : (toExecFp fp2NegOne.c0).v.toNat = 18446744069414584320 := rfl
      omega
    have h1 : ((toExecFp field.Fp2.ONE.c1).add (toExecFp fp2NegOne.c1)).v.toNat = 0 := by
      rw [ZK60.Exec.Fp.add_toNat _ _ hc1_1 hc2_1, ZK60.Exec.Fp.gP_val]
      have ha : (toExecFp field.Fp2.ONE.c1).v.toNat = 0 := by unfold field.Fp2.ONE field.Fp.ZERO; decide
      have hb : (toExecFp fp2NegOne.c1).v.toNat = 0 := by unfold fp2NegOne field.Fp.ZERO; decide
      omega
    exact ofExecFp2_eq_zero_of_toNat _ h0 h1
  have hzero_true : field.Fp2.is_zero field.Fp2.ZERO = ok true := by
    rw [fp2_is_zero_eq]; congr 1; unfold field.Fp2.ZERO field.Fp.ZERO; decide
  have hshare : ∃ s2, field.Fp2.add field.Fp2.ONE field.Fp2.ONE = ok s2 ∧
      field.Fp2.is_zero s2 = ok false := by
    refine ⟨ofExecFp2 ((toExecFp2 field.Fp2.ONE).add (toExecFp2 field.Fp2.ONE)),
      fp2_add_eq _ _, ?_⟩
    rw [fp2_is_zero_eq]; congr 1
    have hc1_0 : (toExecFp field.Fp2.ONE.c0).Canon := canon_fp2One.1
    have h2 : ((toExecFp field.Fp2.ONE.c0).add (toExecFp field.Fp2.ONE.c0)).v.toNat = 2 := by
      rw [ZK60.Exec.Fp.add_toNat _ _ hc1_0 hc1_0, ZK60.Exec.Fp.gP_val]
      have ha : (toExecFp field.Fp2.ONE.c0).v.toNat = 1 := by unfold field.Fp2.ONE field.Fp.ONE; decide
      omega
    have hne : (ofExecFp2 ((toExecFp2 field.Fp2.ONE).add (toExecFp2 field.Fp2.ONE))).c0 ≠ 0#u64 := by
      intro hc
      have h0 := congrArg UScalar.val hc
      change ((toExecFp field.Fp2.ONE.c0).add (toExecFp field.Fp2.ONE.c0)).v.toNat = 0 at h0
      omega
    simp [hne]
  have hdst4 : witnessDst.length = 4096 := by
    simp only [witnessDst, Slice.length, Slice.from_val, List.length_replicate]
  have hdiv : 4096 ∣ (0#usize).val := by
    have : (0#usize).val = 0 := by scalar_tac
    rw [this]; exact dvd_zero _
  have hbound : (0#usize).val + 4096 ≤ (4096#usize).val := by
    have h0 : (0#usize).val = 0 := by scalar_tac
    have h4 : (4096#usize).val = 4096 := by scalar_tac
    omega
  rcases add_grouped_tile_of_preflight_eq_add_terms_tile (K := K) U hU 4096#usize witnessDst
      0#usize witnessTerms witnessPointsBuf groups keys hpre hdst4 hdiv hbound hcdst hcpt hamt with
    ⟨out, hG, hB⟩
  refine ⟨groups, keys, out, hpre, hgv, ?_, ⟨hcancel, hzero_true⟩, hshare, hG, hB⟩
  change keys.val.length = 2; simp [hkv]

end ConcreteWitness

end D102.BatBridgeT5
