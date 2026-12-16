/-
Endpoint opening matrices from the executable row encoder.

The message block is the row form evaluated on the standard basis. The pad
block is the encoder's vanishing factor times the powers of its point.
Their matrix action equals encPoly, with no abstract encoder premise.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DIndices
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEncoder

open scoped BigOperators
open ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestShield
open ZK60.ProtocolClassify
open ZK60.HonestOpen (ofFn_getD)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DIndices (Cover)

section Matrix

variable {F : Type} [Field F] {n Q N : ℕ}

/-- The encoder's complete opening matrix, including its actual message block. -/
noncomputable def encoderMatrix (R : RowForm F n) (pts : Fin N → F) :
    Matrix (Fin N) (Fin n ⊕ Fin Q) F :=
  fun j => Sum.elim
    (fun i => (R.poly (Pi.single i 1)).eval (pts j))
    (fun l => (pts j ^ n - 1) * pts j ^ (l : ℕ))

theorem encoderMatrix_pad (R : RowForm F n) (pts : Fin N → F) (j : Fin N) (l : Fin Q) :
    encoderMatrix R pts j (Sum.inr l) = (pts j ^ n - 1) * pts j ^ (l : ℕ) := rfl

/-- Linearity fixes the message block, including Lagrange row forms. -/
theorem message_matrix_eval (R : RowForm F n) (d : Fin n → F) (x : F) :
    ∑ i : Fin n, (R.poly (Pi.single i 1)).eval x * d i = (R.poly d).eval x := by
  classical
  have hd : ∑ i : Fin n, Pi.single i (d i) = d :=
    LinearMap.sum_single_apply (fun _ : Fin n => F) d
  calc
    _ = ∑ i : Fin n, (R.poly (Pi.single i (d i))).eval x := by
      apply Finset.sum_congr rfl
      intro i _
      have hs : Pi.single i (d i) = d i • Pi.single i (1 : F) := by
        rw [← Pi.single_smul]
        simp
      rw [hs, map_smul, Polynomial.eval_smul, smul_eq_mul, mul_comm]
    _ = (R.poly (∑ i : Fin n, Pi.single i (d i))).eval x := by
      rw [map_sum, Polynomial.eval_finsetSum]
    _ = (R.poly d).eval x := congrArg (fun v => (R.poly v).eval x) hd

/-- Exact encoded value for the same message and pad coefficients. -/
theorem encoderMatrix_apply (R : RowForm F n) (pts : Fin N → F)
    (d : Fin n → F) (g : Fin Q → F) (j : Fin N) :
    ∑ c : Fin n ⊕ Fin Q, encoderMatrix R pts j c * Sum.elim d g c =
      (encPoly R d g).eval (pts j) := by
  rw [Fintype.sum_sum_type]
  simp only [encoderMatrix, Sum.elim_inl, Sum.elim_inr]
  rw [message_matrix_eval, encPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    eval_coefPoly, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- In particular the completed distinct-column matrix reads the same encoder. -/
theorem encoderMatrix_sample {k : ℕ} (R : RowForm F n) (pts : Fin N → F)
    (idx : Fin k → Fin N) (d : Fin n → F) (g : Fin Q → F) :
    (fun j : Fin k => ∑ c : Fin n ⊕ Fin Q, encoderMatrix R pts (idx j) c * Sum.elim d g c) =
      fun j => (encPoly R d g).eval (pts (idx j)) := by
  funext j
  exact encoderMatrix_apply R pts d g (idx j)

/-- The exact encoder matrix has a surjective auxiliary pad block for every
sample, using only the static domain geometry and the available pad count. -/
theorem encoderMatrix_pad_surjective {k : ℕ} (R : RowForm F n) (pts : Fin N → F)
    {idx : Fin k → Fin N} (C : Cover idx) (hkQ : k ≤ Q)
    (hp : Function.Injective pts) (hz : ∀ j, pts j ^ n - 1 ≠ 0) :
    Function.Surjective
      (fun p : Fin Q → F => fun j : Fin k =>
        ∑ l, encoderMatrix R pts (C.points j) (Sum.inr l) * p l) :=
  C.matrix_pad_surjective hkQ pts (fun j => pts j ^ n - 1) hp hz
    (encoderMatrix R pts) (encoderMatrix_pad R pts)

end Matrix

/-! The actual base-field table builder uses these matrix entries. -/

/-- The code's fixed coset point, before evaluation of any private row. -/
noncomputable def codePoints (k : ℕ) : Fin (2 ^ k) → GF :=
  fun j => (7 : GF) * (rootFp k).toGF ^ (j : ℕ)

theorem codePoints_eq_code (k : ℕ) (hk : k ≤ 31) (j : Fin (2 ^ k)) :
    codePoints k j = (cosetPt (rootFp k) j.val).toGF := by
  have hj : j.val < 2 ^ 64 := lt_of_lt_of_le j.isLt
    (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 64))
  rw [cosetPt, Fp.toGF_mul, Fp.toGF_pow, seven_toGF,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj]
  rfl

/-- Every actual `mkPcsTable` column entry is the matrix action of its clear row. -/
theorem mkPcsTable_matrix (logN lr q : ℕ) (h : logN ≤ 32) (hkl : logN + lr ≤ 31)
    (rows : List (List Fp)) (salts : ℕ → Dig)
    (i : Fin rows.length) (j : Fin (2 ^ (logN + lr))) :
    (((mkPcsTable logN lr q h rows salts).cols j.val).getD i.val Fp.zero).toGF =
      ∑ c : Fin (2 ^ logN) ⊕ Fin q,
        encoderMatrix (lagGF logN h) (codePoints (logN + lr)) j c *
          Sum.elim
            (fun t : Fin (2 ^ logN) => ((rows.getD i.val []).getD t.val Fp.zero).toGF)
            (fun l : Fin q => ((rows.getD i.val []).getD (2 ^ logN + l.val) Fp.zero).toGF) c := by
  have he : ((mkPcsTable logN lr q h rows salts).cols j.val).getD i.val Fp.zero =
      Fp.ofGF ((encPoly (lagGF logN h)
        (fun t : Fin (2 ^ logN) => ((rows.getD i.val []).getD t.val Fp.zero).toGF)
        (fun l : Fin q => ((rows.getD i.val []).getD (2 ^ logN + l.val) Fp.zero).toGF)).eval
          (cosetPt (rootFp (logN + lr)) j.val).toGF) :=
    getD_map_lt' _ rows i.val i.isLt [] Fp.zero
  rw [he, Fp.toGF_ofGF, encoderMatrix_apply, codePoints_eq_code _ hkl]

/-! The retained token-plane table, with its actual installed coin layout. -/

open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)

/-- The token table's two non-mask data rows: the token plane and the zero filler. -/
noncomputable def tokenSource {Dt : Type} (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (d : Dt) (r : Fin 2) : Fin (2 ^ 8) → GF :=
  if r.val = 0 then posPlane shdP_epPos (tokOf d) 0 else 0

theorem token_points_off (j : Fin (2 ^ 11)) : epPts j ^ (2 ^ 8) - 1 ≠ 0 :=
  Hiding.coset_zn_ne_zero (N := 2 ^ 11) (n := 2 ^ 8) (by decide)
    (7 : GF) (rootGF 11) (rootGF_isPrimitiveRoot (by decide)).pow_eq_one
    (seven_pow_two_pow_ne_one (by decide : 11 ≤ 31)) j.val

/-- Native endpoint data on the actual token source and encoder. Its explicit
weight-independence conditions must later be derived from the run's checks. -/
noncomputable def tokenData {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb]) : PcsStdData GF shdP_K Dt shdP_teSpec 256 where
  E := fun j => encoderMatrix epForm epPts ((SolB1DIndices.complete11 idx).points j)
  ω := w
  d := tokenSource tokOf
  hab := hab
  hp := hp
  hE := encoderMatrix_pad_surjective epForm epPts (SolB1DIndices.complete11 idx)
    le_rfl ep_pts_injective token_points_off

/-- The six physical token rows in the exact installer order. -/
noncomputable def tokenRow {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) : Hiding.Row GF (2 ^ 8) 256 :=
  if r.val = 0 then Sum.elim (tokenSource tokOf d 0) (c.1.1 (0 : Fin 2))
  else if r.val = 1 then c.1.2.1 ((0 : Fin 1), true)
  else if r.val = 2 then c.1.2.1 ((0 : Fin 1), false)
  else if r.val = 3 then c.1.2.2 true
  else if r.val = 4 then c.1.2.2 false
  else Sum.elim (tokenSource tokOf d 1) (c.1.1 (1 : Fin 2))

/-- Exact actual-table column formula at the token plane. -/
theorem token_column_matrix {Hdr : Type} (tag : MTag)
    (tok : ZK60.RunShape.Shield.shieldS0.Tok → ℕ) (r : EpxSalt 6)
    (i : Fin 6) (j : Fin (2 ^ 11)) :
    (((shdP_epTable (Hdr := Hdr) tag tok r).cols j.val).getD i.val Fp.zero).toGF =
      ∑ c : Fin (2 ^ 8) ⊕ Fin 256, encoderMatrix epForm epPts j c *
        Sum.elim (epxMsg 6 1 shdP_epPlace shdP_epPos tok r i) (r.pads i) c := by
  have hget : ((shdP_epTable (Hdr := Hdr) tag tok r).cols j.val).getD i.val Fp.zero =
      Fp.ofGF ((shdP_cin Hdr tag).word tok r i j) := by
    simp only [shdP_epTable, dite_eq_left j.isLt]
    exact ofFn_getD (fun s : Fin 6 => Fp.ofGF ((shdP_cin Hdr tag).word tok r s j))
      i.val i.isLt Fp.zero
  rw [hget, Fp.toGF_ofGF, encoderMatrix_apply]
  rfl

/-- Resolve the data-row selection once, without evaluating a whole table. -/
theorem token_msg_eq (tok : ZK60.RunShape.Shield.shieldS0.Tok → ℕ)
    (r : EpxSalt 6) (i : Fin 6) :
    epxMsg 6 1 shdP_epPlace shdP_epPos tok r i =
      if i.val = 0 then posPlane shdP_epPos tok 0 else r.msgs i := by
  classical
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    have he : i = shdP_epPlace (0 : Fin 1) := Fin.ext hi
    rw [he]
    exact epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective tok r 0
  · have hn : ¬ ∃ k, shdP_epPlace k = i := by
      rintro ⟨k, hk⟩
      apply hi
      have hki : i.val = k.val := congrArg Fin.val hk.symm
      have hk0 : k.val = 0 := by have hklt : k.val < 1 := k.isLt; omega
      exact hki.trans hk0
    rw [ite_eq_right hi]
    exact dite_eq_right hn

/-- Every installed message word is the corresponding native row coordinate. -/
theorem tokenRow_message {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) (t : Fin (2 ^ 8)) :
    tokenRow tokOf d c r (Sum.inl t) =
      epxMsg 6 1 shdP_epPlace shdP_epPos (tokOf d) (jTeCoinsToEpx c) r t := by
  rw [token_msg_eq]
  fin_cases r <;> simp [tokenRow, tokenSource, jTeCoinsToEpx, rowMsg] <;> rfl

/-- Every installed pad word is the corresponding native row coordinate. -/
theorem tokenRow_pad {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) (l : Fin 256) :
    tokenRow tokOf d c r (Sum.inr l) = (jTeCoinsToEpx c).pads r l := by
  fin_cases r <;> simp [tokenRow, jTeCoinsToEpx] <;> rfl

/-- Installed token columns are the native matrix action on all six physical rows. -/
theorem token_installed_column {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) (j : Fin (2 ^ 11)) :
    (((shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols j.val).getD r.val Fp.zero).toGF =
      ∑ a : Fin (2 ^ 8) ⊕ Fin 256, encoderMatrix epForm epPts j a * tokenRow tokOf d c r a := by
  rw [token_column_matrix]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  cases a with
  | inl t => exact (tokenRow_message tokOf d c r t).symm
  | inr l => exact (tokenRow_pad tokOf d c r l).symm

/-- Read a physical token column from the native opening view. -/
def tokenViewColumn (v : PcsStdView GF shdP_K shdP_teSpec 256) (j : Fin 256) (r : Fin 6) : GF :=
  if r.val = 0 then v.1.2.2.1 (0 : Fin 2) j
  else if r.val = 1 then v.1.2.2.2.1 ((0 : Fin 1), true) j
  else if r.val = 2 then v.1.2.2.2.1 ((0 : Fin 1), false) j
  else if r.val = 3 then v.1.2.2.2.2 true j
  else if r.val = 4 then v.1.2.2.2.2 false j
  else v.1.2.2.1 (1 : Fin 2) j

set_option maxRecDepth 12000 in
private theorem token_view_column_dot {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (E : Matrix (Fin 256) (Fin (2 ^ 8) ⊕ Fin 256) GF)
    (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) (r : Fin 6) :
    tokenViewColumn (Hiding.openingView E w (tokenSource tokOf d) c.1, c.2) j r =
      ∑ a : Fin (2 ^ 8) ⊕ Fin 256, E j a * tokenRow tokOf d c r a := by
  fin_cases r <;> rfl

theorem tokenData_view_column {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) (r : Fin 6) :
    tokenViewColumn ((tokenData tokOf idx w hab hp).view d c) j r =
      ∑ a : Fin (2 ^ 8) ⊕ Fin 256,
        encoderMatrix epForm epPts ((SolB1DIndices.complete11 idx).points j) a * tokenRow tokOf d c r a :=
  token_view_column_dot tokOf d
    (fun j => encoderMatrix epForm epPts ((SolB1DIndices.complete11 idx).points j)) w c j r

/-- The native view recovers actual token columns at every sampled index,
including duplicate challenges, on the same installed coins. -/
theorem tokenData_recovers_columns {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) (r : Fin 6) :
    tokenViewColumn ((tokenData tokOf idx w hab hp).view d c)
      ((SolB1DIndices.complete11 idx).select j) r =
      (((shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val).getD r.val Fp.zero).toGF := by
  have hs := congrArg
    (fun q : Fin (2 ^ 11) => ∑ a : Fin (2 ^ 8) ⊕ Fin 256,
      encoderMatrix epForm epPts q a * tokenRow tokOf d c r a)
    ((SolB1DIndices.complete11 idx).covers j)
  exact (tokenData_view_column tokOf idx w hab hp d c _ r).trans
    (hs.trans (token_installed_column (Hdr := Hdr) tag tokOf d c r (idx j)).symm)

/-- Recovery is equality of canonical executable words, suitable for leaf bytes. -/
theorem tokenData_recovers_word {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) (r : Fin 6) :
    Fp.ofGF (tokenViewColumn ((tokenData tokOf idx w hab hp).view d c)
      ((SolB1DIndices.complete11 idx).select j) r) =
      ((shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val).getD r.val Fp.zero := by
  let xs := (shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val
  have hlen : xs.length = 6 :=
    (shdP_epTable_cols_length (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c) _).trans
      (shdP_epTable_rows_length (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c))
  have hmem : xs.getD r.val Fp.zero ∈ xs :=
    mem_of_getD_lt xs r.val (by rw [hlen]; exact r.isLt) Fp.zero
  have hcan : (xs.getD r.val Fp.zero).Canon :=
    shdP_epTable_cols_canon (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c) _ _ hmem
  exact (congrArg Fp.ofGF (tokenData_recovers_columns (Hdr := Hdr) tag tokOf idx w hab hp d c j r)).trans
    (Fp.ofGF_toGF _ hcan)

theorem tokenData_salts {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) :
    ((tokenData tokOf idx w hab hp).view d c).2 = c.2 := rfl

/-- Serialize one recovered physical token column in executable row order. -/
def tokenBuildColumn (v : PcsStdView GF shdP_K shdP_teSpec 256) (j : Fin 256) : List Fp :=
  List.ofFn fun r : Fin 6 => Fp.ofGF (tokenViewColumn v j r)

theorem tokenData_recovers_column_list {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) :
    tokenBuildColumn ((tokenData tokOf idx w hab hp).view d c)
      ((SolB1DIndices.complete11 idx).select j) =
      (shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val := by
  have hlen : ((shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val).length = 6 :=
    (shdP_epTable_cols_length (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c) _).trans
      (shdP_epTable_rows_length (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c))
  refine List.ext_getElem (by rw [tokenBuildColumn, List.length_ofFn, hlen]) fun i hi hi' => ?_
  have hi6 : i < 6 := by simpa only [tokenBuildColumn, List.length_ofFn] using hi
  have hw := tokenData_recovers_word (Hdr := Hdr) tag tokOf idx w hab hp d c j ⟨i, hi6⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at hw
  simpa only [tokenBuildColumn, List.getElem_ofFn] using hw

/-- Exact D109 salted-leaf payload recovered from the native view. -/
theorem tokenData_recovers_leaf_bytes {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (w : Hiding.Weights shdP_K (Fin 2) (Fin 1))
    (hab : ∀ g, LinearIndependent GF ![w.a g, w.b g])
    (hp : LinearIndependent GF ![w.pa, w.pb])
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) :
    (((tokenData tokOf idx w hab hp).view d c).2 (idx j)).toList ++
        colBytes (tokenBuildColumn ((tokenData tokOf idx w hab hp).view d c)
          ((SolB1DIndices.complete11 idx).select j)) =
      ((jTeCoinsToEpx c).salts (idx j)).toList ++
        colBytes ((shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val) :=
  congrArg (fun xs : List Fp => (c.2 (idx j)).toList ++ colBytes xs)
    (tokenData_recovers_column_list (Hdr := Hdr) tag tokOf idx w hab hp d c j)

/-! Non-vacuity: an actual token component and an incorrect-message-block control. -/

noncomputable def fixtureWeights : Hiding.Weights shdP_K (Fin 2) (Fin 1) where
  wD := fun _ _ => 0
  a := fun _ => 1
  b := fun _ => shdP_U
  pD := fun _ => 0
  pG := fun _ => 0
  pa := 1
  pb := shdP_U

theorem fixture_hab (g : Fin 1) :
    LinearIndependent GF ![fixtureWeights.a g, fixtureWeights.b g] :=
  shdP_zsPair_linInd

theorem fixture_hp : LinearIndependent GF ![fixtureWeights.pa, fixtureWeights.pb] :=
  shdP_zsPair_linInd

noncomputable def fixtureMatrix : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
  encoderMatrix (coefForm (by decide)) (fun _ => 2)

def fixtureRaw : Fin 1 ⊕ Fin 1 → ℚ := Sum.elim (fun _ => 3) (fun _ => 5)

theorem fixture_value : ∑ a : Fin 1 ⊕ Fin 1, fixtureMatrix 0 a * fixtureRaw a = 8 := by
  norm_num [fixtureMatrix, fixtureRaw, encoderMatrix, coefForm, coefPoly_apply,
    Fintype.sum_sum_type]

theorem fixture_wrong_block :
    (∑ a : Fin 1 ⊕ Fin 1,
      Sum.elim (fun _ : Fin 1 => (0 : ℚ)) (fun _ : Fin 1 => 1) a * fixtureRaw a) = 5 ∧
    (5 : ℚ) ≠ 8 := by
  norm_num [fixtureRaw, Fintype.sum_sum_type]

noncomputable def fixtureData : PcsStdData GF shdP_K Unit shdP_teSpec 256 :=
  tokenData (fun _ _ => 0) (fun _ => 0) fixtureWeights fixture_hab fixture_hp

def fixtureTag : MTag := ⟨some zeroDig, some zeroDig, some zeroDig⟩

def FixtureRecovers : Prop :=
  ∀ (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) (r : Fin 6),
    Fp.ofGF (tokenViewColumn (fixtureData.view () c)
      ((SolB1DIndices.complete11 (fun _ => 0)).select j) r) =
      ((shdP_epTable (Hdr := Unit) fixtureTag (fun _ => 0) (jTeCoinsToEpx c)).cols 0).getD r.val Fp.zero

theorem fixture_recovers : FixtureRecovers :=
  fun c j r => tokenData_recovers_word (Hdr := Unit) fixtureTag
    (fun _ : Unit => fun _ => 0) (fun _ => 0) fixtureWeights fixture_hab fixture_hp () c j r

/-- The component recovers actual token-table words for every coin choice,
and an encoder with the same pad block but a wrong message block is rejected. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (∀ g : Fin 1, LinearIndependent GF ![fixtureWeights.a g, fixtureWeights.b g]) ∧
    LinearIndependent GF ![fixtureWeights.pa, fixtureWeights.pb] ∧ (2 : ℚ) ^ 1 - 1 ≠ 0
  honestAccepts _ :=
    (∑ a : Fin 1 ⊕ Fin 1, fixtureMatrix 0 a * fixtureRaw a = 8) ∧
    ((∑ a : Fin 1 ⊕ Fin 1,
      Sum.elim (fun _ : Fin 1 => (0 : ℚ)) (fun _ : Fin 1 => 1) a * fixtureRaw a) = 5 ∧ (5 : ℚ) ≠ 8) ∧
    FixtureRecovers

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_hab, fixture_hp, by norm_num⟩, fixture_value, fixture_wrong_block, fixture_recovers⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEncoder
