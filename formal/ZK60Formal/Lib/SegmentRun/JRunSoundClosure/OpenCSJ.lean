/-
Profile J v2 (D109), the reduction lane: **the two stage openings' constants at S, their tightened form, OUT-C's replay
offset, and D105's fixed part on each route** (the coordinator's fixed-part problem after `FinalCSJ3.fixed_overS`).

The openings are charged at their stage provers' budgets: IN-C (`StageOpen.BndI.jso_bndI`, `(q + 1)·4,259,841/2^126`) at
`q = qa + 613`, OUT-C (`StageOpen.BndO.jso_bndO`, `(q + 1)·3,932,161/2^126`) at `q = qa + oO`, `oO = 613 + Σ_{j<26} qb j`.
Each bound is a sum of Merkle extraction terms and three kinds' doomed-and-alive terms (`opB`, `M`, `opA`).

* §1, S's leaf: **`ocs_sx_u126`**: the salted extraction failure (`SaltXJ.sOpenX_fail_run`) is within
  `(q + 1)·(2^16 + 2^18)/2^126`, v1's constant for the same run size; **`ocs_sx_t`**: within `(q + 1)·2/2^126` at its
  size. The extraction terms are the openings' only leaf-dependent terms; the kinds' bounds (`StageOpen.Kinds`) hold at
  any profile, reader and valid kinds data.
* §2, the kinds at their size: **`ocs_kind_t`** (a kind with `εmax ≤ 2^-j`, `B ≤ n·2^-j`, `k + j = 128`:
  `(q·2^k + n·2^k)·2^-128 + (q + 1)·2/2^126`; the linear part is no longer rounded up to `(q + 1)·n·2^-j`),
  `ocs_dmal_t`, **`ocs_opB_t`** (`k = 2`, `n = 1`), **`ocs_M_t`** (`k = 22`, `n = 3`), **`ocs_opA_t`** (`k = 18`,
  `n = 1`), at any valid profile as in `StageOpen.Kinds`.
* The tightened opening bounds `ocsInT`, `ocsOutT` (two or one extraction terms at `u126 q 2`, the three kinds at their
  size): **`ocsInT_units`**: `(q·4,456,492 + 12,845,100)·2^-128`; **`ocsOutT_units`**: `(q·4,456,484 + 12,845,092)·2^-128`.
* §3, OUT-C's offset: **`ocs_offO_ge`**: `613 + Σ_{j<26} jcQbJH … j ≥ 122,371` for every first rung
  (`Budget97.jcQbJH_ge`: each block's replay is at least `4,683` queries).
* §4, D105's fixed part (`2^33` units of `2^-128`) on each route. `ocsBase = 7,131,214,158` is the old fixed part without
  the openings' old `q = 0` charges (`ocs_base`):
  - v1 constants (S's are the same, §1): **`ocs_fix_v1`**: at least `1,942,339,007,222` units (about `2^-87.18`) for
    `oO ≥ 122,371`;
  - tightened: **`ocs_fix_tIN`**: IN-C alone at offset `613` gives `9,875,888,854 > 2^33`; **`ocs_fix_t`**: so for every
    `oO`;
  - charged on the prover's own queries (kinds' `εmax` at `qa` only, the replay inside each kind's `B`), collisions at
    their size: **`ocs_fix_own`**: `7,156,928,838 + 32·(oO + 1) ≤ 2^33` iff `oO + 1 ≤ 44,781,429`; at `oO = 122,371`
    the fixed part is `7,160,844,742` (about `2^-95.26`); **`ocs_q_own`**: per query `43,433,392 + 8,912,976 =
    52,346,368 ≤ 2^28`.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): both tightened bounds are below `1` at
`q = 2^64`; the kinds' bad event has a doomed entrant (`Kinds.jso_entD_fix`); the salted extraction returns nothing on
the empty log (`SaltXJ.fx_sOpenX_none`, the extraction event's mismatch side); failure fixture: the own-query route
fits at `oO = 122,371` while the tightened route does not (`ocs_fix_tIN`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Budget97
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarTightJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.ProtocolClassify
open ZK60.Exec.Block
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97 (jcQbJH_ge)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (coll_le_u126_1 xfail_le_u126_2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX sOpenX_fail_run fxToyS fx_sOpenX_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds (jso_dmal_le jsoSubF jso_entD_fix jso_u126_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. S's leaf: the salted extraction term -/

section Leaf

variable {L : ℕ} {S Col : Type} (M : SaltedMerkleEnc (QB L) Dig S Col) (absOf : QB L → Option Dig) {α β : Type}
  (A : OC (QB L) Dig α) (rootsOf : α → List Dig) (V : α → OC (QB L) Dig β)

/-- **S's extraction term at v1's constant**: at the single-query salted leaf, an opening against one of the prover's
roots that the checked salted extraction does not return has probability within `(q + 1)·(2^16 + 2^18)/2^126` for a run
of `T ≤ 2^22·(q + 1)` queries (v1's `xfail_le_u126_102` form, unchanged). -/
theorem ocs_sx_u126 (nr : ℕ) (hnr : ∀ a, (rootsOf a).length ≤ nr) (hnr100 : nr ≤ 2 ^ 100) (q T : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (hT : T ≤ 2 ^ 22 * (q + 1)) (hCm : (A.bind V).Bounded T) :
    prH (fun H => ∃ r ∈ rootsOf (A.run H), ∃ (h j : ℕ) (o : MerkleOpening Dig S Col), M.Opens H h r j o
        ∧ (∀ v ∈ M.openQs H j o, v ∈ OC.queries H (A.bind V))
        ∧ sOpenX M (cutAt absOf r (A.runLog H).2) h j r ≠ some o)
      ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  (sOpenX_fail_run M absOf A rootsOf nr hnr V T hCm).trans (xfail_le_u126_102 q T nr hq hT hnr100)

/-- **S's extraction term at its size**: within `(q + 1)·2/2^126` for a run of `T ≤ q + 2^22` queries. -/
theorem ocs_sx_t (nr : ℕ) (hnr : ∀ a, (rootsOf a).length ≤ nr) (hnr100 : nr ≤ 2 ^ 100) (q T : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (hT : T ≤ q + 2 ^ 22) (hCm : (A.bind V).Bounded T) :
    prH (fun H => ∃ r ∈ rootsOf (A.run H), ∃ (h j : ℕ) (o : MerkleOpening Dig S Col), M.Opens H h r j o
        ∧ (∀ v ∈ M.openQs H j o, v ∈ OC.queries H (A.bind V))
        ∧ sOpenX M (cutAt absOf r (A.runLog H).2) h j r ≠ some o)
      ≤ u126 q 2 :=
  (sOpenX_fail_run M absOf A rootsOf nr hnr V T hCm).trans (xfail_le_u126_2 q T nr hq hT hnr100)

end Leaf

/-! ## 2. The kinds at their size -/

/-- `2^-j = 2^k·2^-128` for `k + j = 128`. -/
theorem ocs_pow_units (k j : ℕ) (hkj : k + j = 128) :
    (2⁻¹ : ℝ≥0∞) ^ j = ((2 ^ k : ℕ) : ℝ≥0∞) * uJ := by
  unfold uJ
  rw [← hkj, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- **A kind's bound with its linear part unrounded**: for `εmax ≤ 2^-j`, `B ≤ n·2^-j` (`k + j = 128`), a chain of at
most `2^21` items and `q + 1 ≤ 2^102`, `bnd q ≤ (q·2^k + n·2^k)·2^-128 + (q + 1)·2/2^126`. -/
theorem ocs_kind_t {Lq : ℕ} {α : Type} (Kd : FirstKind Lq α) (n k j q : ℕ) (hkj : k + j = 128)
    (hq : q + 1 ≤ 2 ^ 102) (hℓ : Kd.ℓ ≤ 2 ^ 21) (hε : Kd.εmax ≤ (2⁻¹ : ℝ≥0∞) ^ j)
    (hB : Kd.B ≤ (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j) :
    Kd.bnd q ≤ ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 q 2 := by
  unfold FirstKind.bnd
  have h1 := coll_le_u126_1 q (q + Kd.ℓ + 1) hq (by omega)
  have h2 := coll_le_u126_1 q (q + Kd.ℓ + 1 + 1) hq (by omega)
  have hlin : (q : ℝ≥0∞) * Kd.εmax + Kd.B ≤ ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ := by
    calc (q : ℝ≥0∞) * Kd.εmax + Kd.B ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j + (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j :=
          add_le_add (mul_le_mul' le_rfl hε) hB
      _ = ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ := by
          rw [ocs_pow_units k j hkj]
          push_cast
          ring
  calc _ ≤ ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 q 1 + u126 q 1 := add_le_add (add_le_add hlin h1) h2
    _ = ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 q 2 := by rw [add_assoc, u126_add]

section One

variable {Lq : ℕ} {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)}

/-- **A kind's doomed-and-alive event at its size** (`Kinds.jso_dmal_u126` without the rounding). -/
theorem ocs_dmal_t (K : KindRun tr) (n k j : ℕ) (hkj : k + j = 128) (hP : K.PowForm n j) (hℓ : K.RC.ℓ ≤ 2 ^ 21)
    (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig => K.Dm K.np (A.runLog G).2 (tr G (A.run G))
        ∧ K.Al K.np (A.runLog G).2 (tr G (A.run G)))
      ≤ ((q * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 q 2 :=
  (jso_dmal_le K q A hA).trans (ocs_kind_t K.toFirstKind n k j q hkj hq hℓ hP.1 hP.2)

end One

section Three

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **`opB` at its size**: `(4q + 4)·2^-128 + (q + 1)·2/2^126`. -/
theorem ocs_opB_t (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ ((q * 2 ^ 2 + 1 * 2 ^ 2 : ℕ) : ℝ≥0∞) * uJ + u126 q 2 := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := ocs_dmal_t (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 2 126 rfl
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.2.2.1 hc.1 q hq A hA
  rwa [hc.2] at h

/-- **`M` at its size**: `(2^22·q + 3·2^22)·2^-128 + (q + 1)·2/2^126`. -/
theorem ocs_M_t (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ ((q * 2 ^ 22 + 3 * 2 ^ 22 : ℕ) : ℝ≥0∞) * uJ + u126 q 2 := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := ocs_dmal_t (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD) 3 22 106 rfl
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.1 hc.1 q hq A hA
  rwa [hc.2] at h

/-- **`opA` at its size**: `(2^18·q + 2^18)·2^-128 + (q + 1)·2/2^126`. -/
theorem ocs_opA_t (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ ((q * 2 ^ 18 + 1 * 2 ^ 18 : ℕ) : ℝ≥0∞) * uJ + u126 q 2 := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := ocs_dmal_t (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 18 110 rfl
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.2.1 hc.1 q hq A hA
  rwa [hc.2] at h

end Three

/-! ### The tightened opening bounds -/

/-- **IN-C's opening bound, tightened**: two extraction terms, `opB`, `M`, `opA`, each at its size. -/
noncomputable def ocsInT (q : ℕ) : ℝ≥0∞ :=
  u126 q 2 + (u126 q 2 + ((((q * 2 ^ 2 + 1 * 2 ^ 2 : ℕ) : ℝ≥0∞) * uJ + u126 q 2)
    + ((((q * 2 ^ 22 + 3 * 2 ^ 22 : ℕ) : ℝ≥0∞) * uJ + u126 q 2)
      + (((q * 2 ^ 18 + 1 * 2 ^ 18 : ℕ) : ℝ≥0∞) * uJ + u126 q 2))))

/-- **OUT-C's opening bound, tightened**: one extraction term, `opB`, `M`, `opA`, each at its size. -/
noncomputable def ocsOutT (q : ℕ) : ℝ≥0∞ :=
  u126 q 2 + ((((q * 2 ^ 2 + 1 * 2 ^ 2 : ℕ) : ℝ≥0∞) * uJ + u126 q 2)
    + ((((q * 2 ^ 22 + 3 * 2 ^ 22 : ℕ) : ℝ≥0∞) * uJ + u126 q 2)
      + (((q * 2 ^ 18 + 1 * 2 ^ 18 : ℕ) : ℝ≥0∞) * uJ + u126 q 2)))

/-- `(q·4,456,492 + 12,845,100)·2^-128`. -/
theorem ocsInT_units (q : ℕ) : ocsInT q = ((q * 4456492 + 12845100 : ℕ) : ℝ≥0∞) * uJ := by
  unfold ocsInT
  simp only [u126_units]
  push_cast
  ring

/-- `(q·4,456,484 + 12,845,092)·2^-128`. -/
theorem ocsOutT_units (q : ℕ) : ocsOutT q = ((q * 4456484 + 12845092 : ℕ) : ℝ≥0∞) * uJ := by
  unfold ocsOutT
  simp only [u126_units]
  push_cast
  ring

/-- Units below `2^-126·(q + 1)·c`: `(q·a + b)·2^-128 ≤ u126 q c` when `q·a + b ≤ (q + 1)·4c`. -/
theorem ocs_units_le_u126 (q a b c : ℕ) (h : q * a + b ≤ (q + 1) * (4 * c)) :
    ((q * a + b : ℕ) : ℝ≥0∞) * uJ ≤ u126 q c := by
  rw [u126_units, ← Nat.cast_mul]
  exact mul_le_mul' (Nat.cast_le.mpr h) le_rfl

theorem ocsInT_lt_one : ocsInT (2 ^ 64) < 1 := by
  rw [ocsInT_units]
  exact lt_of_le_of_lt (ocs_units_le_u126 (2 ^ 64) 4456492 12845100 3211275 (by omega))
    (jso_u126_lt_one 3211275 (by norm_num))

theorem ocsOutT_lt_one : ocsOutT (2 ^ 64) < 1 := by
  rw [ocsOutT_units]
  exact lt_of_le_of_lt (ocs_units_le_u126 (2 ^ 64) 4456484 12845092 3211273 (by omega))
    (jso_u126_lt_one 3211273 (by norm_num))

/-! ## 3. OUT-C's replay offset -/

section Off

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- **OUT-C's replay offset is at least `122,371`**: `613 + Σ_{j<26} qb j` with each installed block's replayed budget
at least `4,683` (`Budget97.jcQbJH_ge`), for every first rung. -/
theorem ocs_offO_ge (F : FirstOC L SrcC FP) :
    122371 ≤ 613 + ∑ j ∈ Finset.range blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j := by
  have h : ∑ _j ∈ Finset.range blocks, 4683
      ≤ ∑ j ∈ Finset.range blocks, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j :=
    Finset.sum_le_sum (fun j _ => jcQbJH_ge tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  have hb : blocks = 26 := rfl
  rw [hb] at h ⊢
  omega

end Off

/-! ## 4. D105's fixed part on each route -/

/-- The old fixed part without the openings' old `q = 0` charges. -/
def ocsBase : ℕ := 7131214158

/-- `totCB + 129,218,400 = ocsBase + (17,039,364 + 15,728,644)` (the old charges `jsoEpsIn 0`, `jsoEpsOut 0`). -/
theorem ocs_base : totCB 3909225842 + 129218400 = ocsBase + (17039364 + 15728644) := by
  rw [totCB_NC]; rfl

/-- **v1's (and S's) constants at OUT-C's offset**: for `oO ≥ 122,371` the fixed part is at least
`1,942,339,007,222` units (about `2^-87.18`), over `2^33`. -/
theorem ocs_fix_v1 (o : ℕ) (ho : 122371 ≤ o) :
    1942339007222 ≤ totCB 3909225842 + 129218400 + (613 * 17039364 + o * 15728644)
      ∧ ¬ (totCB 3909225842 + 129218400 + (613 * 17039364 + o * 15728644) ≤ 2 ^ 33) := by
  rw [totCB_NC]
  omega

/-- **Tightened, IN-C alone is over**: `ocsBase + (613·4,456,492 + 12,845,100) = 9,875,888,854 > 2^33`. -/
theorem ocs_fix_tIN : ocsBase + (613 * 4456492 + 12845100) = 9875888854
    ∧ ¬ (ocsBase + (613 * 4456492 + 12845100) ≤ 2 ^ 33) := by
  unfold ocsBase; omega

/-- **Tightened, at every OUT-C offset**: the fixed part with both tightened openings at their offsets is over `2^33`. -/
theorem ocs_fix_t (o : ℕ) : ¬ (ocsBase + (613 * 4456492 + 12845100) + (o * 4456484 + 12845092) ≤ 2 ^ 33) := by
  unfold ocsBase; omega

/-- **Charged on the prover's own queries**: the kinds' `B` (`12,845,060` units each opening), IN-C's collision terms at
its offset (`614·40`) and OUT-C's (`32·(oO + 1)`): within `2^33` iff `oO + 1 ≤ 44,781,429`. -/
theorem ocs_fix_own (o : ℕ) :
    ocsBase + 2 * 12845060 + 614 * 40 + 32 * (o + 1) ≤ 2 ^ 33 ↔ o + 1 ≤ 44781429 := by
  unfold ocsBase; omega

/-- At `oO = 122,371`: `7,160,844,742` units (about `2^-95.26`). -/
theorem ocs_fix_own_at : ocsBase + 2 * 12845060 + 614 * 40 + 32 * (122371 + 1) = 7160844742 := by
  unfold ocsBase; rfl

/-- **The per-query part on the own-query route**: `43,433,392 + 4,456,492 + 4,456,484 = 52,346,368 ≤ 2^28`. -/
theorem ocs_q_own : totQ + 4 + 8220 + (4456492 + 4456484) = 52346368 ∧ 52346368 ≤ 2 ^ 28 := by
  rw [totQ_eq]; norm_num

/-! ## 5. Non-vacuity -/

/-- Premises: both tightened bounds are below `1` at `q = 2^64`. Honest: a doomed entrant exists (the kinds' bad event,
`Kinds.jso_entD_fix`); at the empty log the salted extraction returns nothing (the extraction event's mismatch side,
`SaltXJ.fx_sOpenX_none`); the own-query route fits at `oO = 122,371`. Failure control: the tightened route does not
fit (`ocs_fix_tIN`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ocsInT (2 ^ 64) < 1 ∧ ocsOutT (2 ^ 64) < 1
  honestAccepts _ := (∀ W : UInt64 → ℕ, EntD W jsoSubF [])
    ∧ sOpenX fxToyS ([] : List ((ℕ × ℕ × ℕ) × ℕ)) 1 0 9 = none
    ∧ ocsBase + 2 * 12845060 + 614 * 40 + 32 * (122371 + 1) ≤ 2 ^ 33
    ∧ ¬ (ocsBase + (613 * 4456492 + 12845100) ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨ocsInT_lt_one, ocsOutT_lt_one⟩, jso_entD_fix, fx_sOpenX_none,
    (ocs_fix_own 122371).mpr (by norm_num), ocs_fix_tIN.2⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ
