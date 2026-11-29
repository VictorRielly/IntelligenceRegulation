/-
The verifier's weight fold, from `fold_with_mode` to the public tables the Lean verifier model reads.

`ExecWeightFoldTab.lean` proves that `fold_with_mode` on the verifier's path (`wtFoldWithMode`) returns `foldTab` of the
natural weight of the stored arrays (`wtWCols` on `Axis::Columns`, `wtWRows` on `Axis::Rows`). The Lean verifier model
reads instead `pubsR13 c Pb Lay B rest s hist dr 0`, the fold of a record `B : W16Pub` through index maps
(`BlockR13HostPub.lean`). This file joins the two, slot by slot (namespace `ZK60.Exec.Block.Join.R13H.Pub`):

* `wp_pubs5` … `wp_pubs13`: table `0` of the seven matmul slots of `pubsR13`;
* the feed-forward slots (`Axis::Columns`; the call site `argument.rs` lines 3373–3390): `wp_fold12` (`wu_t`,
  `d_pad × f_pad`, draws from `0`), `wp_fold11` (`wg_t`, `d_pad × f_pad`, draws after `lt`), `wp_fold13` (`wd_t`,
  `f_pad × d_pad`, draws after `lt`), for every configuration and record whose field IS the natural weight of the
  stored arrays;
* the attention slots (`Axis::Rows`; `argument.rs` lines 3230–3249): `wp_fold5` (`wq`, `q_pad × d_pad`), `wp_fold6`,
  `wp_fold7` (`wk`, `wv`, `kvw × d_pad`, `kvw` taken as `2 ^ (lkv + ldh)`), `wp_fold10` (`wo`, `d_pad × q_pad`), the
  hypothesis on the record read through the slot's index map (`splitHQ`, `splitGD`);
* `wp_foldIw*`: the same with the machine's wrapping folds;
* at the installed profile's configuration `c0` and record `shdP_w16Pub Ly Pb`: stored arrays defined from `Pb`
  (`wpMatG` … `wpCoefO`: row-major, zero in the padding, the query and key/value rows in the order `wpQC`, `wpKC`), and
  `wp_shd_fold5` … `wp_shd_fold13` (and `wp_shdU1_fold11` … `13` through `pubsU1`) with no hypothesis on the record;
  their only hypothesis is `Pb.Valid` (`BlockPublic.Valid`: weights `|w| ≤ 127`, multipliers `≤ 2 ^ 14`).

No hypothesis on the draws: `drSeg` always has the requested length.

What this file does NOT show:
* that the arrays the Rust loader actually holds are the arrays defined here from `Pb`: the zero padding of `wg_t`,
  `wu_t`, `wd_t`, `wo`, `wq`, `wk`, `wv` to the padded widths; the multiplier vectors of `accuracy_fold.rs` lines
  16–36 (including the gate's, which comes from another field of the code's accuracy data, `folds().gate`, not from
  the multipliers record); and the head-slot placement (`head_slot(h)` in `coefficients`, and the row order of the
  stored `wq`, `wo`, `wk`, `wv`) as the row order `wpQC`, `wpKC` (head or group `q / 128`, flip bit bit `6`, index in
  the half `q % 64`);
* that `kvw = kv_heads · head_dim` is `2 ^ 10` at the profile (the model takes the row count as a power of two);
* that the code runs the multiplier path at all: its `Legacy` stack folds without multipliers (`fold_rows_i8`,
  `fold_cols_i8` directly); that the installed profiles do not use it is a profile fact outside this file.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecWeightFoldTab
import ZK60Formal.BlockR13HostPub
import ZK60Formal.RunShieldBlkInst
import ZK60Formal.BlockW16U1TabBase

set_option autoImplicit false

namespace ZK60.Exec.Block.Join.R13H.Pub

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.Join
open ZK60.Exec.Block.Join.R13H
open ZK60.Exec.Block.Join.W16 (foldTab drSeg drSeg_length)
open ZK60.Exec.Block.DefW16 (W16Cfg)
open ZK60.Circuit (gP GF)
open ZK60.Layout

section Slots

variable (c : W16Cfg) {S : ZK60.Block.BlockShape} (Pb : ZK60.Block.BlockPublic S)
  (Lay : W16Layout S (CtR c) (CwR c) (CgR c) (CjR c) (CdR c) (CfR c)) (B : W16Pub S Pb Lay)
  (rest : PubTabs) (hist : Hist) (dr : List Fp2)

/-! ## 1. The seven matmul slots of `pubsR13`, one lemma each -/

theorem wp_pubs5 : pubsR13 c Pb Lay B rest 5 hist dr 0
    = foldTab c.sh.ld (nH c + c.sh.ldh) (fun w y => B.Wq w (splitHQ c y)) (drSeg dr c.sh.lt (nH c + c.sh.ldh)) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((5:ℕ) = 0 ∨ (5:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((5:ℕ) = 4) by decide),
    wf_if_pos (show (5:ℕ) = 5 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs6 : pubsR13 c Pb Lay B rest 6 hist dr 0
    = foldTab c.sh.ld (c.sh.lkv + c.sh.ldh) (fun w y => B.Wk w (splitGD c y)) (drSeg dr 0 (c.sh.lkv + c.sh.ldh)) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((6:ℕ) = 0 ∨ (6:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((6:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((6:ℕ) = 5) by decide),
    wf_if_pos (show (6:ℕ) = 6 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs7 : pubsR13 c Pb Lay B rest 7 hist dr 0
    = foldTab c.sh.ld (c.sh.lkv + c.sh.ldh) (fun w y => B.Wv w (splitGD c y)) (drSeg dr 0 (c.sh.lkv + c.sh.ldh)) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((7:ℕ) = 0 ∨ (7:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((7:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((7:ℕ) = 5) by decide),
    wf_if_neg (show ¬ ((7:ℕ) = 6) by decide),
    wf_if_pos (show (7:ℕ) = 7 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs10 : pubsR13 c Pb Lay B rest 10 hist dr 0
    = foldTab (nH c + c.sh.ldh) c.sh.ld (fun q y => B.Wo (splitHQ c q) y) (drSeg dr c.sh.lt c.sh.ld) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((10:ℕ) = 0 ∨ (10:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((10:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((10:ℕ) = 5) by decide),
    wf_if_neg (show ¬ ((10:ℕ) = 6) by decide),
    wf_if_neg (show ¬ ((10:ℕ) = 7) by decide),
    wf_if_pos (show (10:ℕ) = 10 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs11 : pubsR13 c Pb Lay B rest 11 hist dr 0
    = foldTab c.sh.ld c.sh.lf (fun w y => B.Wg w y) (drSeg dr c.sh.lt c.sh.lf) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((11:ℕ) = 0 ∨ (11:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((11:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((11:ℕ) = 5) by decide),
    wf_if_neg (show ¬ ((11:ℕ) = 6) by decide),
    wf_if_neg (show ¬ ((11:ℕ) = 7) by decide),
    wf_if_neg (show ¬ ((11:ℕ) = 10) by decide),
    wf_if_pos (show (11:ℕ) = 11 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs12 : pubsR13 c Pb Lay B rest 12 hist dr 0
    = foldTab c.sh.ld c.sh.lf (fun w y => B.Wu w y) (drSeg dr 0 c.sh.lf) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((12:ℕ) = 0 ∨ (12:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 5) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 6) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 7) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 10) by decide),
    wf_if_neg (show ¬ ((12:ℕ) = 11) by decide),
    wf_if_pos (show (12:ℕ) = 12 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

theorem wp_pubs13 : pubsR13 c Pb Lay B rest 13 hist dr 0
    = foldTab c.sh.lf c.sh.ld (fun f y => B.Wd f y) (drSeg dr c.sh.lt c.sh.ld) := by
  unfold pubsR13
  rw [wf_if_neg (show ¬ ((13:ℕ) = 0 ∨ (13:ℕ) = 1) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 4) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 5) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 6) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 7) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 10) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 11) by decide),
    wf_if_neg (show ¬ ((13:ℕ) = 12) by decide),
    wf_if_pos (show (13:ℕ) = 13 from rfl),
    wf_if_pos (show (0:ℕ) = 0 from rfl)]

/-! ## 2. The feed-forward slots: `Axis::Columns` -/

variable (on : Bool) (mat : List ℤ) (coef : List ℕ)

/-- **`SC_UMM`** (`wu_t`, `d_pad × f_pad`, `Axis::Columns`, draws from `0`): when the record's weight IS the natural
weight `wtWCols` of the stored arrays, `fold_with_mode` returns the verifier model's table `0` of slot `12`, for both
settings of the switch. -/
theorem wp_fold12 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ c.sh.lf) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.lf) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wu w y = wtWCols c.sh.ld c.sh.lf mat coef w y) :
    wtFoldWithMode wtAxis.columns on mat (2 ^ c.sh.ld) (2 ^ c.sh.lf) coef (eqTableMsb (drSeg dr 0 c.sh.lf))
      = .ok (pubsR13 c Pb Lay B rest 12 hist dr 0) := by
  have hf : (fun w y => B.Wu w y) = wtWCols c.sh.ld c.sh.lf mat coef := funext fun w => funext fun y => hB w y
  rw [wp_pubs12, hf]
  exact wt_foldWithMode_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_UMM` on the machine's wrapping folds. -/
theorem wp_foldIw12 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ c.sh.lf) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.lf) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wu w y = wtWCols c.sh.ld c.sh.lf mat coef w y) :
    wtFoldWithModeIw wtAxis.columns on mat (2 ^ c.sh.ld) (2 ^ c.sh.lf) coef (eqTableMsb (drSeg dr 0 c.sh.lf))
      = .ok (pubsR13 c Pb Lay B rest 12 hist dr 0) := by
  have hf : (fun w y => B.Wu w y) = wtWCols c.sh.ld c.sh.lf mat coef := funext fun w => funext fun y => hB w y
  rw [wp_pubs12, hf]
  exact wt_foldWithModeIw_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- **`SC_GMM`** (`wg_t`, `d_pad × f_pad`, `Axis::Columns`, draws after `lt`): when the record's weight IS the natural
weight `wtWCols` of the stored arrays, `fold_with_mode` returns the verifier model's table `0` of slot `11`, for both
settings of the switch. -/
theorem wp_fold11 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ c.sh.lf) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.lf) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wg w y = wtWCols c.sh.ld c.sh.lf mat coef w y) :
    wtFoldWithMode wtAxis.columns on mat (2 ^ c.sh.ld) (2 ^ c.sh.lf) coef (eqTableMsb (drSeg dr c.sh.lt c.sh.lf))
      = .ok (pubsR13 c Pb Lay B rest 11 hist dr 0) := by
  have hf : (fun w y => B.Wg w y) = wtWCols c.sh.ld c.sh.lf mat coef := funext fun w => funext fun y => hB w y
  rw [wp_pubs11, hf]
  exact wt_foldWithMode_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_GMM` on the machine's wrapping folds. -/
theorem wp_foldIw11 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ c.sh.lf) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.lf) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wg w y = wtWCols c.sh.ld c.sh.lf mat coef w y) :
    wtFoldWithModeIw wtAxis.columns on mat (2 ^ c.sh.ld) (2 ^ c.sh.lf) coef (eqTableMsb (drSeg dr c.sh.lt c.sh.lf))
      = .ok (pubsR13 c Pb Lay B rest 11 hist dr 0) := by
  have hf : (fun w y => B.Wg w y) = wtWCols c.sh.ld c.sh.lf mat coef := funext fun w => funext fun y => hB w y
  rw [wp_pubs11, hf]
  exact wt_foldWithModeIw_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- **`SC_DMM`** (`wd_t`, `f_pad × d_pad`, `Axis::Columns`, draws after `lt`): when the record's weight IS the natural
weight `wtWCols` of the stored arrays, `fold_with_mode` returns the verifier model's table `0` of slot `13`, for both
settings of the switch. -/
theorem wp_fold13 (hmat : mat.length = 2 ^ c.sh.lf * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.ld) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ f y, B.Wd f y = wtWCols c.sh.lf c.sh.ld mat coef f y) :
    wtFoldWithMode wtAxis.columns on mat (2 ^ c.sh.lf) (2 ^ c.sh.ld) coef (eqTableMsb (drSeg dr c.sh.lt c.sh.ld))
      = .ok (pubsR13 c Pb Lay B rest 13 hist dr 0) := by
  have hf : (fun f y => B.Wd f y) = wtWCols c.sh.lf c.sh.ld mat coef := funext fun f => funext fun y => hB f y
  rw [wp_pubs13, hf]
  exact wt_foldWithMode_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_DMM` on the machine's wrapping folds. -/
theorem wp_foldIw13 (hmat : mat.length = 2 ^ c.sh.lf * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.ld) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ f y, B.Wd f y = wtWCols c.sh.lf c.sh.ld mat coef f y) :
    wtFoldWithModeIw wtAxis.columns on mat (2 ^ c.sh.lf) (2 ^ c.sh.ld) coef (eqTableMsb (drSeg dr c.sh.lt c.sh.ld))
      = .ok (pubsR13 c Pb Lay B rest 13 hist dr 0) := by
  have hf : (fun f y => B.Wd f y) = wtWCols c.sh.lf c.sh.ld mat coef := funext fun f => funext fun y => hB f y
  rw [wp_pubs13, hf]
  exact wt_foldWithModeIw_columns on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-! ## 3. The attention slots: `Axis::Rows` -/

/-- **`SC_QMM`** (`wq`, `q_pad × d_pad`, `Axis::Rows`, draws after `lt`): when the record's weight, read through the
slot's index map, IS the natural weight `wtWRows (nH c + c.sh.ldh) c.sh.ld` of the stored arrays (`wtWRows a b mat coef
x y` reads the row-major entry at row `y` (`a` bits, summed) and column `x` (`b` bits, the output), times the multiplier
of row `y`), `fold_with_mode` returns the verifier model's table `0` of slot `5`, for both settings of the switch. -/
theorem wp_fold5 (hmat : mat.length = 2 ^ (nH c + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (nH c + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wq w (splitHQ c y) = wtWRows (nH c + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithMode wtAxis.rows on mat (2 ^ (nH c + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr c.sh.lt (nH c + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 5 hist dr 0) := by
  have hf : (fun w y => B.Wq w (splitHQ c y)) = wtWRows (nH c + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs5, hf]
  exact wt_foldWithMode_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_QMM` on the machine's wrapping folds. -/
theorem wp_foldIw5 (hmat : mat.length = 2 ^ (nH c + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (nH c + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wq w (splitHQ c y) = wtWRows (nH c + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithModeIw wtAxis.rows on mat (2 ^ (nH c + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr c.sh.lt (nH c + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 5 hist dr 0) := by
  have hf : (fun w y => B.Wq w (splitHQ c y)) = wtWRows (nH c + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs5, hf]
  exact wt_foldWithModeIw_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- **`SC_KMM`** (`wk`, `kvw × d_pad`, `Axis::Rows`, draws from `0`): when the record's weight, read through the slot's
index map, IS the natural weight `wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld` of the stored arrays (`wtWRows a b mat coef x
y` reads the row-major entry at row `y` (`a` bits, summed) and column `x` (`b` bits, the output), times the multiplier
of row `y`), `fold_with_mode` returns the verifier model's table `0` of slot `6`, for both settings of the switch. -/
theorem wp_fold6 (hmat : mat.length = 2 ^ (c.sh.lkv + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (c.sh.lkv + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wk w (splitGD c y) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithMode wtAxis.rows on mat (2 ^ (c.sh.lkv + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr 0 (c.sh.lkv + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 6 hist dr 0) := by
  have hf : (fun w y => B.Wk w (splitGD c y)) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs6, hf]
  exact wt_foldWithMode_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_KMM` on the machine's wrapping folds. -/
theorem wp_foldIw6 (hmat : mat.length = 2 ^ (c.sh.lkv + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (c.sh.lkv + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wk w (splitGD c y) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithModeIw wtAxis.rows on mat (2 ^ (c.sh.lkv + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr 0 (c.sh.lkv + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 6 hist dr 0) := by
  have hf : (fun w y => B.Wk w (splitGD c y)) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs6, hf]
  exact wt_foldWithModeIw_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- **`SC_VMM`** (`wv`, `kvw × d_pad`, `Axis::Rows`, draws from `0`): when the record's weight, read through the slot's
index map, IS the natural weight `wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld` of the stored arrays (`wtWRows a b mat coef x
y` reads the row-major entry at row `y` (`a` bits, summed) and column `x` (`b` bits, the output), times the multiplier
of row `y`), `fold_with_mode` returns the verifier model's table `0` of slot `7`, for both settings of the switch. -/
theorem wp_fold7 (hmat : mat.length = 2 ^ (c.sh.lkv + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (c.sh.lkv + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wv w (splitGD c y) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithMode wtAxis.rows on mat (2 ^ (c.sh.lkv + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr 0 (c.sh.lkv + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 7 hist dr 0) := by
  have hf : (fun w y => B.Wv w (splitGD c y)) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs7, hf]
  exact wt_foldWithMode_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_VMM` on the machine's wrapping folds. -/
theorem wp_foldIw7 (hmat : mat.length = 2 ^ (c.sh.lkv + c.sh.ldh) * 2 ^ c.sh.ld) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ (c.sh.lkv + c.sh.ldh)) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ w y, B.Wv w (splitGD c y) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef w y) :
    wtFoldWithModeIw wtAxis.rows on mat (2 ^ (c.sh.lkv + c.sh.ldh)) (2 ^ c.sh.ld) coef
      (eqTableMsb (drSeg dr 0 (c.sh.lkv + c.sh.ldh)))
      = .ok (pubsR13 c Pb Lay B rest 7 hist dr 0) := by
  have hf : (fun w y => B.Wv w (splitGD c y)) = wtWRows (c.sh.lkv + c.sh.ldh) c.sh.ld mat coef :=
    funext fun w => funext fun y => hB w y
  rw [wp_pubs7, hf]
  exact wt_foldWithModeIw_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- **`SC_WO`** (`wo`, `d_pad × q_pad`, `Axis::Rows`, draws after `lt`): when the record's weight, read through the
slot's index map, IS the natural weight `wtWRows c.sh.ld (nH c + c.sh.ldh)` of the stored arrays (`wtWRows a b mat coef
x y` reads the row-major entry at row `y` (`a` bits, summed) and column `x` (`b` bits, the output), times the multiplier
of row `y`), `fold_with_mode` returns the verifier model's table `0` of slot `10`, for both settings of the switch. -/
theorem wp_fold10 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ (nH c + c.sh.ldh)) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.ld) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ q y, B.Wo (splitHQ c q) y = wtWRows c.sh.ld (nH c + c.sh.ldh) mat coef q y) :
    wtFoldWithMode wtAxis.rows on mat (2 ^ c.sh.ld) (2 ^ (nH c + c.sh.ldh)) coef (eqTableMsb (drSeg dr c.sh.lt c.sh.ld))
      = .ok (pubsR13 c Pb Lay B rest 10 hist dr 0) := by
  have hf : (fun q y => B.Wo (splitHQ c q) y) = wtWRows c.sh.ld (nH c + c.sh.ldh) mat coef :=
    funext fun q => funext fun y => hB q y
  rw [wp_pubs10, hf]
  exact wt_foldWithMode_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

/-- `SC_WO` on the machine's wrapping folds. -/
theorem wp_foldIw10 (hmat : mat.length = 2 ^ c.sh.ld * 2 ^ (nH c + c.sh.ldh)) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127)
    (hcl : coef.length = 2 ^ c.sh.ld) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hB : ∀ q y, B.Wo (splitHQ c q) y = wtWRows c.sh.ld (nH c + c.sh.ldh) mat coef q y) :
    wtFoldWithModeIw wtAxis.rows on mat (2 ^ c.sh.ld) (2 ^ (nH c + c.sh.ldh)) coef
      (eqTableMsb (drSeg dr c.sh.lt c.sh.ld))
      = .ok (pubsR13 c Pb Lay B rest 10 hist dr 0) := by
  have hf : (fun q y => B.Wo (splitHQ c q) y) = wtWRows c.sh.ld (nH c + c.sh.ldh) mat coef :=
    funext fun q => funext fun y => hB q y
  rw [wp_pubs10, hf]
  exact wt_foldWithModeIw_rows on _ _ mat coef _ hmat hv hcl hcb (drSeg_length _ _ _)

end Slots

/-! ## 4. Padded stored arrays, generic in the exponents -/

section Pad

/-- A row-major `2 ^ a × 2 ^ b` matrix whose entry `(i, j)` is `M i j` (position `i · 2 ^ b + j`). -/
def wpPadMat (a b : ℕ) (M : ℕ → ℕ → ℤ) : List ℤ :=
  (List.range (2 ^ a * 2 ^ b)).map fun k => M (k / 2 ^ b) (k % 2 ^ b)

/-- A vector of `2 ^ b` multipliers whose entry `j` is `m j`. -/
def wpPadVec (b : ℕ) (m : ℕ → ℕ) : List ℕ := (List.range (2 ^ b)).map m

theorem wp_padMat_length (a b : ℕ) (M : ℕ → ℕ → ℤ) : (wpPadMat a b M).length = 2 ^ a * 2 ^ b := by
  rw [wpPadMat, List.length_map, List.length_range]

theorem wp_padVec_length (b : ℕ) (m : ℕ → ℕ) : (wpPadVec b m).length = 2 ^ b := by
  rw [wpPadVec, List.length_map, List.length_range]

theorem wp_padMat_getD (a b : ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) (hi : i < 2 ^ a) (hj : j < 2 ^ b) :
    (wpPadMat a b M).getD (i * 2 ^ b + j) 0 = M i j := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hk : i * 2 ^ b + j < (List.range (2 ^ a * 2 ^ b)).length := by
    rw [List.length_range]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
  have hdiv : (i * 2 ^ b + j) / 2 ^ b = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * 2 ^ b + j) % 2 ^ b = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [wt_getD_lt _ _ _ (by rw [wpPadMat, List.length_map]; exact hk)]
  simp only [wpPadMat, List.getElem_map, List.getElem_range]
  rw [hdiv, hmod]

theorem wp_padVec_getD (b : ℕ) (m : ℕ → ℕ) (j : ℕ) (hj : j < 2 ^ b) : (wpPadVec b m).getD j 0 = m j := by
  rw [wt_getD_lt _ _ _ (by rw [wp_padVec_length]; exact hj)]
  simp only [wpPadVec, List.getElem_map, List.getElem_range]

theorem wp_padMat_range (a b : ℕ) (M : ℕ → ℕ → ℤ) (hM : ∀ i j, -127 ≤ M i j ∧ M i j ≤ 127) :
    ∀ v ∈ wpPadMat a b M, -127 ≤ v ∧ v ≤ 127 := by
  intro v hv
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
  exact hM _ _

theorem wp_padVec_range (b : ℕ) (m : ℕ → ℕ) (hm : ∀ j, m j ≤ 2 ^ 14) : ∀ x ∈ wpPadVec b m, x ≤ 2 ^ 14 := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  exact hm _

/-- The column-axis weight of padded arrays: entry `(x, y)` times the multiplier of column `y`. -/
theorem wp_wCols_pad (a b : ℕ) (M : ℕ → ℕ → ℤ) (m : ℕ → ℕ) (x : Fin a → Bool) (y : Fin b → Bool) :
    wtWCols a b (wpPadMat a b M) (wpPadVec b m) x y
      = ((M (msbIndex a x) (msbIndex b y) * (m (msbIndex b y) : ℤ) : ℤ) : GF) := by
  unfold wtWCols
  rw [wp_padMat_getD a b M _ _ (msbIndex_lt a x) (msbIndex_lt b y), wp_padVec_getD b m _ (msbIndex_lt b y)]

/-- The row-axis weight of padded arrays: entry `(y, x)` times the multiplier of row `y`. -/
theorem wp_wRows_pad (a b : ℕ) (M : ℕ → ℕ → ℤ) (m : ℕ → ℕ) (x : Fin b → Bool) (y : Fin a → Bool) :
    wtWRows a b (wpPadMat a b M) (wpPadVec a m) x y
      = ((M (msbIndex a y) (msbIndex b x) * (m (msbIndex a y) : ℤ) : ℤ) : GF) := by
  unfold wtWRows
  rw [wp_padMat_getD a b M _ _ (msbIndex_lt a y) (msbIndex_lt b x), wp_padVec_getD a m _ (msbIndex_lt a y)]

end Pad


/-! ## 5. The index of a concatenated cube point -/

section Split

/-- `msbIndex` of a point whose first `hi` variables are the high part: `high · 2 ^ lc + low` (re-proved here; the
same statement as `msbIndex_split` of `HonestShieldStageInTables.lean`). -/
theorem wp_msbIndex_split (hi lc : ℕ) (c : Fin (hi + lc) → Bool) :
    msbIndex (hi + lc) c
      = msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ lc
        + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩) := by
  have hlt1 := msbIndex_lt hi (fun a => c ⟨a.val, by omega⟩)
  have hlt2 := msbIndex_lt lc (fun a => c ⟨hi + a.val, by omega⟩)
  have hsumLt : msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ lc
      + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩) < 2 ^ (hi + lc) := by
    rw [pow_add]
    nlinarith [Nat.two_pow_pos lc]
  have hbits : msbBits (hi + lc)
      (msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ lc
        + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩)) = c := by
    funext i
    unfold msbBits
    by_cases hlt : i.val < hi
    · have hexp : hi + lc - 1 - i.val = lc + (hi - 1 - i.val) := by omega
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : (msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ lc
          + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩)) / 2 ^ lc
          = msbIndex hi (fun a => c ⟨a.val, by omega⟩) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos lc),
          Nat.div_eq_of_lt hlt2, Nat.zero_add]
      rw [hdiv]
      exact congrFun (msbBits_msbIndex hi (fun a => c ⟨a.val, by omega⟩)) ⟨i.val, hlt⟩
    · have hexp : hi + lc - 1 - i.val = lc - 1 - (i.val - hi) := by omega
      rw [hexp]
      have hdiv2 : 2 ^ lc = 2 ^ (lc - 1 - (i.val - hi)) * 2 ^ (i.val - hi + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq : (msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ lc
          + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩)) / 2 ^ (lc - 1 - (i.val - hi))
          = msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ (i.val - hi + 1)
            + msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩) / 2 ^ (lc - 1 - (i.val - hi)) := by
        rw [hdiv2, mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos _)]
      rw [hq]
      have heven : (msbIndex hi (fun a => c ⟨a.val, by omega⟩) * 2 ^ (i.val - hi + 1)) % 2 = 0 := by
        rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
      rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      have hiLt : i.val < hi + lc := i.isLt
      have hres := congrFun (msbBits_msbIndex lc (fun a => c ⟨hi + a.val, by omega⟩)) ⟨i.val - hi, by omega⟩
      have hidx : (⟨hi + (i.val - hi), by omega⟩ : Fin (hi + lc)) = i := Fin.ext (by dsimp only; omega)
      simpa [msbBits, hidx] using hres
  have hfinal := congrArg (msbIndex (hi + lc)) hbits
  rw [msbIndex_msbBits (hi + lc) _ hsumLt] at hfinal
  exact hfinal.symm

/-- The same with `Fin.castAdd` and `Fin.natAdd`. -/
theorem wp_split (m n : ℕ) (y : Fin (m + n) → Bool) :
    msbIndex (m + n) y
      = msbIndex m (fun i => y (Fin.castAdd n i)) * 2 ^ n + msbIndex n (fun i => y (Fin.natAdd m i)) :=
  wp_msbIndex_split m n y

/-- **A head slot's index**: `((g · 2 ^ (lh - lkv)) + j) · 2 ^ ldh + d` for the parts `splitHQ` cuts. -/
theorem wp_splitHQ_index (c : W16Cfg) (y : Fin (nH c + c.sh.ldh) → Bool) :
    msbIndex (nH c + c.sh.ldh) y
      = (msbIndex c.sh.lkv (splitHQ c y).1.1 * 2 ^ (c.sh.lh - c.sh.lkv)
          + msbIndex (c.sh.lh - c.sh.lkv) (splitHQ c y).1.2) * 2 ^ c.sh.ldh + msbIndex c.sh.ldh (splitHQ c y).2 := by
  rw [wp_split (nH c) c.sh.ldh y, wp_split c.sh.lkv (c.sh.lh - c.sh.lkv) (fun i => y (Fin.castAdd c.sh.ldh i))]
  rfl

/-- **A group-and-dimension index**: `g · 2 ^ ldh + d` for the parts `splitGD` cuts. -/
theorem wp_splitGD_index (c : W16Cfg) (y : Fin (c.sh.lkv + c.sh.ldh) → Bool) :
    msbIndex (c.sh.lkv + c.sh.ldh) y
      = msbIndex c.sh.lkv (splitGD c y).1 * 2 ^ c.sh.ldh + msbIndex c.sh.ldh (splitGD c y).2 :=
  wp_split c.sh.lkv c.sh.ldh y

/-- The top bit of a `7`-bit head dimension is bit `6` of its index. -/
theorem wp_hd_top (D : Fin 7 → Bool) : D ⟨0, by norm_num⟩ = decide (msbIndex 7 D / 64 % 2 = 1) := by
  have h := congrFun (msbBits_msbIndex 7 D) ⟨0, by norm_num⟩
  unfold msbBits at h
  exact h.symm

/-- The other `6` bits of a head dimension are its index modulo `64`. -/
theorem wp_hd_tail (D : Fin 7 → Bool) :
    msbIndex 7 D % 64 = msbIndex 6 (fun j : Fin 6 => D ⟨j.val + 1, by omega⟩) := by
  have h := wp_split 1 6 D
  have e : (fun i : Fin 6 => D (Fin.natAdd 1 i)) = (fun j : Fin 6 => D ⟨j.val + 1, by omega⟩) :=
    funext fun j => congrArg D (Fin.ext (Nat.add_comm 1 j.val))
  rw [e, show (2 : ℕ) ^ 6 = 64 from rfl] at h
  have hl : msbIndex 6 (fun j : Fin 6 => D ⟨j.val + 1, by omega⟩) < 64 := msbIndex_lt 6 _
  rw [show msbIndex 7 D = msbIndex (1 + 6) D from rfl, h]
  omega

end Split

/-! ## 6. The installed profile's record `shdP_w16Pub`: the feed-forward slots -/

section Shield

open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.Exec.Block.Join.W16U1 (c0)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1 restU1)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

variable (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly))

/-- `wg_t`'s stored entry `(i, f)` (row `i < 2 ^ 12` of the model axis, column `f < 2 ^ 14` of the hidden axis): the
public weight inside `3072 × 9216`, zero in the padding. -/
def wpWgE (i f : ℕ) : ℤ := if hi : i < 3072 then (if hf : f < 9216 then Pb.wg ⟨i, hi⟩ ⟨f, hf⟩ else 0) else 0

/-- `wu_t`'s stored entry `(i, f)`, as `wpWgE`. -/
def wpWuE (i f : ℕ) : ℤ := if hi : i < 3072 then (if hf : f < 9216 then Pb.wu ⟨i, hi⟩ ⟨f, hf⟩ else 0) else 0

/-- `wd_t`'s stored entry `(f, j)` (row `f < 2 ^ 14` of the hidden axis, column `j < 2 ^ 12` of the model axis). -/
def wpWdE (f j : ℕ) : ℤ := if hf : f < 9216 then (if hj : j < 3072 then Pb.wd ⟨f, hf⟩ ⟨j, hj⟩ else 0) else 0

/-- The gate's multipliers, one per hidden column, zero in the padding. -/
def wpMgE (f : ℕ) : ℕ := if hf : f < 9216 then Pb.mg ⟨f, hf⟩ else 0

/-- The up matrix's multipliers, one per hidden column, zero in the padding. -/
def wpMuE (f : ℕ) : ℕ := if hf : f < 9216 then Pb.mu ⟨f, hf⟩ else 0

/-- The down matrix's multipliers, one per model column, zero in the padding. -/
def wpMdE (j : ℕ) : ℕ := if hj : j < 3072 then Pb.md ⟨j, hj⟩ else 0

/-- The stored `wg_t`: `2 ^ 12` rows by `2 ^ 14` columns, row-major. -/
def wpMatG : List ℤ := wpPadMat 12 14 (wpWgE Ly Pb)
/-- The stored `wu_t`: `2 ^ 12` rows by `2 ^ 14` columns, row-major. -/
def wpMatU : List ℤ := wpPadMat 12 14 (wpWuE Ly Pb)
/-- The stored `wd_t`: `2 ^ 14` rows by `2 ^ 12` columns, row-major. -/
def wpMatD : List ℤ := wpPadMat 14 12 (wpWdE Ly Pb)
/-- The gate's `2 ^ 14` multipliers. -/
def wpCoefG : List ℕ := wpPadVec 14 (wpMgE Ly Pb)
/-- The up matrix's `2 ^ 14` multipliers. -/
def wpCoefU : List ℕ := wpPadVec 14 (wpMuE Ly Pb)
/-- The down matrix's `2 ^ 12` multipliers. -/
def wpCoefD : List ℕ := wpPadVec 12 (wpMdE Ly Pb)

theorem wp_abs127 {v : ℤ} (h : |v| ≤ 127) : -127 ≤ v ∧ v ≤ 127 := abs_le.mp h

theorem wp_wgE_range (hPb : Pb.Valid) (i f : ℕ) : -127 ≤ wpWgE Ly Pb i f ∧ wpWgE Ly Pb i f ≤ 127 := by
  unfold wpWgE
  split_ifs
  · exact wp_abs127 (hPb.wg _ _)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_wuE_range (hPb : Pb.Valid) (i f : ℕ) : -127 ≤ wpWuE Ly Pb i f ∧ wpWuE Ly Pb i f ≤ 127 := by
  unfold wpWuE
  split_ifs
  · exact wp_abs127 (hPb.wu _ _)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_wdE_range (hPb : Pb.Valid) (f j : ℕ) : -127 ≤ wpWdE Ly Pb f j ∧ wpWdE Ly Pb f j ≤ 127 := by
  unfold wpWdE
  split_ifs
  · exact wp_abs127 (hPb.wd _ _)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_mgE_le (hPb : Pb.Valid) (f : ℕ) : wpMgE Ly Pb f ≤ 2 ^ 14 := by
  unfold wpMgE
  split_ifs
  · exact hPb.mg _
  · exact Nat.zero_le _

theorem wp_muE_le (hPb : Pb.Valid) (f : ℕ) : wpMuE Ly Pb f ≤ 2 ^ 14 := by
  unfold wpMuE
  split_ifs
  · exact hPb.mu _
  · exact Nat.zero_le _

theorem wp_mdE_le (hPb : Pb.Valid) (j : ℕ) : wpMdE Ly Pb j ≤ 2 ^ 14 := by
  unfold wpMdE
  split_ifs
  · exact hPb.md _
  · exact Nat.zero_le _

/-- **`shdP_w16Pub`'s gate weight IS the natural weight of `wpMatG`, `wpCoefG`.** -/
theorem wp_shd_Wg (w : Fin 12 → Bool) (y : Fin 14 → Bool) :
    (shdP_w16Pub Ly Pb).Wg w y = wtWCols 12 14 (wpMatG Ly Pb) (wpCoefG Ly Pb) w y := by
  rw [wpMatG, wpCoefG, wp_wCols_pad]
  dsimp only [shdP_w16Pub]
  show (if hw : msbIndex 12 w < 3072 then
      (if hf : msbIndex 14 y < 9216 then
        ((Pb.wg ⟨msbIndex 12 w, hw⟩ ⟨msbIndex 14 y, hf⟩ * (Pb.mg ⟨msbIndex 14 y, hf⟩ : ℤ) : ℤ) : GF) else 0)
      else 0) = _
  unfold wpWgE wpMgE
  split_ifs <;> simp

/-- **`shdP_w16Pub`'s up weight IS the natural weight of `wpMatU`, `wpCoefU`.** -/
theorem wp_shd_Wu (w : Fin 12 → Bool) (y : Fin 14 → Bool) :
    (shdP_w16Pub Ly Pb).Wu w y = wtWCols 12 14 (wpMatU Ly Pb) (wpCoefU Ly Pb) w y := by
  rw [wpMatU, wpCoefU, wp_wCols_pad]
  dsimp only [shdP_w16Pub]
  show (if hw : msbIndex 12 w < 3072 then
      (if hf : msbIndex 14 y < 9216 then
        ((Pb.wu ⟨msbIndex 12 w, hw⟩ ⟨msbIndex 14 y, hf⟩ * (Pb.mu ⟨msbIndex 14 y, hf⟩ : ℤ) : ℤ) : GF) else 0)
      else 0) = _
  unfold wpWuE wpMuE
  split_ifs <;> simp

/-- **`shdP_w16Pub`'s down weight IS the natural weight of `wpMatD`, `wpCoefD`.** -/
theorem wp_shd_Wd (f : Fin 14 → Bool) (y : Fin 12 → Bool) :
    (shdP_w16Pub Ly Pb).Wd f y = wtWCols 14 12 (wpMatD Ly Pb) (wpCoefD Ly Pb) f y := by
  rw [wpMatD, wpCoefD, wp_wCols_pad]
  dsimp only [shdP_w16Pub]
  show (if hf : msbIndex 14 f < 9216 then
      (if hj : msbIndex 12 y < 3072 then
        ((Pb.wd ⟨msbIndex 14 f, hf⟩ ⟨msbIndex 12 y, hj⟩ * (Pb.md ⟨msbIndex 12 y, hj⟩ : ℤ) : ℤ) : GF) else 0)
      else 0) = _
  unfold wpWdE wpMdE
  split_ifs <;> simp

variable (rest : PubTabs) (hist : Hist) (dr : List Fp2) (on : Bool)

/-- **`SC_GMM` at the installed profile, no hypothesis on the record**: for the configuration `c0` and the record
`shdP_w16Pub Ly Pb`, `fold_with_mode` on the stored `wg_t` (`wpMatG`) with the gate's multipliers (`wpCoefG`) returns
the verifier model's table `0` of slot `11`, for both settings of the switch. -/
theorem wp_shd_fold11 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.columns on (wpMatG Ly Pb) (2 ^ 12) (2 ^ 14) (wpCoefG Ly Pb) (eqTableMsb (drSeg dr 7 14))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 11 hist dr 0) :=
  wp_fold11 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 12 14 _)
    (wp_padMat_range 12 14 _ (wp_wgE_range Ly Pb hPb)) (wp_padVec_length 14 _)
    (wp_padVec_range 14 _ (wp_mgE_le Ly Pb hPb)) (wp_shd_Wg Ly Pb)

/-- **`SC_UMM` at the installed profile, no hypothesis on the record** (stored `wu_t`, `wpMatU`, `wpCoefU`). -/
theorem wp_shd_fold12 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.columns on (wpMatU Ly Pb) (2 ^ 12) (2 ^ 14) (wpCoefU Ly Pb) (eqTableMsb (drSeg dr 0 14))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 12 hist dr 0) :=
  wp_fold12 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 12 14 _)
    (wp_padMat_range 12 14 _ (wp_wuE_range Ly Pb hPb)) (wp_padVec_length 14 _)
    (wp_padVec_range 14 _ (wp_muE_le Ly Pb hPb)) (wp_shd_Wu Ly Pb)

/-- **`SC_DMM` at the installed profile, no hypothesis on the record** (stored `wd_t`, `wpMatD`, `wpCoefD`). -/
theorem wp_shd_fold13 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.columns on (wpMatD Ly Pb) (2 ^ 14) (2 ^ 12) (wpCoefD Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 13 hist dr 0) :=
  wp_fold13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 14 12 _)
    (wp_padMat_range 14 12 _ (wp_wdE_range Ly Pb hPb)) (wp_padVec_length 12 _)
    (wp_padVec_range 12 _ (wp_mdE_le Ly Pb hPb)) (wp_shd_Wd Ly Pb)

/-- `SC_GMM` read through the installed chain's tables `pubsU1` (`covParamsW16`), for every `nG`. -/
theorem wp_shdU1_fold11 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.columns on (wpMatG Ly Pb) (2 ^ 12) (2 ^ 14) (wpCoefG Ly Pb) (eqTableMsb (drSeg dr 7 14))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 11 hist dr 0) :=
  wp_shd_fold11 Ly Pb (restU1 Pb nG) hist dr on hPb

/-- `SC_UMM` read through `pubsU1`. -/
theorem wp_shdU1_fold12 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.columns on (wpMatU Ly Pb) (2 ^ 12) (2 ^ 14) (wpCoefU Ly Pb) (eqTableMsb (drSeg dr 0 14))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 12 hist dr 0) :=
  wp_shd_fold12 Ly Pb (restU1 Pb nG) hist dr on hPb

/-- `SC_DMM` read through `pubsU1`. -/
theorem wp_shdU1_fold13 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.columns on (wpMatD Ly Pb) (2 ^ 14) (2 ^ 12) (wpCoefD Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 13 hist dr 0) :=
  wp_shd_fold13 Ly Pb (restU1 Pb nG) hist dr on hPb

/-! ## 7. The installed profile's record `shdP_w16Pub`: the attention slots -/

/-- The `(slot, head dimension)` index `shdP_w16Pub` reads at a slot point `s = (g, j)` and a head-dimension point `d`:
slot `4 · g + j`; the flip bit is the top bit of `d`, the index in the half its other `6` bits. -/
def wpSlotQC (s : (Fin 3 → Bool) × (Fin 2 → Bool)) (d : Fin 7 → Bool) : Fin 32 × (Bool × Fin 64) :=
  (⟨4 * msbIndex 3 s.1 + msbIndex 2 s.2, by
      have h1 : msbIndex 3 s.1 < 8 := msbIndex_lt 3 s.1
      have h2 : msbIndex 2 s.2 < 4 := msbIndex_lt 2 s.2
      omega⟩,
    (d ⟨0, by norm_num⟩, ⟨msbIndex 6 (fun j : Fin 6 => d ⟨j.val + 1, by omega⟩), msbIndex_lt 6 _⟩))

/-- The `(group, head dimension)` index `shdP_w16Pub` reads at a group point `g` and a head-dimension point `d`. -/
def wpGrpKC (g : Fin 3 → Bool) (d : Fin 7 → Bool) : Fin 8 × (Bool × Fin 64) :=
  (⟨msbIndex 3 g, msbIndex_lt 3 g⟩,
    (d ⟨0, by norm_num⟩, ⟨msbIndex 6 (fun j : Fin 6 => d ⟨j.val + 1, by omega⟩), msbIndex_lt 6 _⟩))

/-- **The query-axis row `q` of the stored matrices** (`q < 2 ^ 12`): head `q / 128` (slot `4 · g + j`), flip bit bit
`6` of `q`, index in the half `q % 64`. -/
def wpQC (q : ℕ) : Fin 32 × (Bool × Fin 64) :=
  (⟨q / 128 % 32, Nat.mod_lt _ (by norm_num)⟩, (decide (q / 64 % 2 = 1), ⟨q % 64, Nat.mod_lt _ (by norm_num)⟩))

/-- **The key/value-axis row `k` of the stored matrices** (`k < 2 ^ 10`): group `k / 128`, flip bit bit `6` of `k`,
index in the half `k % 64`. -/
def wpKC (k : ℕ) : Fin 8 × (Bool × Fin 64) :=
  (⟨k / 128 % 8, Nat.mod_lt _ (by norm_num)⟩, (decide (k / 64 % 2 = 1), ⟨k % 64, Nat.mod_lt _ (by norm_num)⟩))

theorem wp_shd_Wq (w : Fin 12 → Bool) (p : (CgR c0 × CjR c0) × CdR c0) :
    (shdP_w16Pub Ly Pb).Wq w p = if h : msbIndex 12 w < 3072 then
      ((Pb.wq ⟨msbIndex 12 w, h⟩ (wpSlotQC p.1 p.2) * (Pb.mq (wpSlotQC p.1 p.2) : ℤ) : ℤ) : GF) else 0 := by
  dsimp only [shdP_w16Pub]
  rfl

theorem wp_shd_Wk (w : Fin 12 → Bool) (p : CgR c0 × CdR c0) :
    (shdP_w16Pub Ly Pb).Wk w p = if h : msbIndex 12 w < 3072 then
      ((Pb.wk ⟨msbIndex 12 w, h⟩ (wpGrpKC p.1 p.2) * (Pb.mK (wpGrpKC p.1 p.2) : ℤ) : ℤ) : GF) else 0 := by
  dsimp only [shdP_w16Pub]
  rfl

theorem wp_shd_Wv (w : Fin 12 → Bool) (p : CgR c0 × CdR c0) :
    (shdP_w16Pub Ly Pb).Wv w p = if h : msbIndex 12 w < 3072 then
      ((Pb.wv ⟨msbIndex 12 w, h⟩ (wpGrpKC p.1 p.2) * (Pb.mv (wpGrpKC p.1 p.2) : ℤ) : ℤ) : GF) else 0 := by
  dsimp only [shdP_w16Pub]
  rfl

theorem wp_shd_Wo (p : (CgR c0 × CjR c0) × CdR c0) (w : Fin 12 → Bool) :
    (shdP_w16Pub Ly Pb).Wo p w = if h : msbIndex 12 w < 3072 then
      ((Pb.wo (wpSlotQC p.1 p.2) ⟨msbIndex 12 w, h⟩ * (Pb.mo ⟨msbIndex 12 w, h⟩ : ℤ) : ℤ) : GF) else 0 := by
  dsimp only [shdP_w16Pub]
  rfl

/-- **The slot point's index read as a query row** gives `shdP_w16Pub`'s `(slot, head dimension)`. -/
theorem wp_qc_eq (y : Fin 12 → Bool) : wpSlotQC (splitHQ c0 y).1 (splitHQ c0 y).2 = wpQC (msbIndex 12 y) := by
  have hQ := wp_splitHQ_index c0 y
  change msbIndex 12 y = (msbIndex 3 (splitHQ c0 y).1.1 * 2 ^ 2 + msbIndex 2 (splitHQ c0 y).1.2) * 2 ^ 7
    + msbIndex 7 (splitHQ c0 y).2 at hQ
  rw [show (2 : ℕ) ^ 2 = 4 from rfl, show (2 : ℕ) ^ 7 = 128 from rfl] at hQ
  have hG : msbIndex 3 (splitHQ c0 y).1.1 < 8 := msbIndex_lt 3 _
  have hJ : msbIndex 2 (splitHQ c0 y).1.2 < 4 := msbIndex_lt 2 _
  have hDl : msbIndex 7 (splitHQ c0 y).2 < 128 := msbIndex_lt 7 _
  have hD := wp_hd_tail (splitHQ c0 y).2
  have hT := wp_hd_top (splitHQ c0 y).2
  unfold wpSlotQC wpQC
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Fin.ext ?_))
  · dsimp only
    omega
  · dsimp only
    rw [hT, decide_eq_decide]
    omega
  · dsimp only
    omega

/-- **The group point's index read as a key/value row** gives `shdP_w16Pub`'s `(group, head dimension)`. -/
theorem wp_kc_eq (y : Fin 10 → Bool) : wpGrpKC (splitGD c0 y).1 (splitGD c0 y).2 = wpKC (msbIndex 10 y) := by
  have hQ := wp_splitGD_index c0 y
  change msbIndex 10 y = msbIndex 3 (splitGD c0 y).1 * 2 ^ 7 + msbIndex 7 (splitGD c0 y).2 at hQ
  rw [show (2 : ℕ) ^ 7 = 128 from rfl] at hQ
  have hG : msbIndex 3 (splitGD c0 y).1 < 8 := msbIndex_lt 3 _
  have hDl : msbIndex 7 (splitGD c0 y).2 < 128 := msbIndex_lt 7 _
  have hD := wp_hd_tail (splitGD c0 y).2
  have hT := wp_hd_top (splitGD c0 y).2
  unfold wpGrpKC wpKC
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Fin.ext ?_))
  · dsimp only
    omega
  · dsimp only
    rw [hT, decide_eq_decide]
    omega
  · dsimp only
    omega

/-- `wq`'s stored entry `(q, i)`: row `q` of the query axis (`wpQC`), column `i` of the model axis, zero in the padded
columns `i ≥ 3072`. -/
def wpWqE (q i : ℕ) : ℤ := if hi : i < 3072 then Pb.wq ⟨i, hi⟩ (wpQC q) else 0
/-- `wk`'s stored entry `(k, i)`: row `k` of the key axis (`wpKC`), column `i` of the model axis. -/
def wpWkE (k i : ℕ) : ℤ := if hi : i < 3072 then Pb.wk ⟨i, hi⟩ (wpKC k) else 0
/-- `wv`'s stored entry `(k, i)`, as `wpWkE`. -/
def wpWvE (k i : ℕ) : ℤ := if hi : i < 3072 then Pb.wv ⟨i, hi⟩ (wpKC k) else 0
/-- `wo`'s stored entry `(j, q)`: row `j` of the model axis, zero in the padded rows `j ≥ 3072`, column `q` of the
query axis (`wpQC`). -/
def wpWoE (j q : ℕ) : ℤ := if hj : j < 3072 then Pb.wo (wpQC q) ⟨j, hj⟩ else 0
/-- The query matrix's multipliers, one per query row. -/
def wpMqE (q : ℕ) : ℕ := Pb.mq (wpQC q)
/-- The key matrix's multipliers, one per key row. -/
def wpMkE (k : ℕ) : ℕ := Pb.mK (wpKC k)
/-- The value matrix's multipliers, one per value row. -/
def wpMvE (k : ℕ) : ℕ := Pb.mv (wpKC k)
/-- The output matrix's multipliers, one per model row, zero in the padding. -/
def wpMoE (j : ℕ) : ℕ := if hj : j < 3072 then Pb.mo ⟨j, hj⟩ else 0

/-- The stored `wq`: `2 ^ 12` query rows by `2 ^ 12` model columns, row-major. -/
def wpMatQ : List ℤ := wpPadMat 12 12 (wpWqE Ly Pb)
/-- The stored `wk`: `2 ^ 10` key rows by `2 ^ 12` model columns, row-major. -/
def wpMatK : List ℤ := wpPadMat 10 12 (wpWkE Ly Pb)
/-- The stored `wv`: `2 ^ 10` value rows by `2 ^ 12` model columns, row-major. -/
def wpMatV : List ℤ := wpPadMat 10 12 (wpWvE Ly Pb)
/-- The stored `wo`: `2 ^ 12` model rows by `2 ^ 12` query columns, row-major. -/
def wpMatO : List ℤ := wpPadMat 12 12 (wpWoE Ly Pb)
/-- The query matrix's `2 ^ 12` multipliers. -/
def wpCoefQ : List ℕ := wpPadVec 12 (wpMqE Ly Pb)
/-- The key matrix's `2 ^ 10` multipliers. -/
def wpCoefK : List ℕ := wpPadVec 10 (wpMkE Ly Pb)
/-- The value matrix's `2 ^ 10` multipliers. -/
def wpCoefV : List ℕ := wpPadVec 10 (wpMvE Ly Pb)
/-- The output matrix's `2 ^ 12` multipliers. -/
def wpCoefO : List ℕ := wpPadVec 12 (wpMoE Ly Pb)

theorem wp_wqE_range (hPb : Pb.Valid) (q i : ℕ) : -127 ≤ wpWqE Ly Pb q i ∧ wpWqE Ly Pb q i ≤ 127 := by
  unfold wpWqE
  split_ifs
  · exact wp_abs127 (hPb.wq _ _)
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_wkE_range (hPb : Pb.Valid) (k i : ℕ) : -127 ≤ wpWkE Ly Pb k i ∧ wpWkE Ly Pb k i ≤ 127 := by
  unfold wpWkE
  split_ifs
  · exact wp_abs127 (hPb.wk _ _)
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_wvE_range (hPb : Pb.Valid) (k i : ℕ) : -127 ≤ wpWvE Ly Pb k i ∧ wpWvE Ly Pb k i ≤ 127 := by
  unfold wpWvE
  split_ifs
  · exact wp_abs127 (hPb.wv _ _)
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_woE_range (hPb : Pb.Valid) (j q : ℕ) : -127 ≤ wpWoE Ly Pb j q ∧ wpWoE Ly Pb j q ≤ 127 := by
  unfold wpWoE
  split_ifs
  · exact wp_abs127 (hPb.wo _ _)
  · exact ⟨by norm_num, by norm_num⟩

theorem wp_moE_le (hPb : Pb.Valid) (j : ℕ) : wpMoE Ly Pb j ≤ 2 ^ 14 := by
  unfold wpMoE
  split_ifs
  · exact hPb.mo _
  · exact Nat.zero_le _

/-- **`shdP_w16Pub`'s query weight, read through `splitHQ`, IS the natural row-axis weight of `wpMatQ`, `wpCoefQ`.** -/
theorem wp_shd_hQ (w : Fin 12 → Bool) (y : Fin 12 → Bool) :
    (shdP_w16Pub Ly Pb).Wq w (splitHQ c0 y) = wtWRows 12 12 (wpMatQ Ly Pb) (wpCoefQ Ly Pb) w y := by
  rw [wpMatQ, wpCoefQ, wp_wRows_pad, wp_shd_Wq Ly Pb w (splitHQ c0 y), wp_qc_eq y]
  unfold wpWqE wpMqE
  split_ifs <;> simp

/-- **`shdP_w16Pub`'s key weight, read through `splitGD`, IS the natural row-axis weight of `wpMatK`, `wpCoefK`.** -/
theorem wp_shd_hK (w : Fin 12 → Bool) (y : Fin 10 → Bool) :
    (shdP_w16Pub Ly Pb).Wk w (splitGD c0 y) = wtWRows 10 12 (wpMatK Ly Pb) (wpCoefK Ly Pb) w y := by
  rw [wpMatK, wpCoefK, wp_wRows_pad, wp_shd_Wk Ly Pb w (splitGD c0 y), wp_kc_eq y]
  unfold wpWkE wpMkE
  split_ifs <;> simp

/-- **`shdP_w16Pub`'s value weight, read through `splitGD`, IS the natural row-axis weight of `wpMatV`, `wpCoefV`.** -/
theorem wp_shd_hV (w : Fin 12 → Bool) (y : Fin 10 → Bool) :
    (shdP_w16Pub Ly Pb).Wv w (splitGD c0 y) = wtWRows 10 12 (wpMatV Ly Pb) (wpCoefV Ly Pb) w y := by
  rw [wpMatV, wpCoefV, wp_wRows_pad, wp_shd_Wv Ly Pb w (splitGD c0 y), wp_kc_eq y]
  unfold wpWvE wpMvE
  split_ifs <;> simp

/-- **`shdP_w16Pub`'s output weight, read through `splitHQ`, IS the natural row-axis weight of `wpMatO`, `wpCoefO`.** -/
theorem wp_shd_hO (q : Fin 12 → Bool) (y : Fin 12 → Bool) :
    (shdP_w16Pub Ly Pb).Wo (splitHQ c0 q) y = wtWRows 12 12 (wpMatO Ly Pb) (wpCoefO Ly Pb) q y := by
  rw [wpMatO, wpCoefO, wp_wRows_pad, wp_shd_Wo Ly Pb (splitHQ c0 q) y, wp_qc_eq q]
  unfold wpWoE wpMoE
  split_ifs <;> simp

/-- **`SC_QMM` at the installed profile, no hypothesis on the record** (stored `wq`, `wpMatQ`, `wpCoefQ`). -/
theorem wp_shd_fold5 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.rows on (wpMatQ Ly Pb) (2 ^ 12) (2 ^ 12) (wpCoefQ Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 5 hist dr 0) :=
  wp_fold5 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 12 12 _)
    (wp_padMat_range 12 12 _ (wp_wqE_range Ly Pb hPb)) (wp_padVec_length 12 _)
    (wp_padVec_range 12 _ (fun _ => hPb.mq _)) (wp_shd_hQ Ly Pb)

/-- **`SC_KMM` at the installed profile, no hypothesis on the record** (stored `wk`, `wpMatK`, `wpCoefK`). -/
theorem wp_shd_fold6 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.rows on (wpMatK Ly Pb) (2 ^ 10) (2 ^ 12) (wpCoefK Ly Pb) (eqTableMsb (drSeg dr 0 10))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 6 hist dr 0) :=
  wp_fold6 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 10 12 _)
    (wp_padMat_range 10 12 _ (wp_wkE_range Ly Pb hPb)) (wp_padVec_length 10 _)
    (wp_padVec_range 10 _ (fun _ => hPb.mK _)) (wp_shd_hK Ly Pb)

/-- **`SC_VMM` at the installed profile, no hypothesis on the record** (stored `wv`, `wpMatV`, `wpCoefV`). -/
theorem wp_shd_fold7 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.rows on (wpMatV Ly Pb) (2 ^ 10) (2 ^ 12) (wpCoefV Ly Pb) (eqTableMsb (drSeg dr 0 10))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 7 hist dr 0) :=
  wp_fold7 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 10 12 _)
    (wp_padMat_range 10 12 _ (wp_wvE_range Ly Pb hPb)) (wp_padVec_length 10 _)
    (wp_padVec_range 10 _ (fun _ => hPb.mv _)) (wp_shd_hV Ly Pb)

/-- **`SC_WO` at the installed profile, no hypothesis on the record** (stored `wo`, `wpMatO`, `wpCoefO`). -/
theorem wp_shd_fold10 (hPb : Pb.Valid) :
    wtFoldWithMode wtAxis.rows on (wpMatO Ly Pb) (2 ^ 12) (2 ^ 12) (wpCoefO Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsR13 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest 10 hist dr 0) :=
  wp_fold10 c0 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) rest hist dr on _ _ (wp_padMat_length 12 12 _)
    (wp_padMat_range 12 12 _ (wp_woE_range Ly Pb hPb)) (wp_padVec_length 12 _)
    (wp_padVec_range 12 _ (wp_moE_le Ly Pb hPb)) (wp_shd_hO Ly Pb)

/-- `SC_QMM` read through `pubsU1`. -/
theorem wp_shdU1_fold5 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.rows on (wpMatQ Ly Pb) (2 ^ 12) (2 ^ 12) (wpCoefQ Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 5 hist dr 0) :=
  wp_shd_fold5 Ly Pb (restU1 Pb nG) hist dr on hPb

/-- `SC_KMM` read through `pubsU1`. -/
theorem wp_shdU1_fold6 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.rows on (wpMatK Ly Pb) (2 ^ 10) (2 ^ 12) (wpCoefK Ly Pb) (eqTableMsb (drSeg dr 0 10))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 6 hist dr 0) :=
  wp_shd_fold6 Ly Pb (restU1 Pb nG) hist dr on hPb

/-- `SC_VMM` read through `pubsU1`. -/
theorem wp_shdU1_fold7 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.rows on (wpMatV Ly Pb) (2 ^ 10) (2 ^ 12) (wpCoefV Ly Pb) (eqTableMsb (drSeg dr 0 10))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 7 hist dr 0) :=
  wp_shd_fold7 Ly Pb (restU1 Pb nG) hist dr on hPb

/-- `SC_WO` read through `pubsU1`. -/
theorem wp_shdU1_fold10 (hPb : Pb.Valid) (nG : ℕ) :
    wtFoldWithMode wtAxis.rows on (wpMatO Ly Pb) (2 ^ 12) (2 ^ 12) (wpCoefO Ly Pb) (eqTableMsb (drSeg dr 7 12))
      = .ok (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) nG 10 hist dr 0) :=
  wp_shd_fold10 Ly Pb (restU1 Pb nG) hist dr on hPb

end Shield

end ZK60.Exec.Block.Join.R13H.Pub

#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs5
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs6
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs7
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs10
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs11
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs12
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_pubs13
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold12
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw12
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold11
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw11
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold13
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw13
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold5
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw5
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold6
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw6
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold7
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw7
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_fold10
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_foldIw10
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padMat_length
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padVec_length
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padMat_getD
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padVec_getD
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padMat_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_padVec_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wCols_pad
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wRows_pad
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_msbIndex_split
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_split
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_splitHQ_index
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_splitGD_index
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_hd_top
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_hd_tail
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_abs127
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wgE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wuE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wdE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_mgE_le
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_muE_le
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_mdE_le
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wg
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wu
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wd
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold11
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold12
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold13
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold11
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold12
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold13
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wq
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wk
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wv
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_Wo
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_qc_eq
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_kc_eq
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wqE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wkE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_wvE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_woE_range
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_moE_le
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_hQ
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_hK
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_hV
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_hO
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold5
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold6
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold7
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shd_fold10
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold5
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold6
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold7
#print axioms ZK60.Exec.Block.Join.R13H.Pub.wp_shdU1_fold10
