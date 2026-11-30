/-
D63 Tick 81 Test `T-X1` (2026-11-30): **value-by-value public-table corpus checker for the
installed W16R2 Shieldstral-1.0-3B T128 classifier profile (`W16R2_SHIELD_T128_H24`, `export_u1`)**
against `Tab.pubsU1` (`= Pub.pubsR13 W16U1.c0 Pb Lay B (Tab.restU1 Pb nG)`,
`BlockW16U1TabBase.lean:90-92`), `DefW16.progW16`, `DefW16.logupSumW16`, and
`RunShapeShieldU1.shieldExportU1`.

Run (through `scripts/zk60_resource_guard.py`, `--class cpu`):
  lake -d formal env lean --run formal/ZK60Formal/BlockW16U1ExportCheck.lean <corpus> [neg]

The `short` and `full` corpora are written outside the repository by the test-only
`ops/zkp-mvp/gpu-metal/hashline/src/d63_tx1_export_u1_tables_tests.rs` on one layer of `export_u1`
proved by production `protocol::prove_core` and verified by production `protocol::verify_core` on
CPU.

What this checker verifies on both `short` and `full` corpora (and `neg` negative controls):
1. **Model & layer calibration (`RunShapeShieldU1.shieldExportU1`)**:
   - profile `W16R2_SHIELD_T128_H24`, `23` slots, `log_cols = 14`;
   - layer `L = shieldExportU1[c.layer]` exists, `c.gate = L.gate` (`20`), and **the code's
     activation-group count `c.ng` equals the layer's registered `L.nG`** (`3` on layer 0, closing
     the `NOT DETERMINED` item in `W16R2_PUBLIC_TABLES_READ_20261127.md` Finding 5);
   - every `ACT` table has `4,096` words with `act[g][2048] = 0`, `exp` has `≥ 256` entries, and
     every `groupIds` entry (`9,216` channels) satisfies `id < L.nG` with all `L.nG` groups used.
2. **Explicit pad-tail checks (`T-X1` pass criteria)**:
   - stored `gamma_a[3072..4096)` (`1,024` pad entries) and `gamma_m[3072..4096)` (`1,024` pad
     entries) are all zero;
   - onto axes `tokens = t_pad = 128` and `q_heads = h_pad = 32` (`trueSlot` all ones: causal mask
     and RoPE have zero pad entries);
   - sampled padded weight columns (`WCOL` with input index `≥ 3072` on `Q, K, V, G, U` or
     `≥ 9216` on `D`) are all zero;
   - in `FULL` mode, directly checks on the code's exported table vectors that all pad entries of
     `(14, 0)` (`gamma_a`), `(14, 1)` (`gamma_m`), `(0, 0), (1, 0), (14, 2)` (`supp(D)`),
     `(18, 0)` (`group_col`), `(18, 1)` (`supp(F)`), `(3, 0)` (`supp(L)`), and `(19, 17)`
     (`ACT` support) vanish off support and equal `1` on support where applicable.
3. **Slot schedule, kinds, and `DefW16.logupSumW16`**:
   - every slot `0..22`'s `(total_tabs, pub_tabs)` equals `DefW16.progW16 (W16U1.cfgU1 L.cnA L.cnM) 0 0`'s;
   - `SLOT_KINDS` of all `23` slots matches `ZK60.Exec.Slot.W16R2.kindOf` (`standalone` on
     `3, 19, 20, 21, 22`, `host` on `2, 14..18`, `private` on the remaining 12);
   - `protocol::logup_sum_claim` equals `DefW16.logupSumW16 W16U1.c0` (`value` and all `88` `parts`).
4. **All 40 non-fold public tables of slots `0..=4` and `14..=20` (`9,617,408` `Fp2` entries) +
   sampled fold entries on all 7 matmul fold slots `5, 6, 7, 10, 11, 12, 13`**:
   - **Host half (`Pub.pubsR13 W16U1.c0`)**: slots `0, 1, 4, 14, 15, 16, 17, 18` (`14` full tables)
     plus sampled fold entries (`FSAMPLE` + `WCOL` -> `foldSampleU1_eq`) on `5, 6, 7, 10, 11, 12, 13`;
   - **Lookup half (`Tab.restU1`)**: slots `3, 19, 20` (`26` full tables: `SC_LZC`'s `gateLU1`,
     `SC_TAB`'s `16` value columns and `9` gates, `SC_ZS`'s all-ones);
   - **`fastTabU1_eq_pubsU1` (proved below on standard Lean axioms, zero `sorry`)**: proves that
     every fast `Array Fp2` table compared here equals `Tab.pubsU1 Pb Lay B nG` (`= Pub.pubsR13
     W16U1.c0 Pb Lay B (Tab.restU1 Pb nG)`), and `fprintA_eq_fprint` proves `Array` Horner
     fingerprinting equals `List.foldr` `fprint`.
5. **Negative controls (`neg`)**: single-item mutations across all 40 non-fold tables, sampled fold
   entries and weight columns, `gamma_a`/`gamma_m` live & pad tails, `rope_cos`/`rope_sin`,
   `group_ids`, `exp`, `act` live & `2048` zero check, `nG`, `gate`, `beta`, `trueSlot`, `tokens`,
   slot counts/kinds, and `SUMCLAIM`/`PART`; every control must be caught.

Standalone executable checker (defines `main`; not imported by `formal/ZK60Formal.lean`).
Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`,
zero `partial`, zero `unsafe`, zero `native_decide`.
-/
import Std.Data.HashMap
import ZK60Formal.BlockW16U1TabBase
import ZK60Formal.RunShapeShieldU1
import ZK60Formal.ExecWeightFoldPubs

set_option autoImplicit false

namespace ZK60.Exec.Block.Join.W16U1.Chk

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.DefW16
open ZK60.Exec.Block.Join.W16 (wordGF cubeTab drSeg foldTab wsumF)
open ZK60.Exec.Block.Join.W16.Tab (tabSubS supW foldWd)
open ZK60.Exec.Block.Join.R13H (CtR CwR CgR CjR CdR CfR nD nH nQ nK nS nF
  splitD splitHQ splitGD splitQ splitK splitS splitF)
open ZK60.Exec.Block.Join.R13H.Pub (pubsR13 gateLS)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupEU1 gateLU1 tabNarrowU1 gateTabU1 restEU1 restU1 pubsU1)
open ZK60.RunShape.Shield (ShieldLayer)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.Circuit (GF tagW tagExp tagAct)

/-! ## 1. `pubsU1` over a concrete field record & sampled fold entries -/

/-- The seventeen fields of `W16Pub` read by `pubsR13 c0` at `export_u1`. -/
structure PubFU1 where
  gD : CtU1 × CwU1 → GF
  mask : (CgU1 × CjU1) × CtU1 × CtU1 → GF
  Wq : CwU1 → (CgU1 × CjU1) × CdU1 → GF
  Wk : CwU1 → CgU1 × CdU1 → GF
  Wv : CwU1 → CgU1 × CdU1 → GF
  Wo : (CgU1 × CjU1) × CdU1 → CwU1 → GF
  Wg : CwU1 → CfU1 → GF
  Wu : CwU1 → CfU1 → GF
  Wd : CfU1 → CwU1 → GF
  gamA : CtU1 × CwU1 → GF
  gamM : CtU1 × CwU1 → GF
  cosT : CtU1 × ((CgU1 × CjU1) × CdU1) → GF
  sinT : CtU1 × ((CgU1 × CjU1) × CdU1) → GF
  cosK : CtU1 × (CgU1 × CdU1) → GF
  sinK : CtU1 × (CgU1 × CdU1) → GF
  grpCol : CtU1 × CfU1 → GF
  gF : CtU1 × CfU1 → GF

/-- Extract `PubFU1` from any `W16Pub` at `c0`. -/
def ofBU1 {S : ZK60.Block.BlockShape} {Pb : ZK60.Block.BlockPublic S}
    {Lay : ZK60.Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
    (B : ZK60.Layout.W16Pub S Pb Lay) : PubFU1 :=
  ⟨B.gD, B.mask, B.Wq, B.Wk, B.Wv, B.Wo, B.Wg, B.Wu, B.Wd, B.gamA, B.gamM,
    B.cosT, B.sinT, B.cosK, B.sinK, B.grpCol, B.gF⟩

/-- `pubsU1`'s exact body over `(F, exp, act, nG)`. -/
def pubsU1F (F : PubFU1) (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG : ℕ) : PubTabs := fun s hist dr i =>
  if s = 0 ∨ s = 1 then (if i = 0 then cubeTab (nD c0) (fun b => F.gD (splitD c0 b)) else [])
  else if s = 4 then (if i = 0 then cubeTab (nS c0) (fun b => F.mask (splitS c0 b)) else [])
  else if s = 5 then
    (if i = 0 then foldTab c0.sh.ld (nH c0 + c0.sh.ldh) (fun w y => F.Wq w (splitHQ c0 y))
      (drSeg dr c0.sh.lt (nH c0 + c0.sh.ldh)) else [])
  else if s = 6 then
    (if i = 0 then foldTab c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wk w (splitGD c0 y))
      (drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) else [])
  else if s = 7 then
    (if i = 0 then foldTab c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wv w (splitGD c0 y))
      (drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) else [])
  else if s = 10 then
    (if i = 0 then foldTab (nH c0 + c0.sh.ldh) c0.sh.ld (fun q y => F.Wo (splitHQ c0 q) y)
      (drSeg dr c0.sh.lt c0.sh.ld) else [])
  else if s = 11 then
    (if i = 0 then foldTab c0.sh.ld c0.sh.lf (fun w y => F.Wg w y) (drSeg dr c0.sh.lt c0.sh.lf) else [])
  else if s = 12 then
    (if i = 0 then foldTab c0.sh.ld c0.sh.lf (fun w y => F.Wu w y) (drSeg dr 0 c0.sh.lf) else [])
  else if s = 13 then
    (if i = 0 then foldTab c0.sh.lf c0.sh.ld (fun f y => F.Wd f y) (drSeg dr c0.sh.lt c0.sh.ld) else [])
  else if s = 14 then
    (if i = 0 then cubeTab (nD c0) (fun b => F.gamA (splitD c0 b))
      else if i = 1 then cubeTab (nD c0) (fun b => F.gamM (splitD c0 b))
      else if i = 2 then cubeTab (nD c0) (fun b => F.gD (splitD c0 b)) else [])
  else if s = 15 then
    (if i = 0 then cubeTab (nQ c0) (fun b => F.cosT (splitQ c0 b))
      else if i = 1 then cubeTab (nQ c0) (fun b => F.sinT (splitQ c0 b)) else [])
  else if s = 16 then
    (if i = 0 then cubeTab (nK c0) (fun b => F.cosK (splitK c0 b))
      else if i = 1 then cubeTab (nK c0) (fun b => F.sinK (splitK c0 b)) else [])
  else if s = 17 then (if i = 0 then cubeTab (nS c0) (fun b => F.mask (splitS c0 b)) else [])
  else if s = 18 then
    (if i = 0 then cubeTab (nF c0) (fun b => F.grpCol (splitF c0 b))
      else if i = 1 then cubeTab (nF c0) (fun b => F.gF (splitF c0 b)) else [])
  else restEU1 exp act nG s hist dr i

/-- **`pubsU1` equals `pubsU1F` by `rfl`**, for every `Pb`, `Lay`, `B`, `nG`. -/
theorem pubsU1_pubsU1F {S : ZK60.Block.BlockShape} (Pb : ZK60.Block.BlockPublic S)
    (Lay : ZK60.Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : ZK60.Layout.W16Pub S Pb Lay) (nG : ℕ) :
    pubsU1 Pb Lay B nG = pubsU1F (ofBU1 B) Pb.exp Pb.act nG := rfl

/-- Sampled fold entry at precomputed `eq` table `e`. -/
def foldEntryA (e : Array Fp2) (m n : ℕ) (W : (Fin m → Bool) → (Fin n → Bool) → GF) (idx : ℕ) : Fp2 :=
  wsumF ((List.range (2 ^ n)).map fun j => (e[j]?.getD Fp2.zero).mul (wordGF (W (msbBits m idx) (msbBits n j))))

theorem fold_entry_of (m n : ℕ) (W : (Fin m → Bool) → (Fin n → Bool) → GF) (r : List Fp2) (idx : ℕ)
    (h : idx < 2 ^ m) :
    (foldTab m n W r).getD idx Fp2.zero = foldEntryA (eqTableMsb r).toArray m n W idx := by
  unfold foldTab foldEntryA
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp only [Option.map_some, Option.getD_some, List.getElem?_toArray, List.getD_eq_getElem?_getD]

def foldMU1 (s : ℕ) : ℕ := if s = 10 then nH c0 + c0.sh.ldh else if s = 13 then c0.sh.lf else c0.sh.ld

def foldDrawsU1 (s : ℕ) (dr : List Fp2) : List Fp2 :=
  if s = 5 then drSeg dr c0.sh.lt (nH c0 + c0.sh.ldh)
  else if s = 6 ∨ s = 7 then drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)
  else if s = 10 ∨ s = 13 then drSeg dr c0.sh.lt c0.sh.ld
  else if s = 11 then drSeg dr c0.sh.lt c0.sh.lf
  else drSeg dr 0 c0.sh.lf

def foldSampleU1 (F : PubFU1) (s : ℕ) (e : Array Fp2) (idx : ℕ) : Fp2 :=
  if s = 5 then foldEntryA e c0.sh.ld (nH c0 + c0.sh.ldh) (fun w y => F.Wq w (splitHQ c0 y)) idx
  else if s = 6 then foldEntryA e c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wk w (splitGD c0 y)) idx
  else if s = 7 then foldEntryA e c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wv w (splitGD c0 y)) idx
  else if s = 10 then foldEntryA e (nH c0 + c0.sh.ldh) c0.sh.ld (fun q y => F.Wo (splitHQ c0 q) y) idx
  else if s = 11 then foldEntryA e c0.sh.ld c0.sh.lf (fun w y => F.Wg w y) idx
  else if s = 12 then foldEntryA e c0.sh.ld c0.sh.lf (fun w y => F.Wu w y) idx
  else foldEntryA e c0.sh.lf c0.sh.ld (fun f y => F.Wd f y) idx

/-- **Sampled fold entries ARE `pubsU1F`'s (hence `pubsU1`'s / `pubsR13 c0`'s) entries.** -/
theorem foldSampleU1_eq (F : PubFU1) (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG : ℕ) (hist : Hist)
    (dr : List Fp2) (s : ℕ) (hs : s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13)
    (idx : ℕ) (h : idx < 2 ^ foldMU1 s) :
    (pubsU1F F exp act nG s hist dr 0).getD idx Fp2.zero
      = foldSampleU1 F s (eqTableMsb (foldDrawsU1 s dr)).toArray idx := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fold_entry_of c0.sh.ld (nH c0 + c0.sh.ldh) (fun w y => F.Wq w (splitHQ c0 y))
      (drSeg dr c0.sh.lt (nH c0 + c0.sh.ldh)) idx h
  · exact fold_entry_of c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wk w (splitGD c0 y))
      (drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) idx h
  · exact fold_entry_of c0.sh.ld (c0.sh.lkv + c0.sh.ldh) (fun w y => F.Wv w (splitGD c0 y))
      (drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) idx h
  · exact fold_entry_of (nH c0 + c0.sh.ldh) c0.sh.ld (fun q y => F.Wo (splitHQ c0 q) y)
      (drSeg dr c0.sh.lt c0.sh.ld) idx h
  · exact fold_entry_of c0.sh.ld c0.sh.lf (fun w y => F.Wg w y) (drSeg dr c0.sh.lt c0.sh.lf) idx h
  · exact fold_entry_of c0.sh.ld c0.sh.lf (fun w y => F.Wu w y) (drSeg dr 0 c0.sh.lf) idx h
  · exact fold_entry_of c0.sh.lf c0.sh.ld (fun f y => F.Wd f y) (drSeg dr c0.sh.lt c0.sh.ld) idx h

/-! ## 2. Closed-index cube-split theorems (eliminating `2^21` bit-vector allocations) -/

theorem msbIndex_castAdd_msbBits (m n idx : ℕ) (h : idx < 2 ^ (m + n)) :
    msbIndex m (fun i => msbBits (m + n) idx (Fin.castAdd n i)) = idx / 2 ^ n := by
  have hsp := ZK60.Exec.Block.Join.R13H.Pub.wp_split m n (msbBits (m + n) idx)
  rw [msbIndex_msbBits (m + n) idx h] at hsp
  have hlt := msbIndex_lt n (fun i => msbBits (m + n) idx (Fin.natAdd m i))
  have hd : (msbIndex m (fun i => msbBits (m + n) idx (Fin.castAdd n i)) * 2 ^ n
      + msbIndex n (fun i => msbBits (m + n) idx (Fin.natAdd m i))) / 2 ^ n
      = msbIndex m (fun i => msbBits (m + n) idx (Fin.castAdd n i)) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [← hsp] at hd
  exact hd.symm

theorem msbIndex_natAdd_msbBits (m n idx : ℕ) (h : idx < 2 ^ (m + n)) :
    msbIndex n (fun i => msbBits (m + n) idx (Fin.natAdd m i)) = idx % 2 ^ n := by
  have hsp := ZK60.Exec.Block.Join.R13H.Pub.wp_split m n (msbBits (m + n) idx)
  rw [msbIndex_msbBits (m + n) idx h] at hsp
  have hlt := msbIndex_lt n (fun i => msbBits (m + n) idx (Fin.natAdd m i))
  have hm : (msbIndex m (fun i => msbBits (m + n) idx (Fin.castAdd n i)) * 2 ^ n
      + msbIndex n (fun i => msbBits (m + n) idx (Fin.natAdd m i))) % 2 ^ n
      = msbIndex n (fun i => msbBits (m + n) idx (Fin.natAdd m i)) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [← hsp] at hm
  exact hm.symm

theorem msbBits_castAdd (m n idx : ℕ) (h : idx < 2 ^ (m + n)) :
    (fun i : Fin m => msbBits (m + n) idx (Fin.castAdd n i)) = msbBits m (idx / 2 ^ n) := by
  rw [← msbIndex_castAdd_msbBits m n idx h, msbBits_msbIndex]

theorem msbBits_natAdd (m n idx : ℕ) (h : idx < 2 ^ (m + n)) :
    (fun i : Fin n => msbBits (m + n) idx (Fin.natAdd m i)) = msbBits n (idx % 2 ^ n) := by
  rw [← msbIndex_natAdd_msbBits m n idx h, msbBits_msbIndex]

theorem eq_cubeTab {n : ℕ} (f : Fin (2 ^ n) → Fp2) (g : (Fin n → Bool) → GF)
    (h : ∀ idx : Fin (2 ^ n), f idx = wordGF (g (msbBits n idx.val))) :
    (Array.ofFn f).toList = cubeTab n g := by
  apply List.ext_getElem (by simp [cubeTab])
  intro i h1 h2
  simp only [Array.getElem_toList, Array.getElem_ofFn, cubeTab, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa [cubeTab] using h2⟩

theorem eq_map_range {N : ℕ} (f : Fin N → Fp2) (g : ℕ → Fp2)
    (h : ∀ idx : Fin N, f idx = g idx.val) :
    (Array.ofFn f).toList = (List.range N).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Array.getElem_toList, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h2⟩

theorem getD_ofFn {N : ℕ} (f : Fin N → Fp2) (j : ℕ) (hj : j < N) :
    (Array.ofFn f).getD j Fp2.zero = f ⟨j, hj⟩ := by
  simp [Array.getD, hj]

theorem wordGF_zero : wordGF 0 = Fp2.zero := by decide
theorem wordGF_one : wordGF 1 = Fp2.one := by decide

theorem wordGF_ite_one_zero (P : Prop) [Decidable P] :
    wordGF (if P then (1 : GF) else 0) = if P then Fp2.one else Fp2.zero := by
  by_cases h : P <;> simp [h, wordGF_zero, wordGF_one]

theorem fp_mul_zero (a : Fp) : a.mul Fp.zero = Fp.zero := by
  unfold Fp.mul Fp.zero
  simp only [UInt64.toNat_zero, Nat.mul_zero]
  decide

theorem fp2_mul_zero (x : Fp2) : x.mul Fp2.zero = Fp2.zero := by
  unfold Fp2.mul Fp2.zero
  simp only [fp_mul_zero]
  decide

/-- Tail-recursive zero-allocation sum over `i, i+1, ..., i+rem-1`. -/
def sumRangeLoop (f : ℕ → Fp2) (i : ℕ) : ℕ → Fp2 → Fp2
  | 0, acc => acc
  | rem + 1, acc => sumRangeLoop f (i + 1) rem (Fp2.add acc (f i))

theorem sumRangeLoop_eq (f : ℕ → Fp2) (i rem : ℕ) (acc : Fp2) :
    sumRangeLoop f i rem acc = ((List.range' i rem).map f).foldl Fp2.add acc := by
  induction rem generalizing i acc with
  | zero => rfl
  | succ r ih =>
    simp only [sumRangeLoop, List.range'_succ, List.map_cons, List.foldl_cons]
    exact ih (i + 1) (Fp2.add acc (f i))

theorem sumRangeLoop_congr {f g : ℕ → Fp2} (i rem : ℕ) (acc : Fp2)
    (h : ∀ j, i ≤ j → j < i + rem → f j = g j) :
    sumRangeLoop f i rem acc = sumRangeLoop g i rem acc := by
  induction rem generalizing i acc with
  | zero => rfl
  | succ r ih =>
    simp only [sumRangeLoop]
    rw [h i (Nat.le_refl i) (by omega)]
    exact ih (i + 1) _ fun j h1 h2 => h j (by omega) (by omega)

theorem sumRange_eq (f : ℕ → Fp2) (n : ℕ) :
    sumRangeLoop f 0 n Fp2.zero = wsumF ((List.range n).map f) := by
  rw [sumRangeLoop_eq, ← List.range_eq_range', wsumF]

/-- Fingerprint `Σ_i v_i · ρ^i` (`List.foldr`, identical to L47/L49). -/
def fprint (v : List Fp2) (ρ : Fp2) : Fp2 :=
  v.foldr (fun x acc => Fp2.add (Fp2.mul acc ρ) x) Fp2.zero

/-- Tail-recursive `Array.foldr` fingerprint (zero cons-cell or call-stack allocation on `2^21` words). -/
def fprintA (a : Array Fp2) (ρ : Fp2) : Fp2 :=
  a.foldr (fun x acc => Fp2.add (Fp2.mul acc ρ) x) Fp2.zero

theorem fprintA_eq_fprint (a : Array Fp2) (ρ : Fp2) : fprintA a ρ = fprint a.toList ρ := by
  simp [fprintA, fprint]

/-! ## 3. Corpus structure & total zero-`splitOn` `ByteArray` parser -/

structure PubRec where
  s : ℕ
  i : ℕ
  n : ℕ
  fp1 : Fp2
  fp2 : Fp2
  head : List Fp2
  tail : List Fp2

structure Corp where
  name : String := ""
  layer : ℕ := 0
  gate : ℕ := 0
  ngHdr : ℕ := 0
  nSlots : ℕ := 0
  logCols : ℕ := 0
  rho1 : Fp2 := Fp2.zero
  rho2 : Fp2 := Fp2.zero
  shape : List ℕ := []
  lSize : ℕ := 0
  headSlot : Array ℕ := #[]
  trueSlot : Array ℕ := #[]
  gamA : Array ℤ := #[]
  gamM : Array ℤ := #[]
  ropeCos : Array ℤ := #[]
  ropeSin : Array ℤ := #[]
  groupIds : Array ℤ := #[]
  coef : List (String × Array ℤ) := []
  wcols : Array (String × ℕ × ℕ × Array ℤ) := #[]
  wcolMap : Std.HashMap (String × ℕ) (Array ℤ) := {}
  fsamples : Array (ℕ × List ℕ × List Fp2) := #[]
  expLen : ℕ := 0
  exp : Array ℤ := #[]
  ng : ℕ := 0
  act : Array (Array ℤ) := #[]
  kinds : Array String := #[]
  beta : Fp2 := Fp2.zero
  gamma : Fp2 := Fp2.zero
  alpha : Fp2 := Fp2.zero
  sumN : ℕ := 0
  sumVal : Fp2 := Fp2.zero
  parts : Array (ℕ × ℕ × Fp2 × List Fp2) := #[]
  slots : List (ℕ × ℕ × ℕ) := []
  draws : List (ℕ × List Fp2) := []
  pubs : Array PubRec := #[]
  full : Array (ℕ × ℕ × Array Fp2) := #[]
  done : Option (ℕ × ℕ) := none
  bad : List String := []

def Corp.err (c : Corp) (l : String) : Corp := { c with bad := c.bad ++ [s!"{l.take 160}"] }

def parseNats (s : String) : Option (Array ℕ) := Id.run do
  if s = "-" then return some #[]
  let mut out : Array ℕ := #[]
  for w in s.splitOn "," do
    match w.toNat? with
    | some v => out := out.push v
    | none => return none
  return some out

def parseInts (s : String) : Option (Array ℤ) := Id.run do
  if s = "-" then return some #[]
  let mut out : Array ℤ := #[]
  for w in s.splitOn "," do
    match w.toInt? with
    | some v => out := out.push v
    | none => return none
  return some out

def f2 (a b : ℕ) : Fp2 := ⟨⟨UInt64.ofNat a⟩, ⟨UInt64.ofNat b⟩⟩

def pairUp (a : Array ℕ) : Option (Array Fp2) :=
  if a.size % 2 = 1 then none
  else some ((Array.range (a.size / 2)).map fun i => f2 (a.getD (2 * i) 0) (a.getD (2 * i + 1) 0))

def pF2a (s : String) : Option (Array Fp2) := parseNats s >>= pairUp
def pF2s (s : String) : Option (List Fp2) := (pF2a s).map Array.toList

def pF2 (s : String) : Option Fp2 :=
  match pF2s s with
  | some [x] => some x
  | _ => none

def w2 (x : Fp2) : String := s!"{x.c0.v.toNat},{x.c1.v.toNat}"
def w2s (l : List Fp2) : String := if l.isEmpty then "-" else ",".intercalate (l.map w2)

def between (ws : List String) (a b : String) : List String :=
  ((ws.dropWhile (· != a)).drop 1).takeWhile (· != b)

def arr (c : Corp) (l n vs : String) (k : Array ℤ → Corp) : Corp :=
  match n.toNat?, parseInts vs with
  | some m, some v => if v.size = m then k v else c.err l
  | _, _ => c.err l

def sumRec (si ii : ℕ) (ws : List String) (n a b : String) : Option PubRec :=
  match n.toNat?, pF2 a, pF2 b, pF2s ((between ws "HEAD" "TAIL").headD ""), pF2s ((between ws "TAIL" "").headD "") with
  | some k, some x, some y, some h, some t => some ⟨si, ii, k, x, y, h, t⟩
  | _, _, _, _, _ => none

def parseLine (c : Corp) (l : String) : Corp :=
  let l := l.trimAsciiEnd.toString
  let ws := (l.splitOn " ").filter (· ≠ "")
  match ws with
  | ["TX1U1", nm, ns, lc, ly, g, ng] =>
    match ns.toNat?, lc.toNat?, ly.toNat?, g.toNat?, ng.toNat? with
    | some a, some b, some y, some h, some q =>
      { c with name := nm, nSlots := a, logCols := b, layer := y, gate := h, ngHdr := q }
    | _, _, _, _, _ => c.err l
  | ["RHO", a, b] =>
    match pF2 a, pF2 b with
    | some x, some y => { c with rho1 := x, rho2 := y }
    | _, _ => c.err l
  | "SHAPE" :: rest =>
    match rest.mapM String.toNat? with
    | some v => if v.length = 11 then { c with shape := v } else c.err l
    | none => c.err l
  | ["LSIZE", n] =>
    match n.toNat? with
    | some v => { c with lSize := v }
    | none => c.err l
  | ["HEADSLOT", v] =>
    match parseNats v with
    | some x => { c with headSlot := x }
    | none => c.err l
  | ["TRUESLOT", v] =>
    match parseNats v with
    | some x => { c with trueSlot := x }
    | none => c.err l
  | ["GAMA", n, vs] => arr c l n vs fun a => { c with gamA := a }
  | ["GAMM", n, vs] => arr c l n vs fun a => { c with gamM := a }
  | ["ROPECOS", n, vs] => arr c l n vs fun a => { c with ropeCos := a }
  | ["ROPESIN", n, vs] => arr c l n vs fun a => { c with ropeSin := a }
  | ["GROUPIDS", n, vs] => arr c l n vs fun a => { c with groupIds := a }
  | ["COEF", nm, n, vs] => arr c l n vs fun a => { c with coef := c.coef ++ [(nm, a)] }
  | ["WCOL", nm, k, st, n, vs] =>
    match k.toNat?, st.toNat? with
    | some a, some b => arr c l n vs fun v => { c with wcols := c.wcols.push (nm, a, b, v) }
    | _, _ => c.err l
  | ["FSAMPLE", s, _, ix, vs] =>
    match s.toNat?, parseNats ix, pF2s vs with
    | some a, some i, some v => if i.size = v.length then { c with fsamples := c.fsamples.push (a, i.toList, v) } else c.err l
    | _, _, _ => c.err l
  | ["EXP", n, vs] =>
    match n.toNat?, parseInts vs with
    | some k, some v => { c with expLen := k, exp := v }
    | _, _ => c.err l
  | ["NG", n] =>
    match n.toNat? with
    | some k => { c with ng := k }
    | none => c.err l
  | ["ACT", g, n, vs] =>
    match g.toNat?, n.toNat?, parseInts vs with
    | some gi, some k, some v =>
      if gi = c.act.size ∧ k = v.size then { c with act := c.act.push v } else c.err l
    | _, _, _ => c.err l
  | ["KINDS", n, ks] =>
    match n.toNat? with
    | some k =>
      let arrK := (ks.splitOn ",").toArray
      if arrK.size = k then { c with kinds := arrK } else c.err l
    | none => c.err l
  | ["LOGUP", a, b, g] =>
    match pF2 a, pF2 b, pF2 g with
    | some x, some y, some z => { c with beta := x, gamma := y, alpha := z }
    | _, _, _ => c.err l
  | ["SUMCLAIM", n, v] =>
    match n.toNat?, pF2 v with
    | some k, some x => { c with sumN := k, sumVal := x }
    | _, _ => c.err l
  | ["PART", j, off, lg, cf, pt] =>
    match j.toNat?, off.toNat?, lg.toNat?, pF2 cf, pF2s pt with
    | some ji, some o, some g, some x, some p =>
      if ji = c.parts.size then { c with parts := c.parts.push (o, g, x, p) } else c.err l
    | _, _, _, _, _ => c.err l
  | ["SLOT", s, nt, np] =>
    match s.toNat?, nt.toNat?, np.toNat? with
    | some a, some b, some d => { c with slots := c.slots ++ [(a, b, d)] }
    | _, _, _ => c.err l
  | ["DRAWS", s, v] =>
    match s.toNat?, pF2s v with
    | some a, some d => { c with draws := c.draws ++ [(a, d)] }
    | _, _ => c.err l
  | "PUB" :: s :: i :: n :: "FP" :: a :: b :: _ =>
    match s.toNat?, i.toNat?, sumRec 0 0 ws n a b with
    | some si, some ii, some r => { c with pubs := c.pubs.push { r with s := si, i := ii } }
    | _, _, _ => c.err l
  | "INPUT" :: _ => c
  | ["DONE", a, b] =>
    match a.toNat?, b.toNat? with
    | some x, some y => { c with done := some (x, y) }
    | _, _ => c.err l
  | [] => c
  | _ => c.err l

/-- Total zero-`splitOn` parser for `FULL <s> <i> <n> <c0,c1,...>` directly on raw bytes. -/
def parseFullBytes (bs : ByteArray) (lo hi : ℕ) : Option (ℕ × ℕ × Array Fp2) := Id.run do
  -- Expect `FULL ` (5 bytes) at `lo .. lo + 5`
  let mut p := lo + 5
  -- Parse 3 space-separated naturals: `s`, `i`, `n`
  let mut hdr : Array ℕ := #[]
  let mut cur : ℕ := 0
  let mut inDig : Bool := false
  for idx in [lo + 5 : hi] do
    if hdr.size < 3 then
      let b := bs.get! idx
      if 48 ≤ b && b ≤ 57 then
        cur := cur * 10 + (b - 48).toNat
        inDig := true
        p := idx + 1
      else if b == 32 then
        if !inDig then return none
        hdr := hdr.push cur
        cur := 0
        inDig := false
        p := idx + 1
      else
        return none
  if hdr.size != 3 then return none
  let si := hdr.getD 0 0
  let ii := hdr.getD 1 0
  let k := hdr.getD 2 0
  let endPos := if p < hi && bs.get! (hi - 1) == 13 then hi - 1 else hi
  if k == 0 then
    if endPos - p == 1 && bs.get! p == 45 then return some (si, ii, #[]) else return none
  let mut out : Array Fp2 := Array.mkEmpty k
  let mut v : ℕ := 0
  let mut hasD : Bool := false
  let mut haveC0 : Bool := false
  let mut c0w : UInt64 := 0
  for idx in [p : endPos] do
    let b := bs.get! idx
    if 48 ≤ b && b ≤ 57 then
      v := v * 10 + (b - 48).toNat
      hasD := true
    else if b == 44 then
      if !hasD then return none
      if !haveC0 then
        c0w := UInt64.ofNat v
        haveC0 := true
      else
        out := out.push ⟨⟨c0w⟩, ⟨UInt64.ofNat v⟩⟩
        haveC0 := false
      v := 0
      hasD := false
    else
      return none
  if !hasD || !haveC0 then return none
  out := out.push ⟨⟨c0w⟩, ⟨UInt64.ofNat v⟩⟩
  if out.size != k then return none
  return some (si, ii, out)

/-- Total zero-`splitOn` parser for `WCOL <nm> <k> <stride> <count> <v0,v1,...>` directly on raw bytes. -/
def parseWcolBytes (bs : ByteArray) (lo hi : ℕ) : Option (String × ℕ × ℕ × Array ℤ) := Id.run do
  -- Expect `WCOL ` (5 bytes) at `lo .. lo + 5`
  let endPos := if lo < hi && bs.get! (hi - 1) == 13 then hi - 1 else hi
  -- Find space after `<nm>`
  let mut nmEnd : ℕ := lo + 5
  let mut foundNm : Bool := false
  for idx in [lo + 5 : endPos] do
    if !foundNm && bs.get! idx == 32 then
      nmEnd := idx
      foundNm := true
  if !foundNm || nmEnd == lo + 5 then return none
  let nm :=
    match String.fromUTF8? (bs.extract (lo + 5) nmEnd) with
    | some s => s
    | none => ""
  if nm.isEmpty then return none
  -- Parse 3 space-separated naturals: `k`, `stride`, `count`
  let mut hdr : Array ℕ := #[]
  let mut cur : ℕ := 0
  let mut inDig : Bool := false
  let mut p : ℕ := nmEnd + 1
  for idx in [nmEnd + 1 : endPos] do
    if hdr.size < 3 then
      let b := bs.get! idx
      if 48 ≤ b && b ≤ 57 then
        cur := cur * 10 + (b - 48).toNat
        inDig := true
        p := idx + 1
      else if b == 32 then
        if !inDig then return none
        hdr := hdr.push cur
        cur := 0
        inDig := false
        p := idx + 1
      else
        return none
  if hdr.size != 3 then return none
  let kVal := hdr.getD 0 0
  let stVal := hdr.getD 1 0
  let cnt := hdr.getD 2 0
  if cnt == 0 then
    if endPos - p == 1 && bs.get! p == 45 then return some (nm, kVal, stVal, #[]) else return none
  let mut out : Array ℤ := Array.mkEmpty cnt
  let mut v : ℕ := 0
  let mut neg : Bool := false
  let mut hasD : Bool := false
  for idx in [p : endPos] do
    let b := bs.get! idx
    if b == 45 && !hasD && !neg then
      neg := true
    else if 48 ≤ b && b ≤ 57 then
      v := v * 10 + (b - 48).toNat
      hasD := true
    else if b == 44 then
      if !hasD then return none
      let z : ℤ := if neg then -(v : ℤ) else (v : ℤ)
      out := out.push z
      v := 0
      neg := false
      hasD := false
    else
      return none
  if !hasD then return none
  let z : ℤ := if neg then -(v : ℤ) else (v : ℤ)
  out := out.push z
  if out.size != cnt then return none
  return some (nm, kVal, stVal, out)

def Corp.finish (c : Corp) : Corp := Id.run do
  let mut wm : Std.HashMap (String × ℕ) (Array ℤ) := {}
  for (nm, k, _, v) in c.wcols do
    wm := wm.insert (nm, k) v
  return { c with wcolMap := wm }

def parseCorpusBytes (bs : ByteArray) : Corp := Id.run do
  let mut c : Corp := {}
  let mut lineStart : ℕ := 0
  let sz := bs.size
  for idx in [0 : sz + 1] do
    let atEnd := idx == sz
    let isNl := if atEnd then true else bs.get! idx == 10
    if isNl then
      let len := idx - lineStart
      if len > 0 then
        let isFull :=
          len ≥ 5 && bs.get! lineStart == 70 && bs.get! (lineStart + 1) == 85
            && bs.get! (lineStart + 2) == 76 && bs.get! (lineStart + 3) == 76
            && bs.get! (lineStart + 4) == 32
        let isWcol :=
          len ≥ 5 && bs.get! lineStart == 87 && bs.get! (lineStart + 1) == 67
            && bs.get! (lineStart + 2) == 79 && bs.get! (lineStart + 3) == 76
            && bs.get! (lineStart + 4) == 32
        if isFull then
          match parseFullBytes bs lineStart idx with
          | some r => c := { c with full := c.full.push r }
          | none => c := c.err "FULL line parse error"
        else if isWcol then
          match parseWcolBytes bs lineStart idx with
          | some r => c := { c with wcols := c.wcols.push r }
          | none => c := c.err "WCOL line parse error"
        else
          let slice := bs.extract lineStart idx
          match String.fromUTF8? slice with
          | some s => c := parseLine c s
          | none => c := c.err "non-UTF8 line"
      lineStart := idx + 1
  return c.finish

/-! ## 4. Stored public data at `c0`'s natural cube embedding & fast `Array` evaluator -/

def Corp.sh (c : Corp) (k : ℕ) : ℕ := c.shape.getD k 0
def Corp.tokens (c : Corp) : ℕ := c.sh 0
def Corp.width (c : Corp) : ℕ := c.sh 1
def Corp.hidden (c : Corp) : ℕ := c.sh 2
def Corp.qHeads (c : Corp) : ℕ := c.sh 3
def Corp.headDim (c : Corp) : ℕ := c.sh 4
def Corp.kvHeads (c : Corp) : ℕ := c.sh 5
def Corp.tPad (c : Corp) : ℕ := c.sh 6
def Corp.dPad (c : Corp) : ℕ := c.sh 7
def Corp.fPad (c : Corp) : ℕ := c.sh 8
def Corp.hPad (c : Corp) : ℕ := c.sh 9
def Corp.qPad (c : Corp) : ℕ := c.sh 10

def Corp.coefOf (c : Corp) (nm : String) : Array ℤ := ((c.coef.find? (·.1 == nm)).map (·.2)).getD #[]

def Corp.wval (c : Corp) (nm : String) (idx : ℕ) : ℤ :=
  let (k, j) :=
    if nm == "Q" || nm == "K" || nm == "V" then (idx % c.dPad, idx / c.dPad)
    else if nm == "O" then (idx % c.qPad, idx / c.qPad)
    else if nm == "G" || nm == "U" then ((idx / c.fPad) * c.fPad, idx % c.fPad)
    else if nm == "D" then ((idx / c.dPad) * c.dPad, idx % c.dPad)
    else (0, 0)
  (c.wcolMap.getD (nm, k) #[]).getD j 0

abbrev ix (n : ℕ) (b : Fin n → Bool) : ℕ := msbIndex n b

def slotOfU1 (g : CgU1) (j : CjU1) : ℕ := ix 3 g * 4 + ix 2 j

def zint (a : Array ℤ) (k : ℕ) : GF := ((a.getD k 0 : ℤ) : GF)
def zw (k : Corp) (nm : String) (idx : ℕ) : GF := ((k.wval nm idx : ℤ) : GF)

def ropeC (k : Corp) (live : Bool) (t i : ℕ) : GF :=
  if live then zint k.ropeCos (t * (k.headDim / 2) + i % (k.headDim / 2)) else 0

def ropeS (k : Corp) (live : Bool) (t i : ℕ) : GF :=
  if live then
    (if i < k.headDim / 2 then -zint k.ropeSin (t * (k.headDim / 2) + i % (k.headDim / 2))
      else zint k.ropeSin (t * (k.headDim / 2) + i % (k.headDim / 2)))
  else 0

/-- **The natural embedding `PubFU1` read off the code's stored public arrays** (matching
`BlockR13HostExportCheck.natF` word for word at `c0`). -/
def natFU1 (k : Corp) : PubFU1 where
  gD p := if ix 7 p.1 < k.tokens ∧ ix 12 p.2 < k.width then 1 else 0
  mask p := if ix 7 p.2.2 ≤ ix 7 p.2.1 then 1 else 0
  Wq x y := let row := slotOfU1 y.1.1 y.1.2 * k.headDim + ix 7 y.2
    zw k "Q" (row * k.dPad + ix 12 x) * zint (k.coefOf "Q") row
  Wk x y := let row := ix 3 y.1 * k.headDim + ix 7 y.2
    zw k "K" (row * k.dPad + ix 12 x) * zint (k.coefOf "K") row
  Wv x y := let row := ix 3 y.1 * k.headDim + ix 7 y.2
    zw k "V" (row * k.dPad + ix 12 x) * zint (k.coefOf "V") row
  Wo x y := let col := slotOfU1 x.1.1 x.1.2 * k.headDim + ix 7 x.2
    zw k "O" (ix 12 y * k.qPad + col) * zint (k.coefOf "O") (ix 12 y)
  Wg x f := zw k "G" (ix 12 x * k.fPad + ix 14 f) * zint (k.coefOf "G") (ix 14 f)
  Wu x f := zw k "U" (ix 12 x * k.fPad + ix 14 f) * zint (k.coefOf "U") (ix 14 f)
  Wd f y := zw k "D" (ix 14 f * k.dPad + ix 12 y) * zint (k.coefOf "D") (ix 12 y)
  gamA p := zint k.gamA (ix 12 p.2)
  gamM p := zint k.gamM (ix 12 p.2)
  cosT p := ropeC k (decide (ix 7 p.1 < k.tokens) && k.trueSlot.getD (slotOfU1 p.2.1.1 p.2.1.2) 0 == 1)
    (ix 7 p.1) (ix 7 p.2.2)
  sinT p := ropeS k (decide (ix 7 p.1 < k.tokens) && k.trueSlot.getD (slotOfU1 p.2.1.1 p.2.1.2) 0 == 1)
    (ix 7 p.1) (ix 7 p.2.2)
  cosK p := ropeC k (decide (ix 7 p.1 < k.tokens)) (ix 7 p.1) (ix 7 p.2.2)
  sinK p := ropeS k (decide (ix 7 p.1 < k.tokens)) (ix 7 p.1) (ix 7 p.2.2)
  grpCol p := if ix 7 p.1 < k.tokens ∧ ix 14 p.2 < k.hidden then zint k.groupIds (ix 14 p.2) else 0
  gF p := if ix 7 p.1 < k.tokens ∧ ix 14 p.2 < k.hidden then 1 else 0

def expF (c : Corp) : ℤ → ℤ := fun i => if 0 ≤ i ∧ i < 256 then c.exp.getD i.toNat 0 else 0
def actF (c : Corp) : ℕ → ℤ → ℤ := fun g i => if 0 ≤ i ∧ i < 4096 then (c.act.getD g #[]).getD i.toNat 0 else 0
def histC (c : Corp) : Hist := ⟨c.beta, c.gamma, c.alpha, []⟩
def drawsOf (c : Corp) (s : ℕ) : List Fp2 := ((c.draws.find? (·.1 == s)).map (·.2)).getD []

/-! ### Closed-index simplifications of `natFU1` on `c0`'s cubes -/

theorem splitD_ix (idx : ℕ) (h : idx < 2 ^ 19) :
    ix 7 (splitD c0 (msbBits 19 idx)).1 = idx / 4096
      ∧ ix 12 (splitD c0 (msbBits 19 idx)).2 = idx % 4096 :=
  ⟨msbIndex_castAdd_msbBits 7 12 idx h, msbIndex_natAdd_msbBits 7 12 idx h⟩

theorem splitF_ix (idx : ℕ) (h : idx < 2 ^ 21) :
    ix 7 (splitF c0 (msbBits 21 idx)).1 = idx / 16384
      ∧ ix 14 (splitF c0 (msbBits 21 idx)).2 = idx % 16384 :=
  ⟨msbIndex_castAdd_msbBits 7 14 idx h, msbIndex_natAdd_msbBits 7 14 idx h⟩

theorem splitS_ix (idx : ℕ) (h : idx < 2 ^ 19) :
    ix 7 (splitS c0 (msbBits 19 idx)).2.1 = idx % 16384 / 128
      ∧ ix 7 (splitS c0 (msbBits 19 idx)).2.2 = idx % 128 := by
  have hlow : (fun a : Fin 14 => msbBits 19 idx (Fin.natAdd 5 a)) = msbBits 14 (idx % 16384) :=
    msbBits_natAdd 5 14 idx h
  have h14 : idx % 16384 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
  have h1 : (splitS c0 (msbBits 19 idx)).2.1 = fun i : Fin 7 => msbBits 14 (idx % 16384) (Fin.castAdd 7 i) :=
    congrArg (fun f (i : Fin 7) => f (Fin.castAdd 7 i)) hlow
  have h2 : (splitS c0 (msbBits 19 idx)).2.2 = fun i : Fin 7 => msbBits 14 (idx % 16384) (Fin.natAdd 7 i) :=
    congrArg (fun f (i : Fin 7) => f (Fin.natAdd 7 i)) hlow
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact msbIndex_castAdd_msbBits 7 7 (idx % 16384) h14
  · rw [h2]
    have hmod := msbIndex_natAdd_msbBits 7 7 (idx % 16384) h14
    change ix 7 (fun i : Fin 7 => msbBits 14 (idx % 16384) (Fin.natAdd 7 i)) = idx % 16384 % 128 at hmod
    rw [hmod]
    omega

theorem splitHQ_row (j : ℕ) (h : j < 2 ^ 12) :
    slotOfU1 (splitHQ c0 (msbBits 12 j)).1.1 (splitHQ c0 (msbBits 12 j)).1.2 * 128
      + ix 7 (splitHQ c0 (msbBits 12 j)).2 = j := by
  have h5 : j / 128 < 2 ^ 5 := by omega
  have hd : ix 7 (splitHQ c0 (msbBits 12 j)).2 = j % 128 :=
    msbIndex_natAdd_msbBits 5 7 j h
  have htop5 : (fun a : Fin 5 => msbBits 12 j (Fin.castAdd 7 a)) = msbBits 5 (j / 128) :=
    msbBits_castAdd 5 7 j h
  have hsl : slotOfU1 (splitHQ c0 (msbBits 12 j)).1.1 (splitHQ c0 (msbBits 12 j)).1.2 = j / 128 := by
    unfold slotOfU1
    have hg : (splitHQ c0 (msbBits 12 j)).1.1 = fun i : Fin 3 => msbBits 5 (j / 128) (Fin.castAdd 2 i) :=
      congrArg (fun f (i : Fin 3) => f (Fin.castAdd 2 i)) htop5
    have hj : (splitHQ c0 (msbBits 12 j)).1.2 = fun i : Fin 2 => msbBits 5 (j / 128) (Fin.natAdd 3 i) :=
      congrArg (fun f (i : Fin 2) => f (Fin.natAdd 3 i)) htop5
    have hg' : ix 3 (fun i : Fin 3 => msbBits 5 (j / 128) (Fin.castAdd 2 i)) = j / 128 / 4 :=
      msbIndex_castAdd_msbBits 3 2 _ h5
    have hj' : ix 2 (fun i : Fin 2 => msbBits 5 (j / 128) (Fin.natAdd 3 i)) = j / 128 % 4 :=
      msbIndex_natAdd_msbBits 3 2 _ h5
    rw [hg, hj, hg', hj']
    omega
  rw [hsl, hd]
  omega

theorem splitGD_row (j : ℕ) (h : j < 2 ^ 10) :
    ix 3 (splitGD c0 (msbBits 10 j)).1 * 128 + ix 7 (splitGD c0 (msbBits 10 j)).2 = j := by
  have hg : ix 3 (splitGD c0 (msbBits 10 j)).1 = j / 128 := msbIndex_castAdd_msbBits 3 7 j h
  have hd : ix 7 (splitGD c0 (msbBits 10 j)).2 = j % 128 := msbIndex_natAdd_msbBits 3 7 j h
  rw [hg, hd]
  omega

def foldTerm (e : Array Fp2) (col cf : Array ℤ) (j : ℕ) : Fp2 :=
  let w := col.getD j 0
  if w = 0 then Fp2.zero
  else (e.getD j Fp2.zero).mul (wordGF (((w : ℤ) : GF) * ((cf.getD j 0 : ℤ) : GF)))

theorem foldTerm_eq (e : Array Fp2) (col cf : Array ℤ) (j : ℕ) :
    foldTerm e col cf j
      = (e[j]?.getD Fp2.zero).mul (wordGF (((col.getD j 0 : ℤ) : GF) * ((cf.getD j 0 : ℤ) : GF))) := by
  unfold foldTerm
  have he : e.getD j Fp2.zero = e[j]?.getD Fp2.zero := by
    by_cases hj : j < e.size <;> simp [Array.getD, hj]
  rw [he]
  by_cases hw : col.getD j 0 = 0
  · simp only [hw, ↓reduceIte, Int.cast_zero, zero_mul, wordGF_zero, fp2_mul_zero]
  · simp only [hw, ↓reduceIte]

/-- **Fast zero-allocation evaluator for sampled fold entries (`slots 5, 6, 7, 10, 11, 12, 13`)**,
hoisting weight-column and folding-multiplier lookups outside the inner `sumRangeLoop`. -/
def fastFoldSampleU1 (k : Corp) (s : ℕ) (e : Array Fp2) (idx : ℕ) : Fp2 :=
  if k.dPad = 4096 ∧ k.qPad = 4096 ∧ k.fPad = 16384 ∧ k.headDim = 128 then
    if s = 5 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("Q", idx) #[]) (k.coefOf "Q")) 0 (2 ^ 12) Fp2.zero
    else if s = 6 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("K", idx) #[]) (k.coefOf "K")) 0 (2 ^ 10) Fp2.zero
    else if s = 7 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("V", idx) #[]) (k.coefOf "V")) 0 (2 ^ 10) Fp2.zero
    else if s = 10 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("O", idx) #[]) (k.coefOf "O")) 0 (2 ^ 12) Fp2.zero
    else if s = 11 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("G", idx * 16384) #[]) (k.coefOf "G")) 0 (2 ^ 14) Fp2.zero
    else if s = 12 then
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("U", idx * 16384) #[]) (k.coefOf "U")) 0 (2 ^ 14) Fp2.zero
    else
      sumRangeLoop (foldTerm e (k.wcolMap.getD ("D", idx * 4096) #[]) (k.coefOf "D")) 0 (2 ^ 12) Fp2.zero
  else
    foldSampleU1 (natFU1 k) s e idx

/-- **`fastFoldSampleU1` is identical to `foldSampleU1 (natFU1 k)`** (and hence, by `foldSampleU1_eq`
and `pubsU1_pubsU1F`, to entry `idx` of `Tab.pubsU1 Pb Lay B nG` on all 7 matmul fold slots). -/
theorem fastFoldSampleU1_eq (k : Corp) (s : ℕ) (e : Array Fp2) (idx : ℕ)
    (hs : s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13)
    (hidx : idx < 2 ^ foldMU1 s) :
    fastFoldSampleU1 k s e idx = foldSampleU1 (natFU1 k) s e idx := by
  unfold fastFoldSampleU1
  by_cases hdim : k.dPad = 4096 ∧ k.qPad = 4096 ∧ k.fPad = 16384 ∧ k.headDim = 128
  · rw [ite_eq_left hdim]
    rcases hdim with ⟨hdP, hqP, hfP, hhd⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- s = 5 (Q)
      unfold foldSampleU1 foldEntryA
      simp only [↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 12) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hrow : slotOfU1 (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) j)).1.1
            (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) j)).1.2 * k.headDim
          + ix 7 (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) j)).2 = j := by
        rw [hhd]; exact splitHQ_row j hj
      have hix : ix 12 (msbBits c0.sh.ld idx) = idx := msbIndex_msbBits 12 idx hlt
      rw [hrow, hix, zw, zint, Corp.wval, hdP]
      have hm : (j * 4096 + idx) % 4096 = idx := by omega
      have hd : (j * 4096 + idx) / 4096 = j := by omega
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hm, hd]
    · -- s = 6 (K)
      unfold foldSampleU1 foldEntryA
      simp only [show (6 : ℕ) ≠ 5 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 10) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hrow : ix 3 (splitGD c0 (msbBits (c0.sh.lkv + c0.sh.ldh) j)).1 * k.headDim
          + ix 7 (splitGD c0 (msbBits (c0.sh.lkv + c0.sh.ldh) j)).2 = j := by
        rw [hhd]; exact splitGD_row j hj
      have hix : ix 12 (msbBits c0.sh.ld idx) = idx := msbIndex_msbBits 12 idx hlt
      rw [hrow, hix, zw, zint, Corp.wval, hdP]
      have hm : (j * 4096 + idx) % 4096 = idx := by omega
      have hd : (j * 4096 + idx) / 4096 = j := by omega
      simp only [show ("K" == "Q") = false by decide, beq_self_eq_true, Bool.false_or, Bool.true_or,
        ↓reduceIte, hm, hd]
    · -- s = 7 (V)
      unfold foldSampleU1 foldEntryA
      simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 10) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hrow : ix 3 (splitGD c0 (msbBits (c0.sh.lkv + c0.sh.ldh) j)).1 * k.headDim
          + ix 7 (splitGD c0 (msbBits (c0.sh.lkv + c0.sh.ldh) j)).2 = j := by
        rw [hhd]; exact splitGD_row j hj
      have hix : ix 12 (msbBits c0.sh.ld idx) = idx := msbIndex_msbBits 12 idx hlt
      rw [hrow, hix, zw, zint, Corp.wval, hdP]
      have hm : (j * 4096 + idx) % 4096 = idx := by omega
      have hd : (j * 4096 + idx) / 4096 = j := by omega
      simp only [show ("V" == "Q") = false by decide, show ("V" == "K") = false by decide,
        beq_self_eq_true, Bool.false_or, Bool.or_true, ↓reduceIte, hm, hd]
    · -- s = 10 (O)
      unfold foldSampleU1 foldEntryA
      simp only [show (10 : ℕ) ≠ 5 by decide, show (10 : ℕ) ≠ 6 by decide,
        show (10 : ℕ) ≠ 7 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 12) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hcol : slotOfU1 (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) idx)).1.1
            (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) idx)).1.2 * k.headDim
          + ix 7 (splitHQ c0 (msbBits (nH c0 + c0.sh.ldh) idx)).2 = idx := by
        rw [hhd]; exact splitHQ_row idx hlt
      have hjx : ix 12 (msbBits c0.sh.ld j) = j := msbIndex_msbBits 12 j hj
      rw [hcol, hjx, zw, zint, Corp.wval, hqP]
      have hm : (j * 4096 + idx) % 4096 = idx := by omega
      have hd : (j * 4096 + idx) / 4096 = j := by omega
      simp only [show ("O" == "Q") = false by decide, show ("O" == "K") = false by decide,
        show ("O" == "V") = false by decide, beq_self_eq_true, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, hm, hd]
    · -- s = 11 (G)
      unfold foldSampleU1 foldEntryA
      simp only [show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 6 by decide,
        show (11 : ℕ) ≠ 7 by decide, show (11 : ℕ) ≠ 10 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 14) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hix : ix 12 (msbBits c0.sh.ld idx) = idx := msbIndex_msbBits 12 idx hlt
      have hjx : ix 14 (msbBits c0.sh.lf j) = j := msbIndex_msbBits 14 j hj
      rw [hix, hjx, zw, zint, Corp.wval, hfP]
      have hm : (idx * 16384 + j) % 16384 = j := by omega
      have hd : (idx * 16384 + j) / 16384 = idx := by omega
      simp only [show ("G" == "Q") = false by decide, show ("G" == "K") = false by decide,
        show ("G" == "V") = false by decide, show ("G" == "O") = false by decide,
        beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, hm, hd]
    · -- s = 12 (U)
      unfold foldSampleU1 foldEntryA
      simp only [show (12 : ℕ) ≠ 5 by decide, show (12 : ℕ) ≠ 6 by decide,
        show (12 : ℕ) ≠ 7 by decide, show (12 : ℕ) ≠ 10 by decide,
        show (12 : ℕ) ≠ 11 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 14) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 12 := hidx
      have hix : ix 12 (msbBits c0.sh.ld idx) = idx := msbIndex_msbBits 12 idx hlt
      have hjx : ix 14 (msbBits c0.sh.lf j) = j := msbIndex_msbBits 14 j hj
      rw [hix, hjx, zw, zint, Corp.wval, hfP]
      have hm : (idx * 16384 + j) % 16384 = j := by omega
      have hd : (idx * 16384 + j) / 16384 = idx := by omega
      simp only [show ("U" == "Q") = false by decide, show ("U" == "K") = false by decide,
        show ("U" == "V") = false by decide, show ("U" == "O") = false by decide,
        show ("U" == "G") = false by decide, beq_self_eq_true, Bool.false_or, Bool.or_true,
        Bool.false_eq_true, ↓reduceIte, hm, hd]
    · -- s = 13 (D)
      unfold foldSampleU1 foldEntryA
      simp only [show (13 : ℕ) ≠ 5 by decide, show (13 : ℕ) ≠ 6 by decide,
        show (13 : ℕ) ≠ 7 by decide, show (13 : ℕ) ≠ 10 by decide,
        show (13 : ℕ) ≠ 11 by decide, show (13 : ℕ) ≠ 12 by decide, ↓reduceIte, natFU1]
      rw [← sumRange_eq]
      apply sumRangeLoop_congr 0 (2 ^ 12) Fp2.zero
      intro j _ hj
      rw [foldTerm_eq]
      have hlt : idx < 2 ^ 14 := hidx
      have hix : ix 14 (msbBits c0.sh.lf idx) = idx := msbIndex_msbBits 14 idx hlt
      have hjx : ix 12 (msbBits c0.sh.ld j) = j := msbIndex_msbBits 12 j hj
      rw [hix, hjx, zw, zint, Corp.wval, hdP]
      have hm : (idx * 4096 + j) % 4096 = j := by omega
      have hd : (idx * 4096 + j) / 4096 = idx := by omega
      simp only [show ("D" == "Q") = false by decide, show ("D" == "K") = false by decide,
        show ("D" == "V") = false by decide, show ("D" == "O") = false by decide,
        show ("D" == "G") = false by decide, show ("D" == "U") = false by decide,
        beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hm, hd]
  · rw [ite_eq_right hdim]

theorem splitQ_ix (idx : ℕ) (h : idx < 2 ^ 19) :
    ix 7 (splitQ c0 (msbBits 19 idx)).1 = idx / 4096
      ∧ slotOfU1 (splitQ c0 (msbBits 19 idx)).2.1.1 (splitQ c0 (msbBits 19 idx)).2.1.2 = idx % 4096 / 128
      ∧ ix 7 (splitQ c0 (msbBits 19 idx)).2.2 = idx % 128 := by
  have ht := msbIndex_castAdd_msbBits 7 12 idx h
  have hlow : (fun a : Fin 12 => msbBits 19 idx (Fin.natAdd 7 a)) = msbBits 12 (idx % 4096) :=
    msbBits_natAdd 7 12 idx h
  have h12 : idx % 4096 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
  have h5 : idx % 4096 / 128 < 2 ^ 5 := by omega
  have hhq : splitHQ c0 (fun a : Fin 12 => msbBits 19 idx (Fin.natAdd 7 a)) = splitHQ c0 (msbBits 12 (idx % 4096)) :=
    congrArg (splitHQ c0) hlow
  have hd : ix 7 (splitHQ c0 (msbBits 12 (idx % 4096))).2 = idx % 128 := by
    change msbIndex 7 (fun i : Fin 7 => msbBits 12 (idx % 4096) (Fin.natAdd 5 i)) = idx % 128
    rw [msbIndex_natAdd_msbBits 5 7 (idx % 4096) h12]
    show idx % 4096 % 128 = idx % 128
    omega
  have htop5 : (fun a : Fin 5 => msbBits 12 (idx % 4096) (Fin.castAdd 7 a)) = msbBits 5 (idx % 4096 / 128) :=
    msbBits_castAdd 5 7 (idx % 4096) h12
  have hsl : slotOfU1 (splitHQ c0 (msbBits 12 (idx % 4096))).1.1 (splitHQ c0 (msbBits 12 (idx % 4096))).1.2
      = idx % 4096 / 128 := by
    unfold slotOfU1
    have hg : (splitHQ c0 (msbBits 12 (idx % 4096))).1.1 = fun i : Fin 3 => msbBits 5 (idx % 4096 / 128) (Fin.castAdd 2 i) :=
      congrArg (fun f (i : Fin 3) => f (Fin.castAdd 2 i)) htop5
    have hj : (splitHQ c0 (msbBits 12 (idx % 4096))).1.2 = fun i : Fin 2 => msbBits 5 (idx % 4096 / 128) (Fin.natAdd 3 i) :=
      congrArg (fun f (i : Fin 2) => f (Fin.natAdd 3 i)) htop5
    have hg' : ix 3 (fun i : Fin 3 => msbBits 5 (idx % 4096 / 128) (Fin.castAdd 2 i)) = idx % 4096 / 128 / 4 :=
      msbIndex_castAdd_msbBits 3 2 _ h5
    have hj' : ix 2 (fun i : Fin 2 => msbBits 5 (idx % 4096 / 128) (Fin.natAdd 3 i)) = idx % 4096 / 128 % 4 :=
      msbIndex_natAdd_msbBits 3 2 _ h5
    rw [hg, hj, hg', hj']
    omega
  refine ⟨ht, ?_, ?_⟩
  · change slotOfU1 (splitHQ c0 (fun a : Fin 12 => msbBits 19 idx (Fin.natAdd 7 a))).1.1
        (splitHQ c0 (fun a : Fin 12 => msbBits 19 idx (Fin.natAdd 7 a))).1.2 = idx % 4096 / 128
    rw [hhq, hsl]
  · change ix 7 (splitHQ c0 (fun a : Fin 12 => msbBits 19 idx (Fin.natAdd 7 a))).2 = idx % 128
    rw [hhq, hd]

theorem splitK_ix (idx : ℕ) (h : idx < 2 ^ 17) :
    ix 7 (splitK c0 (msbBits 17 idx)).1 = idx / 1024
      ∧ ix 7 (splitK c0 (msbBits 17 idx)).2.2 = idx % 128 := by
  have ht := msbIndex_castAdd_msbBits 7 10 idx h
  have hlow : (fun a : Fin 10 => msbBits 17 idx (Fin.natAdd 7 a)) = msbBits 10 (idx % 1024) :=
    msbBits_natAdd 7 10 idx h
  have h10 : idx % 1024 < 2 ^ 10 := Nat.mod_lt _ (by norm_num)
  have hgd : splitGD c0 (fun a : Fin 10 => msbBits 17 idx (Fin.natAdd 7 a)) = splitGD c0 (msbBits 10 (idx % 1024)) :=
    congrArg (splitGD c0) hlow
  refine ⟨ht, ?_⟩
  change ix 7 (splitGD c0 (fun a : Fin 10 => msbBits 17 idx (Fin.natAdd 7 a))).2 = idx % 128
  rw [hgd]
  change msbIndex 7 (fun i : Fin 7 => msbBits 10 (idx % 1024) (Fin.natAdd 3 i)) = idx % 128
  rw [msbIndex_natAdd_msbBits 3 7 (idx % 1024) h10]
  show idx % 1024 % 128 = idx % 128
  omega

/-- **Fast `Array`-based evaluator for all non-fold public tables of `pubsU1` (`slots 0..=4` and `14..=20`,
plus `[]` on `2, 8, 9, 21, 22`)**, precomputing base-field words per unique channel/RoPE entry. -/
def fastTabU1 (k : Corp) (s i : ℕ) : Array Fp2 :=
  if s = 0 ∨ s = 1 then
    if i = 0 then
      Array.ofFn fun idx : Fin (2 ^ 19) =>
        if idx.val / 4096 < k.tokens ∧ idx.val % 4096 < k.width then Fp2.one else Fp2.zero
    else #[]
  else if s = 3 then
    if i = 0 then
      Array.ofFn fun idx : Fin (2 ^ 14) => if idx.val / 128 < 9 then Fp2.one else Fp2.zero
    else #[]
  else if s = 4 then
    if i = 0 then
      Array.ofFn fun idx : Fin (2 ^ 19) =>
        if idx.val % 128 ≤ idx.val % 16384 / 128 then Fp2.one else Fp2.zero
    else #[]
  else if s = 14 then
    if i = 0 then
      let wA := Array.ofFn fun j : Fin 4096 => wordGF (zint k.gamA j.val)
      Array.ofFn fun idx : Fin (2 ^ 19) => wA.getD (idx.val % 4096) Fp2.zero
    else if i = 1 then
      let wM := Array.ofFn fun j : Fin 4096 => wordGF (zint k.gamM j.val)
      Array.ofFn fun idx : Fin (2 ^ 19) => wM.getD (idx.val % 4096) Fp2.zero
    else if i = 2 then
      Array.ofFn fun idx : Fin (2 ^ 19) =>
        if idx.val / 4096 < k.tokens ∧ idx.val % 4096 < k.width then Fp2.one else Fp2.zero
    else #[]
  else if s = 15 then
    if i = 0 then
      if k.headDim = 128 then
        let cosW := Array.ofFn fun j : Fin 8192 => wordGF (zint k.ropeCos j.val)
        Array.ofFn fun idx : Fin (2 ^ 19) =>
          let t := idx.val / 4096
          if decide (t < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1 then
            cosW.getD (t * 64 + idx.val % 64) Fp2.zero
          else Fp2.zero
      else
        Array.ofFn fun idx : Fin (2 ^ 19) =>
          wordGF (ropeC k (decide (idx.val / 4096 < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1)
            (idx.val / 4096) (idx.val % 128))
    else if i = 1 then
      if k.headDim = 128 then
        let sinNegW := Array.ofFn fun j : Fin 8192 => wordGF (-zint k.ropeSin j.val)
        let sinPosW := Array.ofFn fun j : Fin 8192 => wordGF (zint k.ropeSin j.val)
        Array.ofFn fun idx : Fin (2 ^ 19) =>
          let t := idx.val / 4096
          let d := idx.val % 128
          if decide (t < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1 then
            if d < 64 then sinNegW.getD (t * 64 + d) Fp2.zero else sinPosW.getD (t * 64 + d % 64) Fp2.zero
          else Fp2.zero
      else
        Array.ofFn fun idx : Fin (2 ^ 19) =>
          wordGF (ropeS k (decide (idx.val / 4096 < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1)
            (idx.val / 4096) (idx.val % 128))
    else #[]
  else if s = 16 then
    if i = 0 then
      if k.headDim = 128 then
        let cosW := Array.ofFn fun j : Fin 8192 => wordGF (zint k.ropeCos j.val)
        Array.ofFn fun idx : Fin (2 ^ 17) =>
          let t := idx.val / 1024
          if decide (t < k.tokens) then cosW.getD (t * 64 + idx.val % 64) Fp2.zero else Fp2.zero
      else
        Array.ofFn fun idx : Fin (2 ^ 17) =>
          wordGF (ropeC k (decide (idx.val / 1024 < k.tokens)) (idx.val / 1024) (idx.val % 128))
    else if i = 1 then
      if k.headDim = 128 then
        let sinNegW := Array.ofFn fun j : Fin 8192 => wordGF (-zint k.ropeSin j.val)
        let sinPosW := Array.ofFn fun j : Fin 8192 => wordGF (zint k.ropeSin j.val)
        Array.ofFn fun idx : Fin (2 ^ 17) =>
          let t := idx.val / 1024
          let d := idx.val % 128
          if decide (t < k.tokens) then
            if d < 64 then sinNegW.getD (t * 64 + d) Fp2.zero else sinPosW.getD (t * 64 + d % 64) Fp2.zero
          else Fp2.zero
      else
        Array.ofFn fun idx : Fin (2 ^ 17) =>
          wordGF (ropeS k (decide (idx.val / 1024 < k.tokens)) (idx.val / 1024) (idx.val % 128))
    else #[]
  else if s = 17 then
    if i = 0 then
      Array.ofFn fun idx : Fin (2 ^ 19) =>
        if idx.val % 128 ≤ idx.val % 16384 / 128 then Fp2.one else Fp2.zero
    else #[]
  else if s = 18 then
    if i = 0 then
      let wG := Array.ofFn fun j : Fin 16384 =>
        if j.val < k.hidden then wordGF (zint k.groupIds j.val) else Fp2.zero
      Array.ofFn fun idx : Fin (2 ^ 21) =>
        if idx.val / 16384 < k.tokens then wG.getD (idx.val % 16384) Fp2.zero else Fp2.zero
    else if i = 1 then
      Array.ofFn fun idx : Fin (2 ^ 21) =>
        if idx.val / 16384 < k.tokens ∧ idx.val % 16384 < k.hidden then Fp2.one else Fp2.zero
    else #[]
  else if s = 19 then
    let b := k.beta
    let g := k.gamma
    let exp := expF k
    let act := actF k
    let nG := k.ng
    if i < 16 then
      if i = 0 then
        Array.ofFn fun idx : Fin (2 ^ 14) =>
          foldWd b g ⟨((idx.val % 256 : ℕ) : GF), ((tagW 8 : ℕ) : GF), 0, 0⟩
      else if i = 1 then
        let eT := Array.ofFn fun j : Fin 256 =>
          foldWd b g ⟨((j.val : ℕ) : GF), ((tagExp : ℕ) : GF), ((exp (j.val : ℤ) : ℤ) : GF), 0⟩
        Array.ofFn fun idx : Fin (2 ^ 14) => eT.getD (idx.val % 256) Fp2.zero
      else if i = 2 then
        let lim := nG * 4096
        let padW := foldWd b g ⟨((2048 : ℕ) : GF), ((tagAct : ℕ) : GF), ((act 0 ((2048 : ℕ) : ℤ) : ℤ) : GF), ((0 : ℕ) : GF)⟩
        Array.ofFn fun idx : Fin (2 ^ 14) =>
          if idx.val < lim then
            foldWd b g ⟨((idx.val % 4096 : ℕ) : GF), ((tagAct : ℕ) : GF),
              ((act (idx.val / 4096) ((idx.val % 4096 : ℕ) : ℤ) : ℤ) : GF), ((idx.val / 4096 : ℕ) : GF)⟩
          else padW
      else
        let sOff := (tabSubS c0).getD (i - 3) 0 * 2 ^ 14
        let sw := supW ((subW c0).getD (i - 3) 0)
        let tg := ((tagW ((subW c0).getD (i - 3) 0) : ℕ) : GF)
        Array.ofFn fun idx : Fin (2 ^ 14) =>
          foldWd b g ⟨((sOff + idx.val % sw : ℕ) : GF), tg, 0, 0⟩
    else if i < 25 then
      let gIx := i - 16
      let lim :=
        if gIx = 0 then 256
        else if gIx = 1 then nG * 4096
        else supW ((subW c0).getD (tabNarrowU1.getD (gIx - 2) 0) 0)
      Array.ofFn fun idx : Fin (2 ^ 14) => if idx.val < lim then Fp2.one else Fp2.zero
    else #[]
  else if s = 20 then
    if i = 0 then Array.ofFn fun _ : Fin (2 ^ 14) => Fp2.one else #[]
  else #[]

/-- **Master soundness bridge for `T-X1`**: for every non-fold slot `s ∉ {5,6,7,10,11,12,13}` and
every table index `i`, `(fastTabU1 k s i).toList` is **identical** to `pubsU1F (natFU1 k) (expF k)
(actF k) k.ng s (histC k) dr i` (and hence, by `pubsU1_pubsU1F`, to `Tab.pubsU1 Pb Lay B k.ng`). -/
theorem fastTabU1_eq (k : Corp) (s i : ℕ) (dr : List Fp2)
    (hs : s ≠ 5 ∧ s ≠ 6 ∧ s ≠ 7 ∧ s ≠ 10 ∧ s ≠ 11 ∧ s ≠ 12 ∧ s ≠ 13) :
    (fastTabU1 k s i).toList = pubsU1F (natFU1 k) (expF k) (actF k) k.ng s (histC k) dr i := by
  rcases hs with ⟨h5, h6, h7, h10, h11, h12, h13⟩
  by_cases h01 : s = 0 ∨ s = 1
  · unfold fastTabU1 pubsU1F
    rw [ite_eq_left h01, ite_eq_left h01]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      refine eq_cubeTab (n := 19) _ _ fun idx => ?_
      simp only [natFU1]
      obtain ⟨hd1, hd2⟩ := splitD_ix idx.val idx.isLt
      rw [hd1, hd2, wordGF_ite_one_zero]
    · simp only [hi, ↓reduceIte]
  · by_cases h4 : s = 4
    · subst h4
      unfold fastTabU1 pubsU1F
      simp only [show ¬(4 = 0 ∨ 4 = 1) by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, ite_eq_left hi]
        refine eq_cubeTab (n := 19) _ _ fun idx => ?_
        simp only [natFU1]
        obtain ⟨hs1, hs2⟩ := splitS_ix idx.val idx.isLt
        rw [hs1, hs2, wordGF_ite_one_zero]
      · simp only [hi, ↓reduceIte]
    · by_cases h14 : s = 14
      · subst h14
        unfold fastTabU1 pubsU1F
        simp only [show ¬(14 = 0 ∨ 14 = 1) by decide, show (14 : ℕ) ≠ 3 by decide,
          show (14 : ℕ) ≠ 4 by decide, show (14 : ℕ) ≠ 5 by decide, show (14 : ℕ) ≠ 6 by decide,
          show (14 : ℕ) ≠ 7 by decide, show (14 : ℕ) ≠ 10 by decide, show (14 : ℕ) ≠ 11 by decide,
          show (14 : ℕ) ≠ 12 by decide, show (14 : ℕ) ≠ 13 by decide, ↓reduceIte]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte]
          refine eq_cubeTab (n := 19) _ _ fun idx => ?_
          simp only [natFU1]
          obtain ⟨_, hd2⟩ := splitD_ix idx.val idx.isLt
          rw [getD_ofFn _ _ (Nat.mod_lt _ (by norm_num)), hd2]
        · by_cases hi1 : i = 1
          · subst hi1
            simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            refine eq_cubeTab (n := 19) _ _ fun idx => ?_
            simp only [natFU1]
            obtain ⟨_, hd2⟩ := splitD_ix idx.val idx.isLt
            rw [getD_ofFn _ _ (Nat.mod_lt _ (by norm_num)), hd2]
          · by_cases hi2 : i = 2
            · subst hi2
              simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              refine eq_cubeTab (n := 19) _ _ fun idx => ?_
              simp only [natFU1]
              obtain ⟨hd1, hd2⟩ := splitD_ix idx.val idx.isLt
              rw [hd1, hd2, wordGF_ite_one_zero]
            · simp only [hi0, hi1, hi2, ↓reduceIte]
      · by_cases h15 : s = 15
        · subst h15
          unfold fastTabU1 pubsU1F
          simp only [show ¬(15 = 0 ∨ 15 = 1) by decide, show (15 : ℕ) ≠ 3 by decide,
            show (15 : ℕ) ≠ 4 by decide, show (15 : ℕ) ≠ 5 by decide, show (15 : ℕ) ≠ 6 by decide,
            show (15 : ℕ) ≠ 7 by decide, show (15 : ℕ) ≠ 10 by decide, show (15 : ℕ) ≠ 11 by decide,
            show (15 : ℕ) ≠ 12 by decide, show (15 : ℕ) ≠ 13 by decide, show (15 : ℕ) ≠ 14 by decide,
            ↓reduceIte]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte]
            by_cases hhd : k.headDim = 128
            · rw [ite_eq_left hhd]
              refine eq_cubeTab (n := 19) _ _ fun idx => ?_
              simp only [natFU1]
              obtain ⟨hq1, hq2, hq3⟩ := splitQ_ix idx.val idx.isLt
              rw [hq1, hq2, hq3]
              unfold ropeC
              rw [hhd]
              have hlt8 : idx.val / 4096 * 64 + idx.val % 64 < 8192 := by have := idx.isLt; omega
              have hmod : idx.val % 128 % 64 = idx.val % 64 := by omega
              by_cases hlv : (decide (idx.val / 4096 < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1) = true
              · simp only [hlv, ↓reduceIte, getD_ofFn _ _ hlt8, hmod]
              · simp only [hlv, Bool.false_eq_true, ↓reduceIte, wordGF_zero]
            · rw [ite_eq_right hhd]
              refine eq_cubeTab (n := 19) _ _ fun idx => ?_
              simp only [natFU1]
              obtain ⟨hq1, hq2, hq3⟩ := splitQ_ix idx.val idx.isLt
              rw [hq1, hq2, hq3]
          · by_cases hi1 : i = 1
            · subst hi1
              simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
              by_cases hhd : k.headDim = 128
              · rw [ite_eq_left hhd]
                refine eq_cubeTab (n := 19) _ _ fun idx => ?_
                simp only [natFU1]
                obtain ⟨hq1, hq2, hq3⟩ := splitQ_ix idx.val idx.isLt
                rw [hq1, hq2, hq3]
                unfold ropeS
                rw [hhd]
                by_cases hlv : (decide (idx.val / 4096 < k.tokens) && k.trueSlot.getD (idx.val % 4096 / 128) 0 == 1) = true
                · simp only [hlv, ↓reduceIte]
                  by_cases hd64 : idx.val % 128 < 64
                  · have hlt8 : idx.val / 4096 * 64 + idx.val % 128 < 8192 := by have := idx.isLt; omega
                    have hmod : idx.val % 128 % 64 = idx.val % 128 := by omega
                    simp only [hd64, ↓reduceIte, getD_ofFn _ _ hlt8, hmod]
                  · have hlt8 : idx.val / 4096 * 64 + idx.val % 128 % 64 < 8192 := by have := idx.isLt; omega
                    simp only [hd64, ↓reduceIte, getD_ofFn _ _ hlt8]
                · simp only [hlv, Bool.false_eq_true, ↓reduceIte, wordGF_zero]
              · rw [ite_eq_right hhd]
                refine eq_cubeTab (n := 19) _ _ fun idx => ?_
                simp only [natFU1]
                obtain ⟨hq1, hq2, hq3⟩ := splitQ_ix idx.val idx.isLt
                rw [hq1, hq2, hq3]
            · simp only [hi0, hi1, ↓reduceIte]
        · by_cases h16 : s = 16
          · subst h16
            unfold fastTabU1 pubsU1F
            simp only [show ¬(16 = 0 ∨ 16 = 1) by decide, show (16 : ℕ) ≠ 3 by decide,
              show (16 : ℕ) ≠ 4 by decide, show (16 : ℕ) ≠ 5 by decide, show (16 : ℕ) ≠ 6 by decide,
              show (16 : ℕ) ≠ 7 by decide, show (16 : ℕ) ≠ 10 by decide, show (16 : ℕ) ≠ 11 by decide,
              show (16 : ℕ) ≠ 12 by decide, show (16 : ℕ) ≠ 13 by decide, show (16 : ℕ) ≠ 14 by decide,
              show (16 : ℕ) ≠ 15 by decide, ↓reduceIte]
            by_cases hi0 : i = 0
            · subst hi0
              simp only [↓reduceIte]
              by_cases hhd : k.headDim = 128
              · rw [ite_eq_left hhd]
                refine eq_cubeTab (n := 17) _ _ fun idx => ?_
                simp only [natFU1]
                obtain ⟨hk1, hk2⟩ := splitK_ix idx.val idx.isLt
                rw [hk1, hk2]
                unfold ropeC
                rw [hhd]
                have hlt8 : idx.val / 1024 * 64 + idx.val % 64 < 8192 := by have := idx.isLt; omega
                have hmod : idx.val % 128 % 64 = idx.val % 64 := by omega
                by_cases hlv : decide (idx.val / 1024 < k.tokens) = true
                · simp only [hlv, ↓reduceIte, getD_ofFn _ _ hlt8, hmod]
                · simp only [hlv, Bool.false_eq_true, ↓reduceIte, wordGF_zero]
              · rw [ite_eq_right hhd]
                refine eq_cubeTab (n := 17) _ _ fun idx => ?_
                simp only [natFU1]
                obtain ⟨hk1, hk2⟩ := splitK_ix idx.val idx.isLt
                rw [hk1, hk2]
            · by_cases hi1 : i = 1
              · subst hi1
                simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
                by_cases hhd : k.headDim = 128
                · rw [ite_eq_left hhd]
                  refine eq_cubeTab (n := 17) _ _ fun idx => ?_
                  simp only [natFU1]
                  obtain ⟨hk1, hk2⟩ := splitK_ix idx.val idx.isLt
                  rw [hk1, hk2]
                  unfold ropeS
                  rw [hhd]
                  by_cases hlv : decide (idx.val / 1024 < k.tokens) = true
                  · simp only [hlv, ↓reduceIte]
                    by_cases hd64 : idx.val % 128 < 64
                    · have hlt8 : idx.val / 1024 * 64 + idx.val % 128 < 8192 := by have := idx.isLt; omega
                      have hmod : idx.val % 128 % 64 = idx.val % 128 := by omega
                      simp only [hd64, ↓reduceIte, getD_ofFn _ _ hlt8, hmod]
                    · have hlt8 : idx.val / 1024 * 64 + idx.val % 128 % 64 < 8192 := by have := idx.isLt; omega
                      simp only [hd64, ↓reduceIte, getD_ofFn _ _ hlt8]
                  · simp only [hlv, Bool.false_eq_true, ↓reduceIte, wordGF_zero]
                · rw [ite_eq_right hhd]
                  refine eq_cubeTab (n := 17) _ _ fun idx => ?_
                  simp only [natFU1]
                  obtain ⟨hk1, hk2⟩ := splitK_ix idx.val idx.isLt
                  rw [hk1, hk2]
              · simp only [hi0, hi1, ↓reduceIte]
          · by_cases h17 : s = 17
            · subst h17
              unfold fastTabU1 pubsU1F
              simp only [show ¬(17 = 0 ∨ 17 = 1) by decide, show (17 : ℕ) ≠ 3 by decide,
                show (17 : ℕ) ≠ 4 by decide, show (17 : ℕ) ≠ 5 by decide, show (17 : ℕ) ≠ 6 by decide,
                show (17 : ℕ) ≠ 7 by decide, show (17 : ℕ) ≠ 10 by decide, show (17 : ℕ) ≠ 11 by decide,
                show (17 : ℕ) ≠ 12 by decide, show (17 : ℕ) ≠ 13 by decide, show (17 : ℕ) ≠ 14 by decide,
                show (17 : ℕ) ≠ 15 by decide, show (17 : ℕ) ≠ 16 by decide, ↓reduceIte]
              by_cases hi : i = 0
              · rw [ite_eq_left hi, ite_eq_left hi]
                refine eq_cubeTab (n := 19) _ _ fun idx => ?_
                simp only [natFU1]
                obtain ⟨hs1, hs2⟩ := splitS_ix idx.val idx.isLt
                rw [hs1, hs2, wordGF_ite_one_zero]
              · simp only [hi, ↓reduceIte]
            · by_cases h18 : s = 18
              · subst h18
                unfold fastTabU1 pubsU1F
                simp only [show ¬(18 = 0 ∨ 18 = 1) by decide, show (18 : ℕ) ≠ 3 by decide,
                  show (18 : ℕ) ≠ 4 by decide, show (18 : ℕ) ≠ 5 by decide, show (18 : ℕ) ≠ 6 by decide,
                  show (18 : ℕ) ≠ 7 by decide, show (18 : ℕ) ≠ 10 by decide, show (18 : ℕ) ≠ 11 by decide,
                  show (18 : ℕ) ≠ 12 by decide, show (18 : ℕ) ≠ 13 by decide, show (18 : ℕ) ≠ 14 by decide,
                  show (18 : ℕ) ≠ 15 by decide, show (18 : ℕ) ≠ 16 by decide, show (18 : ℕ) ≠ 17 by decide,
                  ↓reduceIte]
                by_cases hi0 : i = 0
                · subst hi0
                  simp only [↓reduceIte]
                  refine eq_cubeTab (n := 21) _ _ fun idx => ?_
                  simp only [natFU1]
                  obtain ⟨hf1, hf2⟩ := splitF_ix idx.val idx.isLt
                  rw [hf1, hf2]
                  by_cases ht : idx.val / 16384 < k.tokens
                  · rw [ite_eq_left ht, getD_ofFn _ _ (Nat.mod_lt _ (by norm_num))]
                    by_cases hh : idx.val % 16384 < k.hidden
                    · simp [ht, hh]
                    · simp [ht, hh, wordGF_zero]
                  · simp [ht, wordGF_zero]
                · by_cases hi1 : i = 1
                  · subst hi1
                    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
                    refine eq_cubeTab (n := 21) _ _ fun idx => ?_
                    simp only [natFU1]
                    obtain ⟨hf1, hf2⟩ := splitF_ix idx.val idx.isLt
                    rw [hf1, hf2, wordGF_ite_one_zero]
                  · simp only [hi0, hi1, ↓reduceIte]
              · -- Remaining cases: lookup slots `3, 19, 20` and empty slots `2, 8, 9, 21, 22, ...`
                unfold pubsU1F
                simp only [h01, h4, h5, h6, h7, h10, h11, h12, h13, h14, h15, h16, h17, h18, ↓reduceIte]
                by_cases h3 : s = 3
                · subst h3
                  unfold fastTabU1 restEU1
                  simp only [show ¬(3 = 0 ∨ 3 = 1) by decide, ↓reduceIte]
                  by_cases hi : i = 0
                  · rw [ite_eq_left hi, ite_eq_left hi]
                    refine eq_cubeTab (n := 14) _ _ fun idx => ?_
                    change (if idx.val / 128 < 9 then Fp2.one else Fp2.zero)
                      = wordGF (if msbIndex 14 (msbBits 14 idx.val) / 128 < 9 then 1 else 0)
                    rw [msbIndex_msbBits 14 idx.val idx.isLt, wordGF_ite_one_zero]
                  · simp only [hi, ↓reduceIte]
                · by_cases h19 : s = 19
                  · subst h19
                    unfold fastTabU1 restEU1
                    simp only [show ¬(19 = 0 ∨ 19 = 1) by decide, show (19 : ℕ) ≠ 3 by decide,
                      show (19 : ℕ) ≠ 4 by decide, show (19 : ℕ) ≠ 14 by decide,
                      show (19 : ℕ) ≠ 15 by decide, show (19 : ℕ) ≠ 16 by decide,
                      show (19 : ℕ) ≠ 17 by decide, show (19 : ℕ) ≠ 18 by decide, ↓reduceIte, histC]
                    by_cases hi16 : i < 16
                    · rw [ite_eq_left hi16, ite_eq_left hi16]
                      by_cases hi0 : i = 0
                      · subst hi0
                        simp only [↓reduceIte]
                        exact eq_map_range _ _ fun _ => rfl
                      · by_cases hi1 : i = 1
                        · subst hi1
                          simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
                          refine eq_map_range _ _ fun idx => ?_
                          rw [getD_ofFn _ _ (Nat.mod_lt _ (by norm_num))]
                          rfl
                        · by_cases hi2 : i = 2
                          · subst hi2
                            simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
                            refine eq_map_range _ _ fun idx => ?_
                            unfold tabTupEU1
                            simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
                            by_cases hlt : idx.val < k.ng * 4096 <;> simp [hlt]
                          · simp only [hi0, hi1, hi2, ↓reduceIte]
                            refine eq_map_range _ _ fun idx => ?_
                            unfold tabTupEU1
                            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2]
                    · rw [ite_eq_right hi16, ite_eq_right hi16]
                      by_cases hi25 : i < 25
                      · rw [ite_eq_left hi25, ite_eq_left hi25]
                        refine eq_cubeTab (n := 14) _ _ fun idx => ?_
                        unfold gateTabU1
                        rw [msbIndex_msbBits 14 idx.val idx.isLt]
                        by_cases hg0 : i - 16 = 0
                        · simp [hg0, wordGF_ite_one_zero]
                        · by_cases hg1 : i - 16 = 1
                          · simp [hg1, wordGF_ite_one_zero]
                          · simp [hg0, hg1, wordGF_ite_one_zero]
                      · simp only [hi25, ↓reduceIte]
                  · by_cases h20 : s = 20
                    · subst h20
                      unfold fastTabU1 restEU1
                      simp only [show ¬(20 = 0 ∨ 20 = 1) by decide, show (20 : ℕ) ≠ 3 by decide,
                        show (20 : ℕ) ≠ 4 by decide, show (20 : ℕ) ≠ 14 by decide,
                        show (20 : ℕ) ≠ 15 by decide, show (20 : ℕ) ≠ 16 by decide,
                        show (20 : ℕ) ≠ 17 by decide, show (20 : ℕ) ≠ 18 by decide,
                        show (20 : ℕ) ≠ 19 by decide, ↓reduceIte]
                      by_cases hi : i = 0
                      · rw [ite_eq_left hi, ite_eq_left hi]
                        exact eq_cubeTab (n := 14) _ _ fun _ => wordGF_one.symm
                      · simp only [hi, ↓reduceIte]
                    · unfold fastTabU1 restEU1
                      simp only [h01, h3, h4, h14, h15, h16, h17, h18, h19, h20, ↓reduceIte]

/-- **Direct corollary in terms of `Tab.pubsU1 Pb Lay B k.ng`**: whenever `ofBU1 B = natFU1 k`,
`Pb.exp = expF k`, and `Pb.act = actF k`, `(fastTabU1 k s i).toList` IS `Tab.pubsU1 Pb Lay B k.ng s
(histC k) dr i`. -/
theorem fastTabU1_eq_pubsU1 {S : ZK60.Block.BlockShape} (Pb : ZK60.Block.BlockPublic S)
    (Lay : ZK60.Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : ZK60.Layout.W16Pub S Pb Lay) (k : Corp)
    (hB : ofBU1 B = natFU1 k) (hexp : Pb.exp = expF k) (hact : Pb.act = actF k)
    (s i : ℕ) (dr : List Fp2)
    (hs : s ≠ 5 ∧ s ≠ 6 ∧ s ≠ 7 ∧ s ≠ 10 ∧ s ≠ 11 ∧ s ≠ 12 ∧ s ≠ 13) :
    (fastTabU1 k s i).toList = pubsU1 Pb Lay B k.ng s (histC k) dr i := by
  rw [pubsU1_pubsU1F, hB, hexp, hact]
  exact fastTabU1_eq k s i dr hs

/-! ## 5. Keys, checks, explicit pad-tail & `nG` checks, and negative controls -/

/-- All 40 non-fold public tables of `W16R2_SHIELD_T128_H24` (`slots 0..=4` and `14..=20`). -/
def nonFoldKeys : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (3, 0), (4, 0),
   (14, 0), (14, 1), (14, 2),
   (15, 0), (15, 1),
   (16, 0), (16, 1),
   (17, 0),
   (18, 0), (18, 1)]
  ++ (List.range 25).map (fun i => (19, i))
  ++ [(20, 0)]

def foldSlots : List ℕ := [5, 6, 7, 10, 11, 12, 13]

def shieldL? (c : Corp) : Option ShieldLayer := shieldExportU1[c.layer]?

/-- Expected slot kind directly from Lean's `ZK60.Exec.Slot.W16R2.kindOf`. -/
def expectedKind (s : ℕ) : String :=
  match ZK60.Exec.Slot.W16R2.kindOf s with
  | .priv => "private"
  | .standalone => "standalone"
  | .host => "host"

structure LTab where
  key : ℕ × ℕ
  vals : Array Fp2
  fp1 : Fp2
  fp2 : Fp2

def leanTab (k : Corp) (key : ℕ × ℕ) : LTab :=
  let v := fastTabU1 k key.1 key.2
  ⟨key, v, fprintA v k.rho1, fprintA v k.rho2⟩

def leanFold (k : Corp) (s : ℕ) : List Fp2 :=
  let e := (eqTableMsb (foldDrawsU1 s (drawsOf k s))).toArray
  let idx := ((k.fsamples.find? (·.1 == s)).map (·.2.1)).getD []
  idx.map (fastFoldSampleU1 k s e)

structure St where
  ok : ℕ := 0
  fail : ℕ := 0
  msgs : Array String := #[]
  kinds : List (String × ℕ) := []

def bump : List (String × ℕ) → String → List (String × ℕ)
  | [], k => [(k, 1)]
  | (k', n) :: rest, k => if k' = k then (k', n + 1) :: rest else (k', n) :: bump rest k

def St.check (s : St) (kind : String) (b : Bool) (msg : String) : St :=
  let s := { s with kinds := bump s.kinds kind }
  if b then { s with ok := s.ok + 1 }
  else { s with fail := s.fail + 1, msgs := if s.msgs.size < 60 then s.msgs.push s!"[{kind}] {msg.take 400}" else s.msgs }

def firstDiff (a b : Array Fp2) : Option ℕ := Id.run do
  if a.size ≠ b.size then return some (min a.size b.size)
  for i in [0 : a.size] do
    if a.getD i Fp2.zero != b.getD i Fp2.zero then return some i
  return none

def tabChecks (st : St) (tag : String) (r : PubRec) (full : Option (Array Fp2)) (t : LTab) : St := Id.run do
  let mut st := st
  st := st.check "length" (r.n == t.vals.size) s!"{tag}: code {r.n}, Lean {t.vals.size}"
  st := st.check "fingerprint" (r.fp1 == t.fp1) s!"{tag}: rho1 code {w2 r.fp1}, Lean {w2 t.fp1}"
  st := st.check "fingerprint" (r.fp2 == t.fp2) s!"{tag}: rho2 code {w2 r.fp2}, Lean {w2 t.fp2}"
  let e := min 64 t.vals.size
  st := st.check "ends" (r.head == (t.vals.extract 0 e).toList) s!"{tag}: head"
  st := st.check "ends" (r.tail == (t.vals.extract (t.vals.size - e) t.vals.size).toList) s!"{tag}: tail"
  match full with
  | none => pure ()
  | some v =>
    if v == t.vals then
      st := st.check "entries" true ""
    else
      let i := (firstDiff v t.vals).getD 0
      st := st.check "entries" false
        s!"{tag}: first difference at {i}: code {w2 (v.getD i Fp2.zero)}, Lean {w2 (t.vals.getD i Fp2.zero)}"
  return st

def shieldShapeNums : List ℕ := [128, 3072, 9216, 32, 128, 8, 128, 4096, 16384, 32, 4096]

/-- Direct pad-tail audit on full exported tables (zero `%` tight loops; when `onlyKeys = none`,
checks all 9 padded full tables = `6,848,512` entries; during negative controls after the positive
run passes, restricts full-array rescans to `onlyKeys` touched by that control). -/
def checkFullPad (st : St) (c : Corp) (onlyKeys : Option (List (ℕ × ℕ)) := none) : St := Id.run do
  let mut st := st
  if c.full.isEmpty then return st
  let wantKey (s i : ℕ) : Bool :=
    match onlyKeys with
    | none => true
    | some ks => ks.contains (s, i)
  let findFull (s i : ℕ) : Option (Array Fp2) :=
    (c.full.find? (fun q => q.1 == s ∧ q.2.1 == i)).map (·.2.2)
  -- (14, 0) gamma_a & (14, 1) gamma_m: 1,024 tail of every 4,096 row (`[3072..4096)`) == 0
  for (ii, nm) in [(0, "gamma_a"), (1, "gamma_m")] do
    if wantKey 14 ii then
      match findFull 14 ii with
      | none => st := st.check "pad_tables" false s!"missing FULL 14 {ii} ({nm})"
      | some v =>
        let mut ok := v.size == 524288
        if ok then
          for t in [0 : 128] do
            let base := t * 4096
            for j in [3072 : 4096] do
              if v.getD (base + j) Fp2.zero != Fp2.zero then ok := false
        st := st.check "pad_tables" ok s!"(14, {ii}) {nm}: nonzero pad entry at idx % 4096 ≥ 3072"
  -- (0, 0), (1, 0), (14, 2) supp(D): 1 on `[0..3072)`, 0 on all 131,072 pad entries `[3072..4096)`
  for (si, ii) in [(0, 0), (1, 0), (14, 2)] do
    if wantKey si ii then
      match findFull si ii with
      | none => st := st.check "pad_tables" false s!"missing FULL {si} {ii} (supp(D))"
      | some v =>
        let mut ok := v.size == 524288
        if ok then
          for t in [0 : 128] do
            let base := t * 4096
            for j in [0 : 3072] do
              if v.getD (base + j) Fp2.zero != Fp2.one then ok := false
            for j in [3072 : 4096] do
              if v.getD (base + j) Fp2.zero != Fp2.zero then ok := false
        st := st.check "pad_tables" ok s!"({si}, {ii}) supp(D) pad/live mismatch"
  -- (18, 0) group_col: 7,168 tail of every 16,384 row (`[9216..16384)`) == 0
  if wantKey 18 0 then
    match findFull 18 0 with
    | none => st := st.check "pad_tables" false "missing FULL 18 0 (group_col)"
    | some v =>
      let mut ok := v.size == 2097152
      if ok then
        for t in [0 : 128] do
          let base := t * 16384
          for j in [9216 : 16384] do
            if v.getD (base + j) Fp2.zero != Fp2.zero then ok := false
      st := st.check "pad_tables" ok "(18, 0) group_col: nonzero pad entry at idx % 16384 ≥ 9216"
  -- (18, 1) supp(F): 1 on `[0..9216)`, 0 on all 917,504 pad entries `[9216..16384)`
  if wantKey 18 1 then
    match findFull 18 1 with
    | none => st := st.check "pad_tables" false "missing FULL 18 1 (supp(F))"
    | some v =>
      let mut ok := v.size == 2097152
      if ok then
        for t in [0 : 128] do
          let base := t * 16384
          for j in [0 : 9216] do
            if v.getD (base + j) Fp2.zero != Fp2.one then ok := false
          for j in [9216 : 16384] do
            if v.getD (base + j) Fp2.zero != Fp2.zero then ok := false
      st := st.check "pad_tables" ok "(18, 1) supp(F) pad/live mismatch"
  -- (3, 0) supp(L): 1 on `[0..1152)`, 0 on `[1152..16384)`
  if wantKey 3 0 then
    match findFull 3 0 with
    | none => st := st.check "pad_tables" false "missing FULL 3 0 (supp(L))"
    | some v =>
      let mut ok := v.size == 16384
      if ok then
        for idx in [0 : 1152] do
          if v.getD idx Fp2.zero != Fp2.one then ok := false
        for idx in [1152 : 16384] do
          if v.getD idx Fp2.zero != Fp2.zero then ok := false
      st := st.check "pad_tables" ok "(3, 0) supp(L) pad/live mismatch"
  -- (19, 17) ACT support: 1 on `[0..ng*4096)`, 0 on `[ng*4096..16384)`
  if wantKey 19 17 then
    match findFull 19 17 with
    | none => st := st.check "pad_tables" false "missing FULL 19 17 (ACT support)"
    | some v =>
      let mut ok := v.size == 16384
      let lim := min (c.ng * 4096) 16384
      if ok then
        for idx in [0 : lim] do
          if v.getD idx Fp2.zero != Fp2.one then ok := false
        for idx in [lim : 16384] do
          if v.getD idx Fp2.zero != Fp2.zero then ok := false
      st := st.check "pad_tables" ok "(19, 17) ACT support pad/live mismatch"
  return st

def checkAll (c : Corp) (lt : List LTab) (lf : List (ℕ × List Fp2))
    (onlyFullKeys : Option (List (ℕ × ℕ)) := none) : St := Id.run do
  let mut st : St := {}
  let sh := c0.sh
  st := st.check "parse" c.bad.isEmpty s!"unparsed lines: {c.bad}"
  st := st.check "header" (c.nSlots == ZK60.Exec.Slot.W16R2.nSlots ∧ c.logCols == c0.logCols
      ∧ c.name == "W16R2_SHIELD_T128_H24")
    s!"{c.name}: slots {c.nSlots}, log_cols {c.logCols}"

  -- 1. Layer calibration & `nG == L.nG` (`RunShapeShieldU1.shieldExportU1`)
  match shieldL? c with
  | none => st := st.check "layer_u1" false s!"layer {c.layer} out of range 0..25"
  | some L =>
    st := st.check "layer_u1" (c.gate == L.gate) s!"layer {c.layer}: code gate {c.gate} != Lean {L.gate}"
    st := st.check "layer_u1" (c.ng == L.nG ∧ c.ngHdr == L.nG)
      s!"layer {c.layer}: code nG ({c.ng}, hdr {c.ngHdr}) != shieldExportU1 nG ({L.nG})"
    -- Slot schedule table counts against `DefW16.progW16 (cfgU1 L.cnA L.cnM) 0 0`
    let prog := progW16 (cfgU1 L.cnA L.cnM) 0 0
    for s in List.range c.nSlots do
      let sl := prog.getD s SlotS.empty
      let np := (sl.tabs.filter fun t => match t with | .pub _ => true | _ => false).length
      let code := (c.slots.find? fun q => q.1 == s).getD (0, 0, 0)
      st := st.check "slots" (code.2.1 == sl.tabs.length ∧ code.2.2 == np)
        s!"slot {s}: code {code.2.1} tables / {code.2.2} public, Lean {sl.tabs.length} / {np}"

  -- 2. Shape, cube widths, public array sizes, `ACT[g][2048] == 0`, and `groupIds` range/onto
  st := st.check "shape" (c.shape == shieldShapeNums) s!"shape {c.shape}"
  st := st.check "widths" (c.tPad == 2 ^ sh.lt ∧ c.dPad == 2 ^ sh.ld ∧ c.fPad == 2 ^ sh.lf ∧ c.hPad == 2 ^ sh.lh
      ∧ c.qPad == 2 ^ sh.lq ∧ c.headDim == 2 ^ sh.ldh ∧ c.kvHeads == 2 ^ sh.lkv ∧ c.tokens == c.tPad
      ∧ c.qHeads == c.hPad ∧ c.lSize == 2 ^ sh.logs .L)
    s!"shape {c.shape}, L size {c.lSize}"
  st := st.check "data" (c.gamA.size == c.dPad ∧ c.gamM.size == c.dPad ∧ c.groupIds.size == c.hidden
      ∧ c.ropeCos.size == c.tokens * (c.headDim / 2) ∧ c.ropeSin.size == c.tokens * (c.headDim / 2)
      ∧ c.trueSlot.size == c.hPad ∧ c.coef.length == 7
      ∧ 256 ≤ c.expLen ∧ c.exp.size == 256
      ∧ 1 ≤ c.ng ∧ c.ng ≤ 4 ∧ c.act.size == c.ng
      ∧ (c.act.all fun t => t.size == 4096 && t.getD 2048 1 == 0)
      ∧ (c.groupIds.all fun g => 0 ≤ g && g < (c.ng : ℤ))
      ∧ ((List.range c.ng).all fun g => c.groupIds.any (· == (g : ℤ))))
    "public data lengths, ACT[2048]==0, or groupIds coverage failed"

  -- 3. Stored pad tails (`gamma_a[3072..4096) == 0`, `gamma_m[3072..4096) == 0`, onto `trueSlot`, `WCOL` pads)
  let gamAPadZero := (List.range (c.dPad - c.width)).all fun j => c.gamA.getD (c.width + j) 1 == 0
  let gamMPadZero := (List.range (c.dPad - c.width)).all fun j => c.gamM.getD (c.width + j) 1 == 0
  st := st.check "pad_stored" gamAPadZero "stored gamma_a[3072..4096) has a nonzero pad entry"
  st := st.check "pad_stored" gamMPadZero "stored gamma_m[3072..4096) has a nonzero pad entry"
  st := st.check "pad_stored" (c.trueSlot.all (· == 1) ∧ c.headSlot == Array.range 32)
    "headSlot / trueSlot not onto 0..31"
  if !c.wcols.isEmpty then
    for (nm, k, _, v) in c.wcols do
      let padded :=
        if nm == "Q" ∨ nm == "K" ∨ nm == "V" then decide (c.width ≤ k)
        else if nm == "G" ∨ nm == "U" then decide (c.width ≤ k / c.fPad)
        else if nm == "D" then decide (c.hidden ≤ k / c.dPad) else false
      if padded then
        st := st.check "pad_stored" (v.all (· == 0)) s!"W{nm} column at {k}: padded input weight is nonzero"

  -- 4. Slot kinds (`SLOT_KINDS`) across all 23 slots
  st := st.check "kinds" (c.kinds.size == c.nSlots) s!"kinds count {c.kinds.size}"
  for s in List.range c.nSlots do
    st := st.check "kinds" (c.kinds.getD s "" == expectedKind s)
      s!"slot {s}: code kind {c.kinds.getD s ""}, expected {expectedKind s}"

  -- 5. All 40 non-fold public tables (`pubsR13 c0` host half + `restU1` lookup half)
  st := st.check "tables" (c.pubs.size == nonFoldKeys.length)
    s!"public tables {c.pubs.size} vs {nonFoldKeys.length}"
  for t in lt do
    match c.pubs.find? (fun r => r.s == t.key.1 ∧ r.i == t.key.2) with
    | none => st := st.check "tables" false s!"slot {t.key.1} table {t.key.2}: missing from corpus"
    | some r =>
      let doFull := match onlyFullKeys with | none => true | some ks => ks.contains t.key
      let full := if doFull then (c.full.find? (fun q => q.1 == t.key.1 ∧ q.2.1 == t.key.2)).map (·.2.2) else none
      st := tabChecks st s!"slot {t.key.1} table {t.key.2}" r full t

  -- 6. Direct full-table pad checks (`pad_tables`, when `FULL` is present)
  st := checkFullPad st c onlyFullKeys

  -- 7. Sampled fold checks on all 7 matmul fold slots (`FSAMPLE` + `WCOL` in `FULL`)
  st := st.check "fold_samples" (c.fsamples.size == foldSlots.length)
    s!"{c.fsamples.size} sampled folds vs {foldSlots.length}"
  if !c.wcols.isEmpty then
    for (s, idxs, vs) in c.fsamples.toList do
      let ln := (lf.find? (·.1 == s)).map (·.2) |>.getD []
      st := st.check "fold_samples" (idxs.all (· < 2 ^ foldMU1 s) ∧ ln.length == vs.length)
        s!"slot {s}: sampled indices"
      for ((i, v), w) in (idxs.zip vs).zip ln do
        st := st.check "fold_samples" (v == w) s!"slot {s} entry {i}: code {w2 v}, Lean {w2 w}"

  -- 8. LogUp sum claim (`DefW16.logupSumW16 c0`)
  let lc := logupSumW16 c0
  st := st.check "sum_claim" (2 * (hDoms c0).length == lc.parts.length ∧ c.sumN == lc.parts.length
      ∧ c.parts.size == lc.parts.length)
    s!"parts: code {c.sumN} / {c.parts.size}, Lean {lc.parts.length}"
  st := st.check "sum_claim" (c.sumVal == lc.value) s!"value: code {w2 c.sumVal}, Lean {w2 lc.value}"
  for (p, j) in lc.parts.zipIdx do
    let q := c.parts.getD j (0, 0, Fp2.zero, [Fp2.zero])
    st := st.check "sum_claim" (q.1 == p.offset ∧ q.2.1 == p.logSize ∧ q.2.2.1 == p.coef ∧ q.2.2.2 == p.point)
      s!"part {j}: code {q.1}:{q.2.1}:{w2 q.2.2.1}:{w2s q.2.2.2} | Lean {p.offset}:{p.logSize}:{w2 p.coef}:{w2s p.point}"

  st := st.check "done" (c.done == some (40, 9617408)) s!"done {c.done}"
  return st

/-! ### Negative controls -/

def setFull (c : Corp) (s i idx : ℕ) : Corp :=
  { c with full := c.full.map fun r =>
      if r.1 == s ∧ r.2.1 == i then (r.1, r.2.1, r.2.2.modify idx (fun x => Fp2.add x Fp2.one)) else r }

def setPubFp (c : Corp) (s i : ℕ) : Corp :=
  { c with pubs := c.pubs.map fun r => if r.s == s ∧ r.i == i then { r with fp1 := Fp2.add r.fp1 Fp2.one } else r }

def modCol (c : Corp) (nm : String) (j : ℕ) : Corp :=
  match c.wcols.findIdx? (·.1 == nm) with
  | none => c
  | some i =>
    let q := c.wcols.getD i ("", 0, 0, #[])
    let v' := q.2.2.2.modify j (· + 1)
    { c with
      wcols := c.wcols.set! i (q.1, q.2.1, q.2.2.1, v'),
      wcolMap := c.wcolMap.insert (q.1, q.2.1) v' }

def modC (c : Corp) (nm : String) (k : ℕ) : Corp :=
  { c with coef := c.coef.map fun q => if q.1 == nm then (q.1, q.2.modify k (· + 1)) else q }

def modDraw (c : Corp) (s k : ℕ) : Corp :=
  { c with draws := c.draws.map fun q => if q.1 == s then (q.1, q.2.modify k (fun x => Fp2.add x Fp2.one)) else q }

def muts (c : Corp) : List (String × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ × Corp) :=
  let full := !c.full.isEmpty
  let hasCols := !c.wcols.isEmpty
  let tabMut (k : ℕ × ℕ) : Corp :=
    if full then setFull c k.1 k.2 1000 else setPubFp c k.1 k.2
  let tableMuts := nonFoldKeys.map fun k =>
    (s!"code table {k}, one entry", [], [k], [], tabMut k)
  let padTableMuts :=
    if full then
      [("code table (14, 0) gamma_a pad tail entry 3500", [], [(14, 0)], [], setFull c 14 0 3500),
       ("code table (14, 1) gamma_m pad tail entry 4095", [], [(14, 1)], [], setFull c 14 1 4095),
       ("code table (18, 0) group_col pad tail entry 12000", [], [(18, 0)], [], setFull c 18 0 12000),
       ("code table (18, 1) supp(F) pad tail entry 16000", [], [(18, 1)], [], setFull c 18 1 16000),
       ("code table (3, 0) supp(L) pad tail entry 1200", [], [(3, 0)], [], setFull c 3 0 1200),
       ("code table (19, 17) ACT gate pad tail entry 15000", [], [(19, 17)], [], setFull c 19 17 15000)]
    else []
  let dataMuts :=
    [("gamma_a[5] (live)", [(14, 0)], [(14, 0)], [], { c with gamA := c.gamA.modify 5 (· + 1) }),
     ("gamma_a[3500] (stored pad tail)", [(14, 0)], [(14, 0)], [], { c with gamA := c.gamA.modify 3500 (· + 1) }),
     ("gamma_m[7] (live)", [(14, 1)], [(14, 1)], [], { c with gamM := c.gamM.modify 7 (· + 1) }),
     ("gamma_m[4095] (stored pad tail)", [(14, 1)], [(14, 1)], [], { c with gamM := c.gamM.modify 4095 (· + 1) }),
     ("rope_cos[3]", [(15, 0), (16, 0)], [(15, 0), (16, 0)], [], { c with ropeCos := c.ropeCos.modify 3 (· + 1) }),
     ("rope_sin[9]", [(15, 1), (16, 1)], [(15, 1), (16, 1)], [], { c with ropeSin := c.ropeSin.modify 9 (· + 1) }),
     ("group_ids[4] (+1 mod ng)", [(18, 0)], [(18, 0)], [],
       { c with groupIds := c.groupIds.modify 4 (fun g => (g + 1) % (c.ng : ℤ)) }),
     ("exp[5] (+1)", [(19, 1)], [(19, 1)], [], { c with exp := c.exp.modify 5 (· + 1) }),
     ("ACT[0][7] (+1)", [(19, 2)], [(19, 2)], [], { c with act := c.act.modify 0 fun t => t.modify 7 (· + 1) }),
     ("ACT[0][2048] (zero-at-zero violation)", [(19, 2)], [(19, 2)], [],
       { c with act := c.act.modify 0 fun t => t.modify 2048 (· + 1) }),
     ("nG (-1, registered layer nG mismatch)", [(19, 2), (19, 17)], [(19, 2), (19, 17)], [], { c with ng := c.ng - 1 }),
     ("header nG (+1, registered layer nG mismatch)", [], [], [], { c with ngHdr := c.ngHdr + 1 }),
     ("layer gate shift (+1)", [], [], [], { c with gate := c.gate + 1 }),
     ("beta (+1)", (List.range 16).map (fun i => (19, i)), (List.range 16).map (fun i => (19, i)), [],
       { c with beta := Fp2.add c.beta Fp2.one }),
     ("head slot 1 not a true head", [(15, 0), (15, 1)], [(15, 0), (15, 1)], [], { c with trueSlot := c.trueSlot.set! 1 0 }),
     ("tokens - 1 (tokens < t_pad)", [(0, 0), (1, 0), (14, 2)], [(0, 0), (1, 0), (14, 2)], [],
       { c with shape := c.shape.set 0 (c.tokens - 1) }),
     ("slot 19 (SC_TAB standalone) kind -> host", [], [], [], { c with kinds := c.kinds.set! 19 "host" }),
     ("slot 21 (SC_IO_IN standalone) kind -> private", [], [], [], { c with kinds := c.kinds.set! 21 "private" }),
     ("slot 14 public table count (+1)", [], [], [],
       { c with slots := c.slots.map fun q => if q.1 == 14 then (q.1, q.2.1, q.2.2 + 1) else q }),
     ("slot 19 public table count (+1)", [], [], [],
       { c with slots := c.slots.map fun q => if q.1 == 19 then (q.1, q.2.1, q.2.2 + 1) else q }),
     ("sum claim value (+1)", [], [], [], { c with sumVal := Fp2.add c.sumVal Fp2.one }),
     ("sum claim part 9 offset (+1)", [], [], [], { c with parts := c.parts.modify 9 fun q => (q.1 + 1, q.2) }),
     ("sum claim part 0 coef (+1)", [], [], [],
       { c with parts := c.parts.modify 0 fun q => (q.1, q.2.1, Fp2.add q.2.2.1 Fp2.one, q.2.2.2) })]
  let foldMuts :=
    if hasCols then
      [("folding multiplier of Q (row 10)", [], [], [5], modC c "Q" 10),
       ("folding multiplier of G (channel 10)", [], [], [11], modC c "G" 10),
       ("draw of SC_QMM fold (draw 7)", [], [], [5], modDraw c 5 7),
       ("draw of SC_WO fold (draw 7)", [], [], [10], modDraw c 10 7),
       ("sampled fold entry of SC_GMM", [], [], [],
         { c with fsamples := c.fsamples.map fun q =>
             if q.1 == 11 then (q.1, q.2.1, q.2.2.set 5 (Fp2.add (q.2.2.getD 5 Fp2.zero) Fp2.one)) else q }),
       ("weight of Wq first sampled column (row 3)", [], [], [5], modCol c "Q" 3),
       ("weight of Wk first sampled column (row 3)", [], [], [6], modCol c "K" 3),
       ("weight of Wv first sampled column (row 3)", [], [], [7], modCol c "V" 3),
       ("weight of Wo first sampled column (row 3)", [], [], [10], modCol c "O" 3),
       ("weight of Wg first sampled column (channel 3)", [], [], [11], modCol c "G" 3),
       ("weight of Wu first sampled column (channel 3)", [], [], [12], modCol c "U" 3),
       ("weight of Wd first sampled column (output 3)", [], [], [13], modCol c "D" 3)]
    else []
  tableMuts ++ padTableMuts ++ dataMuts ++ foldMuts

def report (st : St) : IO Unit := do
  for (k, n) in st.kinds do
    IO.println s!"  {k}: {n}"
  for m in st.msgs do
    IO.println s!"  FAIL {m}"

end ZK60.Exec.Block.Join.W16U1.Chk

open ZK60.Exec.Block.Join.W16U1.Chk in
def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let path := args.headD ""
  let bs ← IO.FS.readBinFile path
  let c := parseCorpusBytes bs
  IO.println s!"corpus {path}: {c.name} layer {c.layer} (gate={c.gate}, nG={c.ng}), {c.pubs.size} non-fold tables, {c.full.size} in full, {c.wcols.size} sampled weight cols, {c.parts.size} sum-claim parts"
  out.flush
  let lt := nonFoldKeys.map (leanTab c)
  let lf := if !c.wcols.isEmpty then foldSlots.map fun s => (s, leanFold c s) else []
  let st := checkAll c lt lf none
  IO.println s!"checks: {st.ok} passed, {st.fail} failed"
  report st
  out.flush
  let mut rc : UInt32 := if st.fail = 0 then 0 else 1
  if args.contains "neg" then
    let ms := muts c
    let mut caught := 0
    for (nm, ks, dirtyFull, fks, c') in ms do
      let lt' := lt.map fun t => if ks.contains t.key then leanTab c' t.key else t
      let lf' := lf.map fun q => if fks.contains q.1 then (q.1, leanFold c' q.1) else q
      let st' := checkAll c' lt' lf' (some dirtyFull)
      if st'.fail > 0 then
        caught := caught + 1
        IO.println s!"negative control CAUGHT ({st'.fail} failed): {nm}"
      else
        IO.println s!"negative control MISSED: {nm}"
      out.flush
    IO.println s!"negative controls: {caught} of {ms.length} caught"
    out.flush
    if caught ≠ ms.length then rc := 1
  return rc
