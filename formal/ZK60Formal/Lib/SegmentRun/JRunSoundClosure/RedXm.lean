/-
Profile J v2 (D109), the reduction lane, the ruling on FINDING J7b-m1 (option (a)), generic part: **the side family
with an `M` slot, its sum, the window bundle at the new side family, the block extraction term's charge, and the D111
bound at the new allowance**.

* **`xMw xM`**: the `M` slot (`xM k` at `(k, .m)`, nothing elsewhere); **`XwM X xM w G := X w G ∨ xMw xM w G`**;
* **`sum_XwM_le`**: `Σ_{w ≠ census} Pr[XwM X xM w] ≤ Σ_{w ≠ census} Pr[X w] + Σ_k Pr[xM k]`;
* **`J7WinS.withM`**: a window bundle `W` with side family `XwM W.Xw xM` at an allowance `εS'` given the field
  `hSide` there (the five fields that conclude a side event are `W`'s, weakened by `Or.inl`; every other field is `W`'s);
* **`b4Prv_bounded`**: the block prover `b4Prv b4F V fOut A k` asks at most `q + bV` queries;
* **`extTerm_le`**: for `2 ≤ n ≤ qa + 1,357,161` and `qa < 2^100`,
  `26·(collBound n + (2n² + 2n)/|Dig|) ≤ (qa + 1)·2^-128`: the 26 blocks' `SBMs.extract_fail_jmS` terms at
  `q = qa + qPreS`, `n = q + 256·14`, are within one more per-query unit and one more fixed unit;
* **`sQ4 := sQ3 + 1`**, **`sF4 := sF3 + 1`**; **`d111m_units`** (`52,347,025 ≤ 2^28`, `7,461,525,369 ≤ 2^33`),
  **`d111m_bound`**, **`d111m_bound_one`** (`7,513,872,394 ≤ 2^33`), **`ksSUV_ofM`**: `FinD111.ksSUV_of` at the new
  allowance (KnowledgeSound at `εJ_d111`, unchanged).

No premise carries a conclusion. The added side mass is bounded by a gated probability bound (`extract_fail_jmS`); the
constant `εJ_d111` does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the charge's comparison at `qa = 1`, `n = 1,357,162` holds and the new
bound meets `εJ_d111` at `q = 1`; failure control: at `n = 2^110` (over the budget) the comparison fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinD111
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSide
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedXm

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVa (J7WinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSide (prH_falseS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ (b4Prv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111 (εJ_d111 εJ_d111_units εJ_d111_lt_one one_le_εJ_d111_of_ge)

/-! ## 1. The side family with an `M` slot -/

section Fam

variable {Q D : Type}

/-- **The `M` slot**: `xM k` at block `k`'s `M` window, nothing elsewhere. -/
def xMw (xM : Fin blocks → (Q → D) → Prop) : JWin5 → (Q → D) → Prop
  | .inr (k, .m) => xM k
  | _ => fun _ => False

/-- **The side family with an `M` slot** (module header). -/
def XwM (X : JWin5 → (Q → D) → Prop) (xM : Fin blocks → (Q → D) → Prop) : JWin5 → (Q → D) → Prop :=
  fun w G => X w G ∨ xMw xM w G

theorem xMw_m (xM : Fin blocks → (Q → D) → Prop) (k : Fin blocks) : xMw xM (.inr (k, .m)) = xM k := rfl

/-- The `M` slot holds at `(k, .m)` from `xM k`. -/
theorem XwM_m (X : JWin5 → (Q → D) → Prop) (xM : Fin blocks → (Q → D) → Prop) (k : Fin blocks) (G : Q → D)
    (h : xM k G) : XwM X xM (.inr (k, .m)) G :=
  Or.inr h

end Fam

section Sum

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- The `M` slot's total mass is `Σ_k Pr[xM k]`. -/
theorem sum_xMw_le (xM : Fin blocks → (Q → D) → Prop) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xMw xM w)) ≤ ∑ k, prH (xM k) := by
  refine (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∑ s : JStW4, prH (xMw xM (.inl s)) = 0 := by
    refine Finset.sum_eq_zero (fun s _ => ?_)
    exact prH_falseS
  have h1 : ∀ k : Fin blocks, ∑ j : JBW8, prH (xMw xM (.inr (k, j))) = prH (xM k) := by
    intro k
    have hj : ∀ j : JBW8, prH (xMw xM (.inr (k, j))) = if j = .m then prH (xM k) else 0 := by
      intro j
      cases j <;> simp [xMw, prH_falseS]
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_ite_eq']
    simp
  rw [h0, zero_add]
  exact Finset.sum_congr rfl (fun k _ => h1 k)

/-- **THE SIDE SUM WITH THE `M` SLOT** (module header). -/
theorem sum_XwM_le (X : JWin5 → (Q → D) → Prop) (xM : Fin blocks → (Q → D) → Prop) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM X xM w))
      ≤ (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (X w)) + ∑ k, prH (xM k) := by
  calc (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM X xM w))
      ≤ (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (X w) + prH (xMw xM w)) :=
        Finset.sum_le_sum (fun w _ => ZK60.ProtocolClassify.prH_or_le (X w) (xMw xM w))
    _ = (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (X w))
        + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xMw xM w)) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sum_xMw_le xM)

/-- **The side field at the `M` slot** from a bound `c` on the old family and a per-block bound `e` with
`c + blocks·e ≤ c'`. -/
theorem hSide_XwM (X : JWin5 → (Q → D) → Prop) (xM : Fin blocks → (Q → D) → Prop) (c e c' : ℝ≥0∞)
    (hX : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (X w)) ≤ c)
    (hM : ∀ k, prH (xM k) ≤ e) (hc : c + (blocks : ℝ≥0∞) * e ≤ c') :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM X xM w)) ≤ c' := by
  refine (sum_XwM_le X xM).trans (le_trans ?_ hc)
  refine add_le_add hX ((Finset.sum_le_sum (fun k _ => hM k)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Sum

/-! ## 2. The window bundle at the side family with an `M` slot -/

section Win

variable {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
  {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (LC : (HIn → Dig) → LaterCh) (U : K') (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
  (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
  (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k))
  (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ)
  {β : Type} (Adv : OC (QB L) Dig β) (segs : (QB L → Dig) → List Sg.Bytes) (qa : ℕ)
  {α : Type} (vOC : β → OC (QB L) Dig α) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (εS εS' : ℝ≥0∞)
  (lo hi : ℕ → ℕ)

open Classical in
/-- **THE WINDOW BUNDLE AT THE SIDE FAMILY WITH AN `M` SLOT** (module header). -/
noncomputable def J7WinS.withM
    (W : J7WinS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS lo hi)
    (xM : Fin blocks → (QB L → Dig) → Prop)
    (hSide' : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM W.Xw xM w))
      ≤ (sideN : ℝ≥0∞) * uJ + εS') :
    J7WinS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS' lo hi :=
  { W with
    Xw := XwM W.Xw xM
    hSide := hSide'
    hcInLk := fun G h1 h2 h3 h4 => (W.hcInLk G h1 h2 h3 h4).imp_right Or.inl
    hcInSd := fun G h1 h2 h3 h4 h5 h6 => (W.hcInSd G h1 h2 h3 h4 h5 h6).imp_right Or.inl
    hcOutLk := fun G h1 h2 h3 h4 => (W.hcOutLk G h1 h2 h3 h4).imp_right Or.inl
    hcOutSd := fun G h1 h2 h3 h4 h5 h6 => (W.hcOutSd G h1 h2 h3 h4 h5 h6).imp_right Or.inl
    hcFirst := fun k G h1 h2 h3 h4 h5 => (W.hcFirst k G h1 h2 h3 h4 h5).imp_right Or.inl }

open Classical in
/-- The new bundle's side family (`rfl`). -/
theorem J7WinS.withM_Xw
    (W : J7WinS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS lo hi)
    (xM : Fin blocks → (QB L → Dig) → Prop)
    (hSide' : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM W.Xw xM w))
      ≤ (sideN : ℝ≥0∞) * uJ + εS') :
    (J7WinS.withM LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS εS' lo hi W xM
      hSide').Xw = XwM W.Xw xM := rfl

end Win

/-! ## 3. The block prover's query count -/

section Prv

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **The block prover asks at most `q + bV` queries.** -/
theorem b4Prv_bounded {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (A : OC (QB L) Dig σ) (q bV : ℕ) (hA : A.Bounded q) (hV : ∀ s, (V s).Bounded bV)
    (k : ℕ) : (b4Prv b4F V fOut A k).A.Bounded (q + bV) := by
  show ((A.bind V).bind (fun x => OC.ret (fOut k x))).Bounded (q + bV)
  exact ((hA.bind hV).bind (k := fun x => OC.ret (fOut k x)) (q := 0) (fun _ => trivial)).mono (Nat.add_zero _).le

end Prv

/-! ## 4. The extraction term's charge -/

/-- **THE 26 BLOCKS' EXTRACTION TERMS ARE WITHIN `(qa + 1)·2^-128`** (module header). -/
theorem extTerm_le (n qa : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ qa + 1357161) (hqa : qa < 2 ^ 100) :
    (blocks : ℝ≥0∞) * (collBound n Dig + ((2 * n * n + (1 + 1) * n : ℕ) : ℝ≥0∞) / Fintype.card Dig)
      ≤ ((qa + 1 : ℕ) : ℝ≥0∞) * uJ := by
  have hD : Fintype.card Dig = 2 ^ 256 := by
    rw [card_dig]
    simp
  unfold collBound uJ
  rw [hD, inv_two_pow_eq, ENNReal.div_add_div_same, ← mul_div_assoc, ← mul_div_assoc, ← Nat.cast_add,
    ← Nat.cast_mul, ← Nat.cast_mul]
  refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
  have h100 : (2 : ℕ) ^ 100 = 1267650600228229401496703205376 := by norm_num
  rw [h100] at hqa
  have h1 : n * (n - 1) / 2 ≤ n * n :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h2 : (1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hn2
  have h3 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
  have hA : 104 * n ≤ 162259276829213363391578010288128 := by omega
  have hB : n ≤ 2097152 * (qa + 1) := by omega
  have hC : 104 * (n * n) ≤ 162259276829213363391578010288128 * (2097152 * (qa + 1)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul hA hB
  have hE : blocks * (n * (n - 1) / 2 + (2 * n * n + (1 + 1) * n)) ≤ 104 * (n * n) := by
    show 26 * _ ≤ _
    omega
  calc blocks * (n * (n - 1) / 2 + (2 * n * n + (1 + 1) * n)) * 2 ^ 128
      ≤ 162259276829213363391578010288128 * (2097152 * (qa + 1)) * 2 ^ 128 :=
        Nat.mul_le_mul_right _ (hE.trans hC)
    _ = (qa + 1) * 1 * 2 ^ 256 := by ring

/-! ## 5. The D111 bound at the new allowance -/

/-- The allowance's per-query units with the `M` slot: one more than `sQ3`. -/
def sQ4 : ℕ := sQ3 + 1

/-- The allowance's fixed units with the `M` slot: one more than `sF3`. -/
def sF4 : ℕ := sF3 + 1

/-- **The new allowance from the old one and the `M` slot's charge.** -/
theorem allowM (qa : ℕ) :
    ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ + ((qa + 1 : ℕ) : ℝ≥0∞) * uJ = ((sQ4 * qa + sF4 : ℕ) : ℝ≥0∞) * uJ := by
  rw [← add_mul, ← Nat.cast_add]
  congr 2
  unfold sQ4 sF4
  ring

/-- **The gated units at the new allowance**: per query `52,347,025 ≤ 2^28`, fixed `7,461,525,369 ≤ 2^33`. -/
theorem d111m_units :
    totQ + 4 + 8220 + sQ4 = 52347025 ∧ totCB 3909225842 + 129218400 + sF4 = 7461525369 := by
  refine ⟨?_, ?_⟩
  · unfold sQ4
    rw [← Nat.add_assoc, FinD111.d111_units.1]
  · unfold sF4
    rw [← Nat.add_assoc, FinD111.d111_units.2]

/-- **THE BOUND AT THE NEW ALLOWANCE MEETS D111**: `(q·52,347,025 + 7,461,525,369)·2^-128 ≤ εJ_d111 q`. -/
theorem d111m_bound (q : ℕ) :
    (((q * (totQ + 4 + 8220 + sQ4) + (totCB 3909225842 + 129218400 + sF4) : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 q := by
  rw [εJ_d111_units, d111m_units.1, d111m_units.2]
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num))) uJ

/-- The same bound with the literal constants. -/
theorem d111m_bound_lit (q : ℕ) : (((q * 52347025 + 7461525369 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 q := by
  have h := d111m_bound q
  rw [d111m_units.1, d111m_units.2] at h
  exact h

/-- **A `0`-query prover is charged at `qa = 1`**: `52,347,025 + 7,461,525,369 = 7,513,872,394 ≤ 2^33`. -/
theorem d111m_bound_one :
    (((1 * (totQ + 4 + 8220 + sQ4) + (totCB 3909225842 + 129218400 + sF4) : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 0 := by
  rw [εJ_d111_units, d111m_units.1, d111m_units.2]
  exact mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) uJ

section Ks

open ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX knowledgeSound_of_runSoundX jRunSoundX_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

open Classical in
/-- **KNOWLEDGE SOUNDNESS AT SUV AT D111 FROM THE PER-ADVERSARY BOUND AT THE NEW ALLOWANCE** (`FinD111.ksSUV_of`
with `sQ4`, `sF4`). -/
theorem ksSUV_ofM
    (hbad : ∀ (qa : ℕ) (A : AdvS Hdr Lq), 1 ≤ qa → qa < 2 ^ 100 → A.Bounded qa →
      prH (fun G =>
        (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G
            (A.runLog G).1.1 (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1
              (A.runLog G).1.2))
      ≤ (((qa * (totQ + 4 + 8220 + sQ4) + (totCB 3909225842 + 129218400 + sF4) : ℕ) : ℝ≥0∞)) * uJ) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      εJ_d111 := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (FinSUV.suv_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · rcases Nat.eq_zero_or_pos q with h0 | hpos
    · subst h0
      exact (hbad 1 A le_rfl (by norm_num) (OC.Bounded.mono hA (Nat.zero_le 1))).trans d111m_bound_one
    · exact (hbad q A hpos hq hA).trans (d111m_bound q)
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) q A hA).trans
      (one_le_εJ_d111_of_ge (not_lt.mp hq))

end Ks

/-! ## Non-vacuity -/

/-- **Failure control**: far over the budget (`n = 2^110`) the charge's integer comparison fails. -/
theorem extTerm_fail :
    ¬ (blocks * ((2 ^ 110) * ((2 ^ 110) - 1) / 2 + (2 * 2 ^ 110 * 2 ^ 110 + (1 + 1) * 2 ^ 110)) * 2 ^ 128
      ≤ (1 + 1) * 1 * 2 ^ 256) := by
  show ¬ (26 * _ * _ ≤ _)
  norm_num

/-- Premises: `qa = 1`, `n = 1,357,162` (the budget). Honest: the charge is within `(qa + 1)·2^-128` and the new bound
meets `εJ_d111` at `q = 1`; the control: at `n = 2^110` the comparison fails. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.1 = 1 ∧ p.2 = 1357162
  honestAccepts p := (blocks : ℝ≥0∞) * (collBound p.2 Dig
        + ((2 * p.2 * p.2 + (1 + 1) * p.2 : ℕ) : ℝ≥0∞) / Fintype.card Dig) ≤ ((p.1 + 1 : ℕ) : ℝ≥0∞) * uJ
      ∧ (((p.1 * 52347025 + 7461525369 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 p.1
      ∧ ¬ (blocks * ((2 ^ 110) * ((2 ^ 110) - 1) / 2 + (2 * 2 ^ 110 * 2 ^ 110 + (1 + 1) * 2 ^ 110)) * 2 ^ 128
        ≤ (1 + 1) * 1 * 2 ^ 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((1 : ℕ), (1357162 : ℕ)), ⟨rfl, rfl⟩,
    extTerm_le 1357162 1 (by norm_num) (by norm_num) (by norm_num), d111m_bound_lit 1, extTerm_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedXm
