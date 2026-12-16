/-
Row fidelity for retained endpoint tables on the complete native coin installer.
The data, zero-sum, reserved-pair and proximity rows use the same coins as their
native opening views, including all 256 pad coefficients and leaf salts.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DAHData
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open private shdP_outcTAData_indep_rnd from ZK60Formal.HonestShieldZKTraceExtract

theorem input_a_rows (x : shieldS0.Tok → ℕ) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (r : Fin 41) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_incTA x ((jIncCoinsToRand base c l2).toR13)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOf (incADat x) c.1.1 r) k := by
  refine mkRows_std_eq (incADat x) c.1.1 (shdP_incTAData x ((jIncCoinsToRand base c l2).toR13))
    ?_ ?_ ?_ r k hk
  · intro i col; unfold incADat shdP_incTAData
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left i.isLt, ite_eq_left i.isLt]
  · intro r' h1 h2 col
    unfold shdP_incTAData
    rw [ite_eq_right (by omega), ite_eq_right h1, dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_incTAData
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]; rfl

theorem input_h_rows (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (r : Fin 76) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_incTH Rp embDigest x ((jIncCoinsToRand base c l2).toR13) ch).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (hRowOf (incHDat Rp embDigest ch x) c.1.2 r) k := by
  refine mkRows_h_eq (incHDat Rp embDigest ch x) c.1.2
    (shdP_incTHData Rp embDigest x ((jIncCoinsToRand base c l2).toR13) ch) ?_ ?_ ?_ ?_ r k hk
  · intro i col; unfold incHDat shdP_incTHData; dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte]
      · by_cases h34 : i.val < 34
        · simp only [h0, h1, h34, ↓reduceIte]
        · simp only [h0, h1, h34, i.isLt, ↓reduceIte]
  · intro b col
    cases b with
    | true =>
      unfold shdP_incTHData; dsimp only
      simp only [show (66 : ℕ) ≠ 0 by omega, show (66 : ℕ) ≠ 1 by omega, show ¬ (66 : ℕ) < 34 by omega,
        show ¬ (66 : ℕ) < 66 by omega, ↓reduceIte, Fp.toGF_ofGF]
      have h := congrArg Prod.fst (huVal_eq_zsGen (n := 4096) (by norm_num) ((jIncCoinsToRand base c l2).toR13).hURaw col)
      exact h
    | false =>
      have hidx : (⟨if false then 66 else 66 + 1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ : Fin 76) = ⟨67, by decide⟩ := Fin.ext rfl
      rw [hidx]
      unfold shdP_incTHData
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fp.toGF_ofGF]
      exact congrArg Prod.snd (huVal_eq_zsGen (n := 4096) (by norm_num) ((jIncCoinsToRand base c l2).toR13).hURaw col)
  · intro r' h1 h2 col
    unfold shdP_incTHData; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_incTHData; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]; rfl

theorem output_a_rows (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (r : Fin 76) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_outcTA Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (jOutcCoinsToRand c l2)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOf (outcADat Rp houtPub x) c.1.1 r) k := by
  refine mkRows_std_eq (outcADat Rp houtPub x) c.1.1
    (shdP_outcTAData Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (jOutcCoinsToRand c l2)) ?_ ?_ ?_ r k hk
  · intro i col
    exact congrArg Fp.toGF (shdP_outcTAData_indep_rnd Rp (outcWitness_of_adm Rp houtPub x.1 x.2)
      (jOutcCoinsToRand c l2) (shdOutcRndOf default) i col)
  · intro r' h1 h2 col
    unfold shdP_outcTAData
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_outcTAData
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right h1, Fp.toGF_ofGF]; rfl

theorem output_h_rows (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (gamma alpha : Fp2) (x : {x // (classifyModelP Rp).admissible x}) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (r : Fin 38) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_outcTH Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (jOutcCoinsToRand c l2) gamma alpha).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (hRowOf (outcHDat Rp houtPub gamma alpha x) c.1.2 r) k := by
  refine mkRows_h_eq (outcHDat Rp houtPub gamma alpha x) c.1.2
    (shdP_outcTHData Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (jOutcCoinsToRand c l2) gamma alpha)
    ?_ ?_ ?_ ?_ r k hk
  · intro i col
    unfold outcHDat shdP_outcTHData; dsimp only
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
  · intro b col
    cases b with
    | true =>
      have hidx : (⟨if true then 16 else 16 + 1, by simp only [↓reduceIte]; omega⟩ : Fin 38) = ⟨16, by decide⟩ := Fin.ext rfl
      rw [hidx]
      unfold shdP_outcTHData
      rw [dite_eq_right (by decide), ite_eq_left rfl, Fp.toGF_ofGF]
      exact congrArg Prod.fst (huVal_eq_zsGen (n := 4096) (by norm_num) (jOutcCoinsToRand c l2).hURaw col)
    | false =>
      have hidx : (⟨if false then 16 else 16 + 1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ : Fin 38) = ⟨17, by decide⟩ := Fin.ext rfl
      rw [hidx]
      unfold shdP_outcTHData
      rw [dite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fp.toGF_ofGF]
      exact congrArg Prod.snd (huVal_eq_zsGen (n := 4096) (by norm_num) (jOutcCoinsToRand c l2).hURaw col)
  · intro r' h1 h2 col
    unfold shdP_outcTHData; dsimp only
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_outcTHData; dsimp only
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right h1, Fp.toGF_ofGF]; rfl


/-- All installed salts are recovered on the same column domain. -/
theorem input_a_salt (x : shieldS0.Tok → ℕ) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_incTA x (jIncCoinsToRand base c l2).toR13).salts j = c.2.1 ⟨j, hj⟩ :=
  extSalt_lt c.2.1 hj

theorem input_h_salt (R : ClassifyRunPublicP shieldS0) (emb : Dig) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_incTH R emb x (jIncCoinsToRand base c l2).toR13 ch).salts j = c.2.2 ⟨j, hj⟩ :=
  extSalt_lt c.2.2 hj

theorem output_a_salt (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (x : {x // (classifyModelP R).admissible x})
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_outcTA R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2)).salts j
      = c.2.1 ⟨j, hj⟩ := extSalt_lt c.2.1 hj

theorem output_h_salt (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (gamma alpha : Fp2) (x : {x // (classifyModelP R).admissible x})
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_outcTH R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha).salts j
      = c.2.2 ⟨j, hj⟩ := extSalt_lt c.2.2 hj

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- The message pads carry ones, while the other polynomial coins are zero. -/
noncomputable def fixtureCoins : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩ :=
  ((⟨fun _ _ => 1, default⟩, default), (fun _ => zeroDig, fun _ => zeroDig))

noncomputable def fixtureBase : IncRandU1 where
  aMask := fun _ _ => 0
  aProx := fun _ _ => 0
  aPads := fun _ _ => Fp.zero
  aSalts := fun _ => zeroDig
  hMask := fun _ _ => 0
  hProx := fun _ _ => 0
  hURaw := fun _ => (0, 0)
  hPads := fun _ _ => Fp.zero
  hSalts := fun _ => zeroDig
  bMask := fun _ _ => 0
  bProx := fun _ _ => 0
  bPads := fun _ _ => Fp.zero
  bSalts := fun _ => zeroDig
  mA := fun _ _ => Fp2.zero
  mBRe := fun _ => 0
  mBIm := fun _ => 0
  mURe := fun _ => 0
  mUIm := fun _ => 0
  mSalts := fun _ => zeroDig

noncomputable def fixtureL2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩) :=
  (default, fun _ => zeroDig)

/-- The actual table retains the installed pad, rather than a zero filler. -/
theorem fixture_pad :
    ((((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD 0 []).getD 4096 Fp.zero).toGF)
      = 1 := by
  rw [input_a_rows admTokS fixtureBase fixtureCoins fixtureL2 ⟨0, by decide⟩ 4096 (by decide)]
  rfl

theorem fixture_wrong_pad :
    ((((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD 0 []).getD 4096 Fp.zero).toGF)
      ≠ 0 := by rw [fixture_pad]; exact one_ne_zero

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    ((((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD 0 []).getD 4096 Fp.zero).toGF) = 1
  honestAccepts _ := (
    ∀ (r : Fin 41) (k : ℕ), k < 4096 + 256 →
      (((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD r.val []).getD k Fp.zero).toGF
        = rowAt (stdRowOf (incADat admTokS) fixtureCoins.1.1 r) k
  ) ∧
    ((((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD 0 []).getD 4096 Fp.zero).toGF) ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, fixture_pad⟩,
    input_a_rows admTokS fixtureBase fixtureCoins fixtureL2, fixture_wrong_pad⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows
