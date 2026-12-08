/-
Item 4 of the J8 completeness lane: **a concrete admissible run statement and token** for the SV assembly.

* `oneExpPubS`, `admBlocksS`, **`admRunS`**: the 26 `export_u1` blocks with zero weights and unit exp table, the
  sexual-content policy IN-C stage and a valid OUT-C; `admRunS_shieldU1`, `admRunS_valid`, **`admRunS_V`**
  (`admRunS.inp.V = 131072`);
* **`admTokS`** (template positions carry their required ids, the rest `ns`) and **`admTokS_admissible`**:
  `classifySpecP admRunS admTokS = some 0`.

The construction follows the privacy lane's draft (`jAdmRun` / `jAdmTok`, read-only reference), restated here under
this lane's names so the assembly does not wait on that branch.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the fixture token is accepted with verdict `0` by a run of vocabulary
`131072`; failure control: the out-of-vocabulary token `2^17` everywhere is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunShapeShieldU1
import ZK60Formal.StageCheckValid
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

open ZK60
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- **Zero-weight block public data with unit exp table (`exp := fun _ => 1`)**, so softmax totals are positive on
the all-zero activation plane and `blockSpec` succeeds with `some (fun _ => 0)`. -/
def oneExpPubS (S : Block.BlockShape) : Block.BlockPublic S :=
  { zeroPub S with exp := fun _ => 1 }

theorem oneExpPubS_valid (S : Block.BlockShape) (hn : 1 ≤ S.nG) : (oneExpPubS S).Valid := by
  have hz := zeroPub_valid S hn
  exact
    { gA := hz.gA, gM := hz.gM, wq := hz.wq, wk := hz.wk, wv := hz.wv, wo := hz.wo,
      wg := hz.wg, wu := hz.wu, wd := hz.wd, mq := hz.mq, mK := hz.mK, mv := hz.mv,
      mo := hz.mo, mg := hz.mg, mu := hz.mu, md := hz.md, cos := hz.cos, sin := hz.sin,
      exp0 := fun _ => by show (0 : ℤ) ≤ 1; omega,
      exp1 := fun _ => by show (1 : ℤ) ≤ 2 ^ S.fe; exact one_le_pow₀ (by norm_num),
      act := hz.act, grpF := hz.grpF, act0 := hz.act0 }

/-- The 26 `export_u1` blocks with `oneExpPubS` data. -/
def admBlocksS : List (RunBlock shieldS0) :=
  shieldExportU1.map fun c => ⟨shieldCal c, oneExpPubS _⟩

/-- Concrete valid `export_u1` run statement accepting a concrete token input (`admTokS`, verdict `0`). -/
def admRunS : ClassifyRunPublicP shieldS0 :=
  ⟨StageX.Valid.shieldIn shieldS0 StageX.Valid.qSexual 0 (fun _ _ => 0),
    admBlocksS,
    ⟨fun _ => 0, 0, 1, 1, 1, 0, 5⟩,
    ⟨0, by decide⟩⟩

theorem admRunS_shieldU1 : ShieldU1Run admRunS := by
  simp only [ShieldU1Run, admRunS, admBlocksS, List.map_map]
  rfl

theorem admRunS_inValid : admRunS.inp.Valid :=
  StageX.Valid.shield_in_valid shieldS0 StageX.Valid.qSexual (Or.inl rfl) 0 (fun _ _ => 0)
    (fun _ _ => ⟨by norm_num, by norm_num⟩)

theorem admRunS_outValid : admRunS.out.Valid :=
  StageX.Valid.shield_outc_valid (fun _ => 0) (fun _ => by norm_num) 1 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem admRunS_weightsValid : ∀ b ∈ admRunS.blks, b.pub.Valid := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact oneExpPubS_valid _ (shieldExportU1_layers_ok c hc).2.2.2.2.2.2.2.2.2.2.2

theorem admRunS_valid : admRunS.Valid :=
  shieldU1Run_valid admRunS admRunS_shieldU1 admRunS_inValid admRunS_outValid admRunS_weightsValid

theorem admRunS_V : admRunS.inp.V = 131072 := rfl

/-- Admissible token input for `admRunS`: template positions carry their required ids (`bos` at position 0), and
non-template positions carry `ns`. -/
def admTokS : shieldS0.Tok → ℕ := fun t =>
  if admRunS.inp.isT t then admRunS.inp.kap t else admRunS.inp.ns

private theorem admTokS_inSpec : ZK60.TokenRun.inSpec admRunS.inp admTokS = some (fun _ => 0) := by
  have h1 : ∀ t, admTokS t < admRunS.inp.V := fun t => by
    unfold admTokS
    split_ifs
    · exact admRunS_inValid.kap t
    · exact admRunS_inValid.ns
  have h2 : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → admTokS t = admRunS.inp.bos := by
    intro t ht
    have ht0 : t = ⟨0, by decide⟩ := Fin.ext ht
    subst ht0
    decide
  have h3 : ∀ t, admRunS.inp.isT t = true → admTokS t = admRunS.inp.kap t := by
    intro t ht
    simp [admTokS, ht]
  have h4 : ∀ t, admRunS.inp.isT t = false → ¬ admTokS t < admRunS.inp.ns := by
    intro t ht
    simp [admTokS, ht]
  unfold ZK60.TokenRun.inSpec
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
  rfl

private theorem rq_zero_eqS (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (m s : ℕ) (hs : 1 ≤ s) :
    ZK60.Circuit.rq lo hi 0 m s = some 0 := by
  have hq : (0 * (m : ℤ) + (2 : ℤ) ^ (s - 1)) / (2 : ℤ) ^ s = 0 := by
    rw [zero_mul, zero_add]
    have hlt : (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s := by
      have h1 : s = (s - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ]
      have hp : (0 : ℤ) < 2 ^ (s - 1) := by positivity
      linarith
    exact Int.ediv_eq_zero_of_lt (by positivity) hlt
  unfold ZK60.Circuit.rq ZK60.Model.requantIn ZK60.Model.requant
  dsimp only
  rw [hq, ite_eq_left ⟨hlo, hhi⟩]
  rfl

private theorem normTok_zero_shieldS (cn : ℤ) :
    ZK60.Circuit.normTok 2439 cn 1 (fun _ : shieldS0.Wid => (0 : ℤ)) (fun _ => 0)
      = some (49, fun _ => 0) := by
  have hss : ZK60.Circuit.ssOf 2439 (fun _ : shieldS0.Wid => (0 : ℤ)) = 2439 := by
    simp [ZK60.Circuit.ssOf]
  have hsqrt : Nat.sqrt 2439 = 49 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hw : ZK60.Model.isqrtWitness 2439 = (49, 38, 60) := by
    unfold ZK60.Model.isqrtWitness
    show ((Nat.sqrt 2439 : ℤ), 2439 - (Nat.sqrt 2439 : ℤ) * (Nat.sqrt 2439 : ℤ),
      2 * (Nat.sqrt 2439 : ℤ) - (2439 - (Nat.sqrt 2439 : ℤ) * (Nat.sqrt 2439 : ℤ))) = (49, 38, 60)
    rw [hsqrt]
    norm_num
  have hok : ZK60.Circuit.NormOK 2439 := by
    unfold ZK60.Circuit.NormOK
    rw [hw]
    decide
  have helem : ZK60.Model.normElem 1 cn 49 0 0 = some (0, 98, 97) := by
    refine ZK60.Circuit.normElem_eq_some.mpr ?_
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [ZK60.Model.int16Lo, ZK60.Model.int16Hi]
  unfold ZK60.Circuit.normTok
  rw [hss, ite_eq_left hok, hw]
  have hlift : ZK60.Circuit.liftO (fun _ : shieldS0.Wid => (ZK60.Model.normElem 1 cn 49 0 0).map Prod.fst)
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by rw [helem]; rfl
  rw [hlift]
  rfl

private theorem blockSpec_oneExpPubS_zero (c : ShieldLayer) (hc : c ∈ shieldExportU1) :
    ZK60.Block.blockSpec (oneExpPubS (shieldShape c)) (fun _ => 0) = some (fun _ => 0) := by
  have hgate : 1 ≤ c.gate := (by decide : ∀ x ∈ shieldExportU1, 1 ≤ x.gate) c hc
  have hnormA : ZK60.Circuit.liftO (ZK60.Block.normA (oneExpPubS (shieldShape c)) (fun _ => 0))
      = some (fun _ => (49, fun _ => 0)) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => normTok_zero_shieldS c.cnA
  have hq : ZK60.Circuit.liftO (ZK60.Block.qSpec (oneExpPubS (shieldShape c)) (ZK60.Block.rowY fun _ => (49, fun _ => 0)))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.qSpec, ZK60.Block.rowY, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ 15; omega)
  have hk : ZK60.Circuit.liftO (ZK60.Block.kSpec (oneExpPubS (shieldShape c)) (ZK60.Block.rowY fun _ => (49, fun _ => 0)))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.kSpec, ZK60.Block.rowY, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ 15; omega)
  have hv : ZK60.Circuit.liftO (ZK60.Block.vSpec (oneExpPubS (shieldShape c)) (ZK60.Block.rowY fun _ => (49, fun _ => 0)))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.vSpec, ZK60.Block.rowY, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ 16; omega)
  have hqr : ZK60.Circuit.liftO (ZK60.Block.qrSpec (oneExpPubS (shieldShape c)) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.qrSpec, ZK60.Block.ropeQ, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 1 7 (by omega)
  have hkr : ZK60.Circuit.liftO (ZK60.Block.krSpec (oneExpPubS (shieldShape c)) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.krSpec, ZK60.Block.ropeK, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 1 7 (by omega)
  have hs : ZK60.Circuit.liftO (ZK60.Block.sSpec (S := shieldShape c) (fun _ => 0) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.sSpec]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 1 _ (by change 1 ≤ c.s + 12; omega)
  have hsm_exists : ∃ pr, ZK60.Circuit.liftO (ZK60.Block.smSpec (oneExpPubS (shieldShape c)) (fun _ => 0)) = some pr := by
    have hrow : ∀ r : Fin (shieldShape c).H × (shieldShape c).Tok,
        ∃ f, ZK60.Block.smSpec (oneExpPubS (shieldShape c)) (fun _ => 0) r = some f := by
      intro ⟨_, t⟩
      have hbest : ZK60.Circuit.bestOf t (fun _ : (shieldShape c).Tok => (0 : ℤ)) = 0 := by
        unfold ZK60.Circuit.bestOf
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun _ _ => le_rfl
        · exact Finset.le_sup' (f := fun _ : (shieldShape c).Tok => (0 : ℤ)) (b := t) (by simp)
      have htot_eq : ZK60.Circuit.totalOf (fun _ => 1) t (fun _ : (shieldShape c).Tok => (0 : ℤ))
          = ((Finset.univ.filter fun j : (shieldShape c).Tok => j ≤ t).card : ℤ) := by
        simp [ZK60.Circuit.totalOf, ZK60.Circuit.expRow]
      have hcard_pos : 0 < (Finset.univ.filter fun j : (shieldShape c).Tok => j ≤ t).card :=
        Finset.card_pos.mpr ⟨t, by simp⟩
      have hcard_le : (Finset.univ.filter fun j : (shieldShape c).Tok => j ≤ t).card ≤ 128 := by
        calc (Finset.univ.filter fun j : (shieldShape c).Tok => j ≤ t).card
            ≤ (Finset.univ : Finset (shieldShape c).Tok).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 128 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
      have htot_pos : 0 < ZK60.Circuit.totalOf (fun _ => 1) t (fun _ : (shieldShape c).Tok => (0 : ℤ)) := by
        rw [htot_eq]; exact Int.natCast_pos.mpr hcard_pos
      have htot_le : ZK60.Circuit.totalOf (fun _ => 1) t (fun _ : (shieldShape c).Tok => (0 : ℤ)) ≤ 128 := by
        rw [htot_eq]; exact Int.ofNat_le.mpr hcard_le
      have hidx : ∀ j : (shieldShape c).Tok,
          0 ≤ ZK60.Circuit.bestOf t (fun _ => 0) - ZK60.Circuit.smOf t (fun _ => 0) j
            ∧ ZK60.Circuit.bestOf t (fun _ => 0) - ZK60.Circuit.smOf t (fun _ => 0) j < 256 := fun j => by
        rw [hbest]; unfold ZK60.Circuit.smOf ZK60.Model.maskScore; split_ifs <;> norm_num
      have hmod : ∀ j : (shieldShape c).Tok,
          ZK60.Circuit.totalOf (fun _ => 1) t (fun _ => 0) - 1
            - ZK60.Circuit.numOf (shieldShape c).fp (fun _ => 1) t (fun _ => 0) j
              % ZK60.Circuit.totalOf (fun _ => 1) t (fun _ => 0)
            < 2 ^ (shieldShape c).wrho := fun j => by
        have hrem0 : 0 ≤ ZK60.Circuit.numOf (shieldShape c).fp (fun _ => 1) t (fun _ => 0) j
            % ZK60.Circuit.totalOf (fun _ => 1) t (fun _ => 0) :=
          Int.emod_nonneg _ (ne_of_gt htot_pos)
        have hw : (2 : ℤ) ^ (shieldShape c).wrho = 65536 := by
          show (2 : ℤ) ^ 16 = 65536; norm_num
        linarith
      refine ⟨fun j => ZK60.Circuit.numOf (shieldShape c).fp (fun _ => 1) t (fun _ => 0) j
          / ZK60.Circuit.totalOf (fun _ => 1) t (fun _ => 0), ?_⟩
      change ZK60.Circuit.softmaxF (shieldShape c).fp (shieldShape c).wrho (fun _ => 1) t (fun _ => 0) = _
      unfold ZK60.Circuit.softmaxF
      rw [ite_eq_left ⟨htot_pos, hidx⟩]
      exact ZK60.Circuit.liftO_eq_some.mpr fun j => by rw [ite_eq_left (hmod j)]
    obtain ⟨pr, hpr, _⟩ := (ZK60.Circuit.liftO_exists _ fun _ _ => True).mp fun r =>
      let ⟨f, hf⟩ := hrow r; ⟨f, hf, trivial⟩
    exact ⟨pr, hpr⟩
  obtain ⟨pr, hsm⟩ := hsm_exists
  have ho : ZK60.Circuit.liftO (ZK60.Block.oSpec (S := shieldShape c) pr (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.oSpec]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 1 _ (by show 1 ≤ 12; omega)
  have hao : ZK60.Circuit.liftO (ZK60.Block.aoSpec (oneExpPubS (shieldShape c)) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.aoSpec, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ c.ao + 14; omega)
  have hx1 : ZK60.Circuit.liftO (ZK60.Block.x1Spec (S := shieldShape c) (fun _ => 0) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      show ZK60.Model.residual 0 0 = some 0; decide
  have hnormM : ZK60.Circuit.liftO (ZK60.Block.normM (oneExpPubS (shieldShape c)) (fun _ => 0))
      = some (fun _ => (49, fun _ => 0)) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => normTok_zero_shieldS c.cnM
  have hg : ZK60.Circuit.liftO (ZK60.Block.gSpec (oneExpPubS (shieldShape c)) (ZK60.Block.rowY fun _ => (49, fun _ => 0)))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.gSpec, ZK60.Block.rowY, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ hgate
  have hu : ZK60.Circuit.liftO (ZK60.Block.uSpec (oneExpPubS (shieldShape c)) (ZK60.Block.rowY fun _ => (49, fun _ => 0)))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.uSpec, ZK60.Block.rowY, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ 12; omega)
  have hh : ZK60.Circuit.liftO (ZK60.Block.hSpec (oneExpPubS (shieldShape c)) (fun _ => 0) (fun _ => 0))
      = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.hSpec]
      exact rq_zero_eqS _ _ (by show (shieldShape c).prodC.lo ≤ 0; unfold ZK60.Block.BlockShape.prodC; split_ifs <;> decide)
        (by show 0 ≤ (shieldShape c).prodC.hi; unfold ZK60.Block.BlockShape.prodC; split_ifs <;> decide)
        1 _ (by show 1 ≤ 16; omega)
  have hz : ZK60.Circuit.liftO (ZK60.Block.zSpec (oneExpPubS (shieldShape c)) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      simp [ZK60.Block.zSpec, oneExpPubS, zeroPub]
      exact rq_zero_eqS _ _ (by norm_num) (by norm_num) 0 _ (by show 1 ≤ c.z + 14; omega)
  have hx2 : ZK60.Circuit.liftO (ZK60.Block.x2Spec (S := shieldShape c) (fun _ => 0) (fun _ => 0)) = some (fun _ => 0) :=
    ZK60.Circuit.liftO_eq_some.mpr fun _ => by
      show ZK60.Model.residual 0 0 = some 0; decide
  unfold ZK60.Block.blockSpec
  rw [hnormA]; dsimp only [Option.bind]
  rw [hq]; dsimp only [Option.bind]
  rw [hk]; dsimp only [Option.bind]
  rw [hv]; dsimp only [Option.bind]
  rw [hqr]; dsimp only [Option.bind]
  rw [hkr]; dsimp only [Option.bind]
  rw [hs]; dsimp only [Option.bind]
  rw [hsm]; dsimp only [Option.bind]
  rw [ho]; dsimp only [Option.bind]
  rw [hao]; dsimp only [Option.bind]
  rw [hx1]; dsimp only [Option.bind]
  rw [hnormM]; dsimp only [Option.bind]
  rw [hg]; dsimp only [Option.bind]
  rw [hu]; dsimp only [Option.bind]
  rw [hh]; dsimp only [Option.bind]
  rw [hz]; dsimp only [Option.bind]
  exact hx2

private theorem admBlocksS_runSpecP :
    ZK60.RunShape.runSpecP admBlocksS (fun _ => 0) = some (fun _ => 0) := by
  have aux : ∀ cs : List ShieldLayer, (∀ c ∈ cs, c ∈ shieldExportU1) →
      ZK60.RunShape.runSpecP (cs.map fun c => (⟨shieldCal c, oneExpPubS _⟩ : RunBlock shieldS0)) (fun _ => 0)
        = some (fun _ => 0) := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      show (ZK60.Block.blockSpec (oneExpPubS (shieldShape c)) (fun _ => 0)).bind _ = some (fun _ => 0)
      rw [blockSpec_oneExpPubS_zero c (hcs c (List.mem_cons_self ..))]
      exact ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
  exact aux shieldExportU1 fun _ h => h

private theorem admRunS_outCSpec :
    ZK60.Out.outCSpec admRunS.out (fun _ => 0) = some 0 := by
  have hss : ZK60.Circuit.ssOf 1 (fun _ : Fin shieldS0.d => (0 : ℤ)) = 1 := by
    simp [ZK60.Circuit.ssOf]
  have hw : ZK60.Model.isqrtWitness 1 = (1, 0, 2) := by
    unfold ZK60.Model.isqrtWitness
    show ((Nat.sqrt 1 : ℤ), 1 - (Nat.sqrt 1 : ℤ) * (Nat.sqrt 1 : ℤ),
      2 * (Nat.sqrt 1 : ℤ) - (1 - (Nat.sqrt 1 : ℤ) * (Nat.sqrt 1 : ℤ))) = (1, 0, 2)
    norm_num
  have hok : ZK60.Circuit.NormOK 1 := by
    unfold ZK60.Circuit.NormOK
    rw [hw]
    decide
  have helem : ZK60.Model.fnormElem 0 1 1 32 1 0 = some (0, 1, 0) := by
    refine ZK60.Out.fnormElem_eq_some.mpr ?_
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num
  have hfn : ZK60.Out.fnormTok 1 1 1 0 (fun _ : Fin shieldS0.d => (0 : ℤ)) = some (1, fun _ => 0) := by
    unfold ZK60.Out.fnormTok
    rw [hss, ite_eq_left ⟨fun _ => ⟨by norm_num, by norm_num⟩, hok⟩, hw]
    have hlift : ZK60.Circuit.liftO (fun _ : Fin shieldS0.d => (ZK60.Model.fnormElem 0 1 1 32 1 0).map Prod.fst)
        = some (fun _ => 0) :=
      ZK60.Circuit.liftO_eq_some.mpr fun _ => by rw [helem]; rfl
    rw [hlift]
    rfl
  unfold ZK60.Out.outCSpec admRunS
  dsimp only
  rw [hfn]
  have hm : ZK60.Out.margin (n := shieldS0.d) ⟨fun _ => 0, 0, 1, 1, 1, 0, 5⟩ (fun _ => 0) = 0 := by
    simp [ZK60.Out.margin]
  rw [Option.map_some, hm]
  rfl

/-- **Concrete admissible input**: `admRunS` accepts `admTokS` with verdict `0`. -/
theorem admTokS_admissible : classifySpecP admRunS admTokS = some 0 := by
  unfold classifySpecP
  rw [admTokS_inSpec]
  change (ZK60.RunShape.runSpecP admBlocksS (fun _ => 0)).bind _ = some 0
  rw [admBlocksS_runSpecP]
  exact admRunS_outCSpec

/-! ## Non-vacuity -/

/-- The out-of-vocabulary token input `2^17` at every position. -/
def oobTokS : shieldS0.Tok → ℕ := fun _ => 2 ^ 17

theorem oobTokS_refused : classifySpecP admRunS oobTokS = none := by
  unfold classifySpecP ZK60.TokenRun.inSpec
  have hnot : ¬ (∀ t : shieldS0.Tok, oobTokS t < admRunS.inp.V) := by
    intro h
    have h0 := h ⟨0, by decide⟩
    change 2 ^ 17 < 131072 at h0
    omega
  simp [hnot]

/-- Non-vacuity. Fixture: a token input; premise: it is `admTokS`; conclusion: the run of vocabulary `131072` accepts
it with verdict `0`, and (failure control) refuses the out-of-vocabulary input. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := shieldS0.Tok → ℕ
  premises tok := tok = admTokS
  honestAccepts tok := admRunS.inp.V = 131072 ∧ classifySpecP admRunS tok = some 0 ∧
    classifySpecP admRunS oobTokS = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨admTokS, rfl, admRunS_V, admTokS_admissible, oobTokS_refused⟩

end ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
