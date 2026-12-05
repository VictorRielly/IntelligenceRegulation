/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S3a (profile J, `w16b6j-dev-v1`): **stage IN-C's IO semantics on J,
the algebraic base of IN-C's cover.**

W16R2's IN-C cover (`shd_hdinX_gen_w16`, `RunStgShieldU1InAlg.lean`) reads `B_in` through its boundary decoder
`bxUxVW16` at rows `38`; J's IN-C IO semantics is `jCsIOI` (`JRunProf.lean`): a `.out` (`B_in`) claim is `ioSem` on
J's plane `0` (census site `0`), a `.inp` claim is the input endpoint's functional `epX` (J keeps W16R2's input
endpoint; ruling 2026-12-05 01:32:00Z item (b)). Here, at `ev := jcsEv`:

* `jcsi_ioSem_val` (any census site): `ioSem`'s value on a one-slice private table's claim at the stage's words, in
  the field: the slice coefficient times `sel` times the extension of the site's plane at the claim point, plus the
  mask coefficient times the site's mask pair; `jcsi_ioSem_multi`: `0` for a table of more than one slice;
* **`jcsi_ioDeg`**: `StgCsIODeg` for `jCsIOI` at `ev := jcsEv`, given that the endpoint functional is W16R2's
  (`epX v = claimSem` of the endpoint matrix `XI v`, the extraction of ruling (b), made a definition-level equation
  `hepX`, not a conclusion) and that every admitted `.inp` table fits the endpoint's row log (`hpOk`);
* **`jcsi_bin_row`** (J's `B_in` reading): a `B_in` claim on IN-C's table `rhoC 5 12 ++ fixedC rEmb` at the cube
  point `(b, 0)` is the multilinear extension of J's plane `0` channel row `t = b mod 128` at the twelve embedding
  challenges (offset `4096·t`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OutC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.StageV
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_getD_map)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section IOVal

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`ioSem` reads a table of more than one slice as `0`.** -/
theorem jcsi_ioSem_multi (X : ℕ → K) (s : ℕ) (P : Block.BlockParams) (p : Block.Priv) (s0 s1 : ℕ × Fp2)
    (rest : List (ℕ × Fp2)) (hs : p.slices = s0 :: s1 :: rest) (point : List Fp2) (cd cm value : Fp2) :
    ioSem U jcsEv X s (Block.buildClaim P p point cd cm value) = 0 := by
  unfold ioSem
  split
  · next d m1 m2 h =>
    have hl := congrArg List.length h
    rw [Block.buildClaim_parts, hs] at hl
    simp at hl
  · rfl

/-- **`ioSem`'s value on a one-slice private table's claim at the stage's words**, at any census site. -/
theorem jcsi_ioSem_val (hU : U ^ 2 = algebraMap GF K 7) (X : ℕ → K) (s : ℕ) (P : Block.BlockParams)
    (p : Block.Priv) (sc0 : ℕ × Fp2) (hs : p.slices = [sc0]) {N : ℕ} (n e : ℕ) (hN : N = n + e) (x : Fin N → K) :
    ioSem U jcsEv X s (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)
      = (sc0.2.toK U * Block.selK n e x)
          * mleAt (fun b => X (ZK60.J.siteRow s * ZK60.J.width + sc0.1 + ZK60.B6b.TowerExec.rowIdx p.log b))
            (fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j)
        + Block.cmK n e x p.extRound * X (ZK60.J.maskPair s).1
        + Block.cmK n e x p.extRound * U * X (ZK60.J.maskPair s).2 := by
  set rho := (stgWords U hbij x).take n with hrho_def
  set es := (stgWords U hbij x).drop n with hes_def
  have hrho : rho.length = n := by simp [hrho_def, stgWords_length, hN]
  have hes : es.length = e := by simp [hes_def, stgWords_length, hN]
  have hleN : (rho ++ es).length ≤ N := by
    rw [hrho_def, hes_def, List.take_append_drop, stgWords_length]
  have hrc : ∀ a ∈ rho, a.Canon := fun a ha => stgWords_canon U hbij x a (List.mem_of_mem_take ha)
  have hec : ∀ a ∈ es, a.Canon := fun a ha => stgWords_canon U hbij x a (List.mem_of_mem_drop ha)
  have hx : (Block.xOf U (rho ++ es) : Fin N → K) = x := xOf_take_drop_stgWords U hbij n x
  have hxr : ∀ k, Block.xrK n x k = (rho.getD k Fp2.zero).toK U := by
    intro k; rw [← hx]; exact Block.xrK_xOf U n rho es hrho hleN k
  have hsel : (Block.oneMinusProd es).toK U = Block.selK n e x := by
    rw [← hx]; exact Block.toK_oneMinusProd U hU n e rho es hrho hes hleN hec
  have hcm : (Block.maskCoef es p.extRound).toK U = Block.cmK n e x p.extRound := by
    rw [← hx]; exact Block.toK_maskCoef U hU n e rho es hrho hes hleN hec p.extRound
  have hpt : (fun j : Fin p.log => ((Block.claimPoint p rho).map (Fp2.toK U)).getD j 0)
      = fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j := by
    funext j
    rw [jcso_getD_map U, Block.claimPoint_getD_toK U p rho hrc _ hxr]
  unfold ioSem
  rw [Block.buildClaim_parts, hs]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold jcsEv jcsDyRead
  rw [hpt, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one, toK_fp2U, hsel, hcm]
  ring

/-- **`ioSem` at `ev := jcsEv` is affine in every draw coordinate on every private table's claim.** -/
theorem jcsi_ioSem_deg (hU : U ^ 2 = algebraMap GF K 7) (X : ℕ → K) (s : ℕ) (P : Block.BlockParams)
    {N : ℕ} (n e : ℕ) (hN : N = n + e) (p : Block.Priv) (hsl : p.slices ≠ [])
    (hvars : Block.varsOKb (p.coords.map Block.coordVar) = true) :
    IndDegLE 1 (fun x : Fin N → K => ioSem U jcsEv X s (Block.buildClaim P p
      (Block.claimPoint p ((stgWords U hbij x).take n))
      (Block.oneMinusProd ((stgWords U hbij x).drop n))
      (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)) := by
  obtain ⟨sc0, rest, hs⟩ := List.exists_cons_of_ne_nil hsl
  cases rest with
  | cons s1 rest' =>
    have e0 : (fun x : Fin N → K => ioSem U jcsEv X s (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)) = fun _ => 0 :=
      funext fun x => jcsi_ioSem_multi U X s P p sc0 s1 rest' hs _ _ _ _
    rw [e0]
    exact ZK60.StageX.IndDegLE.const 0
  | nil =>
    have e0 : (fun x : Fin N → K => ioSem U jcsEv X s (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero))
        = fun x => (sc0.2.toK U * Block.selK n e x)
            * mleAt (fun b => X (ZK60.J.siteRow s * ZK60.J.width + sc0.1 + ZK60.B6b.TowerExec.rowIdx p.log b))
              (fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j)
          + Block.cmK n e x p.extRound * X (ZK60.J.maskPair s).1
          + Block.cmK n e x p.extRound * U * X (ZK60.J.maskPair s).2 :=
      funext fun x => jcsi_ioSem_val U hbij hU X s P p sc0 hs n e hN x
    rw [e0]
    refine Block.indDegLE_one_of_affAt (fun i => ?_)
    have hfam := Block.ptFam_ptK (N := N) U n p.coords hvars i
    have hmle : Block.AffAt i (fun x : Fin N → K =>
        mleAt (fun b => X (ZK60.J.siteRow s * ZK60.J.width + sc0.1 + ZK60.B6b.TowerExec.rowIdx p.log b))
          (fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j)) := by
      unfold mleAt
      exact Block.AffAt.sum _ (fun b => (Block.affAt_eqFam hfam p.log _).mul_const (Block.constAt_const i _))
    refine Block.AffAt.add (Block.AffAt.add ?_ ?_) ?_
    · refine Block.AffAt.mul_or (Block.AffAt.const_mul (Block.constAt_const i _) (Block.affAt_selK n e i)) hmle ?_
      by_cases hi : n ≤ (i : ℕ)
      · refine Or.inr ?_
        unfold mleAt
        exact Block.ConstAt.sum _ (fun b => (Block.constAt_eqFam p.log _
          (fun a => Block.constAt_ptK U n p.coords i a (Or.inl hi))).mul (Block.constAt_const i _))
      · exact Or.inl ((Block.constAt_const i _).mul (Block.constAt_selK n e i (by omega)))
    · exact (Block.affAt_cmK n e i p.extRound).mul_const (Block.constAt_const i _)
    · exact ((Block.affAt_cmK n e i p.extRound).mul_const (Block.constAt_const i _)).mul_const
        (Block.constAt_const i _)

/-- **`StgCsIODeg` for J's IN-C IO semantics at `ev := jcsEv`**: `B_in` claims by `jcsi_ioSem_deg`; input endpoint
claims by W16R2's `indDegLE_claimSem_priv`, the endpoint functional being `claimSem` of the endpoint matrix (`hepX`). -/
theorem jcsi_ioDeg (hU : U ^ 2 = algebraMap GF K 7) {L : ℕ} (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos eLog : ℕ) (epX : StgVw L → Block.ZClaim → K) (Rr lcI QI : ℕ)
    (XI : StgVw L → Fin Rr → Fin (2 ^ lcI + QI) → K) (hepX : ∀ v z, epX v z = Link.claimSem U Rr lcI QI (XI v) z)
    (pOk : Block.Priv → Prop) (hpOk : ∀ p, pOk p → p.cm = .inp → min p.log eLog ≤ lcI) :
    StgCsIODeg U hbij eLog pOk (jCsIOI U jcsEv xJ pos epX) := by
  intro v P heLog N n e hN p hcm hok hsl hvars hcan
  rcases hcm with hcm | hcm
  · rw [hcm]
    have e0 : (fun x : Fin N → K => jCsIOI U jcsEv xJ pos epX v .inp (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero))
        = fun x => Link.claimSem U Rr lcI QI (XI v) (Block.buildClaim P p
          (Block.claimPoint p ((stgWords U hbij x).take n))
          (Block.oneMinusProd ((stgWords U hbij x).drop n))
          (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero) :=
      funext fun x => hepX v _
    rw [e0]
    have hmin : min p.log (Block.rowLog P p.cm) ≤ lcI := by
      have h := hpOk p hok hcm
      rw [hcm]
      simpa [Block.rowLog, heLog] using h
    exact indDegLE_claimSem_priv U hbij hU P Rr lcI QI (XI v) n e hN p hsl hmin hvars hcan
  · rw [hcm]
    exact jcsi_ioSem_deg U hbij hU _ 0 P n e hN p hsl hvars

end IOVal

/-! ## 2. J's `B_in` reading at IN-C's table -/

section BIn

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **J's `B_in` reading at IN-C's table** (J's analogue of the `B_in` case of `shdQzcR_vals_w16`): a `B_in` claim on
the table `⟨.out, [(0, 1)], 19, rhoC 5 12 ++ fixedC rEmb, mr, 0⟩` at the cube point `(b, 0)` is the multilinear
extension, at the twelve embedding challenges `rEmb`, of J's plane `0` channel row `t` (the last seven bits of `b`),
at absolute offset `4096·t`. -/
theorem jcsi_bin_row (hU : U ^ 2 = algebraMap GF K 7) (X : ℕ → K) (P : Block.BlockParams) {N : ℕ} (hN : N = 13)
    (b : Fin 12 → Bool) (rEmb : List Fp2) (mr : ℕ) :
    ioSem U jcsEv X 0 (Block.buildClaim P ⟨.out, [(0, Fp2.one)], 19, rhoC 5 12 ++ fixedC rEmb, mr, 0⟩
        (Block.claimPoint ⟨.out, [(0, Fp2.one)], 19, rhoC 5 12 ++ fixedC rEmb, mr, 0⟩
          ((stgWords U hbij (fun i : Fin N => (bit (cptS 12 b i) : K))).take 12))
        (Block.oneMinusProd ((stgWords U hbij (fun i : Fin N => (bit (cptS 12 b i) : K))).drop 12))
        (Block.maskCoef ((stgWords U hbij (fun i : Fin N => (bit (cptS 12 b i) : K))).drop 12) 0) Fp2.zero)
      = mleAt (fun c => X (msbIndex 7 (fun i : Fin 7 => b ⟨5 + i.val, by omega⟩) * 4096 + msbIndex 12 c))
          (fun c : Fin 12 => (rEmb.getD c.val Fp2.zero).toK U) := by
  have hNlt : 12 < N := by omega
  rw [jcsi_ioSem_val U hbij hU X 0 P _ (0, Fp2.one) rfl 12 1 (by omega) _]
  dsimp only
  rw [selK_cptS 12 b hN, cmK_cptS 12 b hN, Fp2.toK_one]
  have hpt : (fun a : Fin 19 => Block.ptK U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 b i) : K)))
        (rhoC 5 12 ++ fixedC rEmb) a.val)
      = Fin.append (fun i : Fin 7 => (bit (b ⟨5 + i.val, by omega⟩) : K))
          (fun c : Fin 12 => (rEmb.getD c.val Fp2.zero).toK U) := by
    funext a
    change Fin (7 + 12) at a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]
      have hi : (Fin.castAdd 12 i).val = i.val := rfl
      rw [hi]
      have hq : i.val < 12 - 5 := by have := i.isLt; omega
      rw [Block.ptK, List.getElem?_append_left (by simp [rhoC])]
      have h2 := ptK_rhoC U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 b i) : K))) 5 12 i.val hq
      unfold Block.ptK at h2
      rw [h2]
      exact xrK_cptS 12 b (5 + i.val) (by omega) hNlt
    · rw [Fin.append_right]
      have hi : (Fin.natAdd 7 i).val = 7 + i.val := rfl
      rw [hi, ptK_rhoC_fixed U _ 5 12 rEmb (7 + i.val) (by omega)]
      have hsub : 7 + i.val - (12 - 5) = i.val := by omega
      rw [hsub]
  rw [hpt]
  simp only [one_mul, zero_mul, add_zero]
  have h7 := Block.Join.W16.Qkv.mleAt_app' (a := 7) (b := 12)
    (fun c => X (ZK60.J.siteRow 0 * ZK60.J.width + 0 + ZK60.B6b.TowerExec.rowIdx (7 + 12) c))
    (fun i : Fin 7 => (bit (b ⟨5 + i.val, by omega⟩) : K)) (fun c : Fin 12 => (rEmb.getD c.val Fp2.zero).toK U)
  refine h7.trans ?_
  rw [mleAt_bit]
  apply congrArg (fun f : (Fin 12 → Bool) → K => mleAt f _)
  funext c
  apply congrArg X
  rw [jcs_packed_index]
  show 0 * ZK60.J.width + 0 + _ = _
  simp

end BIn

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp jcsoX)

/-- **At the installed reading IN-C's relation refuses** a first token that is not BOS (token `0`, BOS `1`). -/
theorem jcsi_in_bad (G : QB 0 → Dig) :
    ¬ jcsInRel (jcsoRp 1) (Exec.Block.Join.W16.piB GF) jcsPix0 (fun _ _ => 0) jcsoX G := by
  intro h
  have h0 := h.bos ⟨0, by decide⟩ rfl
  simp [jcsoRp] at h0

/-- **A member of IN-C's doom bound, evaluated below `1`**: every IN-C define draw contributes at most
`incDraws·sshDgI ≤ 80·451` (`ssh_inc_dg_count`) over `|K| ≥ gP`. -/
theorem jcsi_bound_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] :
    ((80 * 451 : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hK : 80 * 451 < Fintype.card K := by
    have hgf : Fintype.card GF ≤ Fintype.card K :=
      Fintype.card_le_of_injective _ (algebraMap GF K).injective
    have hgP : Fintype.card GF = gP := ZMod.card gP
    unfold gP at hgP
    omega
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): at J's installed carrier shape, column map and projection, IN-C's
relation refuses a non-BOS first token (the IN-C cover's doom premise is inhabited at the installed reading), and the
per-draw IN-C bound evaluates below `1` over the base field. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 0 → Dig
  premises G := ¬ jcsInRel (jcsoRp 1) (Exec.Block.Join.W16.piB GF) jcsPix0 (fun _ _ => 0) jcsoX G
  honestAccepts _ := ((80 * 451 : ℕ) : ℝ≥0∞) / Fintype.card GF < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, jcsi_in_bad _, jcsi_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC
