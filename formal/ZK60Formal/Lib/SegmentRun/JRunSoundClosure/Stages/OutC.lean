/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S2 (profile J, `w16b6j-dev-v1`): **stage OUT-C's cover on J.**

W16R2's OUT-C cover (`shd_outc_sat_rd_w16`, `shd_outc_doomAt_w16`, `RunStgShieldU1OutAlg.lean`) reads `B_out` through
its boundary decoder `bxUxVW16`; J has no `B` root, its OUT-C IO claims are `ioSem` on J's census matrix (`jCsIOO`,
`JRunProf.lean`). Here, with the concrete data evaluation `jcsEv` (S1, ruling 2026-12-05 01:32:00Z item (a)):

* `jcso_ioo_val`: the value `jCsIOO` gives a private `.inp` table's claim at the stage's words, in the field: the data
  slice's coefficient times `sel` times the multilinear extension of J's plane `26` at the claim point, plus the mask
  coefficient times J's mask pair of site `53` (`jcso_ioo_multi`: `0` when the table has more than one slice);
* **`jcso_ioDeg`**: `StgCsIODeg` for `jCsIOO` at `ev := jcsEv` (individual degree `≤ 1`; the claim point enters the
  extension multilinearly, `sel` and the mask coefficient are affine in the extension tail);
* **`jcso_identIn`** (J's `outc_identIn_w16`): OUTC-00's `In` table at the cube point `(c, 0)` is J's word
  `X (26·width + 4096·row + msbIndex c)` (at `(c, 0)` `sel = 1` and the mask coefficient is `0`, so the mask pair
  drops out).
* `jcso_io0_val`, **`jcso_io0_eq`** (J's `outc_io0_val_w16` / `outc_io0_eq_w16`): OUTC-00's define polynomial vanishing
  at every draw gives, at every `c`, `x(c) = X(26·width + 4096·row + msbIndex c)`, and `stgPlB … ocC_X … c = piB` of it.
* `jcsoData` (W16R2's `shdOutcDataW16` with `bout` J's plane `26` at the verdict row through `jXv`),
  `jcso_outC_of_parts`, **`jcso_sat_rd`** (J's `shd_outc_sat_rd_w16`) and **`jcso_doomAt`** (J's
  `shd_outc_doomAt_w16`): a non-doomed OUT-C reading gives `OutCSat` on J's plane `26`; a failing `OutCSat` dooms every
  reading (`StgDoomAtV` with `sshΦO … (jCsIOO U jcsEv xJ pos)`). W16R2's TZC, DZC, margin, zero and bytes lemmas
  (`outc_tzc`, `outc_dzc_cb`, `outc_margin`, `shd_outc_zero_rdA`, `shd_outc_bytes_rd`) are reused unchanged: they
  take the IO semantics as an argument. Locality of `jCsIOO` needs J's root position before OUT-C's header end
  (`hpos`, `vwLoc_jCsIOO`).
* `jcso_tie`, **`jcso_doom_of_not_rel`** (S2's conclusion): at the installed reading (`π := piB`,
  `pix0 := jcsPix0`), a refused `jcsOutRel` (S1) dooms every OUT-C reading, given the verdict bound `b ≤ 1` (premise
  (d), ruling 2026-12-05 01:32:00Z: named until J's verifier model carries `vdChk_le`), OUT-C's public data matching
  `Rp.out` / `Rp.row`, and the view's matrix being J's (`hX : jXv xJ pos (view) = X G`; S4 supplies it on J's run).

Still open: the Fiat–Shamir bound of the doom event on J's transcript (S4), OUT-C after its head (S5), and `hX`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at J's installed carrier shape, column map and projection, OUT-C's
relation refuses the zero matrix at threshold `1` (`jcso_out_bad`: the doom premise is inhabited), and a member of the
doom event's bound, the highest-degree define draw `23·12/|K|`, evaluates below `1` (`jcso_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages
import ZK60Formal.RunStgShieldU1OutAlg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.StageV
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. `jCsIOO`'s value on a private table's claim -/

section IOVal

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ}

/-- A mapped list read with default `0` is the mapped default read. -/
theorem jcso_getD_map (l : List Fp2) (j : ℕ) : (l.map (Fp2.toK U)).getD j 0 = (l.getD j Fp2.zero).toK U := by
  cases h : l[j]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h, Fp2.toK_zero]

/-- **A table with more than one slice is read as `0`** (`ioSem` reads a claim of exactly three parts). -/
theorem jcso_ioo_multi (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (v : StgVw L)
    (P : Block.BlockParams) (p : Block.Priv) (s0 s1 : ℕ × Fp2) (rest : List (ℕ × Fp2))
    (hs : p.slices = s0 :: s1 :: rest) (point : List Fp2) (cd cm value : Fp2) :
    jCsIOO U jcsEv xJ pos v .inp (Block.buildClaim P p point cd cm value) = 0 := by
  show ioSem U jcsEv (jXv xJ pos v) (ZK60.J.sites - 1) (Block.buildClaim P p point cd cm value) = 0
  unfold ioSem
  split
  · next d m1 m2 h =>
    have hl := congrArg List.length h
    rw [Block.buildClaim_parts, hs] at hl
    simp at hl
  · rfl

/-- **`jCsIOO`'s value on a one-slice private table's claim at the stage's words**, in the field. -/
theorem jcso_ioo_val (hU : U ^ 2 = algebraMap GF K 7) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (v : StgVw L) (P : Block.BlockParams) (p : Block.Priv) (sc0 : ℕ × Fp2) (hs : p.slices = [sc0])
    {N : ℕ} (n e : ℕ) (hN : N = n + e) (x : Fin N → K) :
    jCsIOO U jcsEv xJ pos v .inp (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)
      = (sc0.2.toK U * Block.selK n e x)
          * mleAt (fun b => jXv xJ pos v (ZK60.J.siteRow (ZK60.J.sites - 1) * ZK60.J.width + sc0.1
              + ZK60.B6b.TowerExec.rowIdx p.log b))
            (fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j)
        + Block.cmK n e x p.extRound * jXv xJ pos v (ZK60.J.maskPair (ZK60.J.sites - 1)).1
        + Block.cmK n e x p.extRound * U * jXv xJ pos v (ZK60.J.maskPair (ZK60.J.sites - 1)).2 := by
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
  show ioSem U jcsEv (jXv xJ pos v) (ZK60.J.sites - 1) _ = _
  unfold ioSem
  rw [Block.buildClaim_parts, hs]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold jcsEv jcsDyRead
  rw [hpt, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one, toK_fp2U, hsel, hcm]
  ring

/-- **`StgCsIODeg` for J's OUT-C IO semantics at `ev := jcsEv`**: every IO table's claim value is affine in each draw
coordinate (for every table predicate `pOk`). -/
theorem jcso_ioDeg (hU : U ^ 2 = algebraMap GF K 7) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos eLog : ℕ) (pOk : Block.Priv → Prop) :
    StgCsIODeg U hbij eLog pOk (jCsIOO U jcsEv xJ pos) := by
  intro v P _ N n e hN p hcm _ hsl hvars _
  rcases hcm with hcm | hcm
  · rw [hcm]
    obtain ⟨sc0, rest, hs⟩ := List.exists_cons_of_ne_nil hsl
    cases rest with
    | cons s1 rest' =>
      have e0 : (fun x : Fin N → K => jCsIOO U jcsEv xJ pos v .inp (Block.buildClaim P p
          (Block.claimPoint p ((stgWords U hbij x).take n))
          (Block.oneMinusProd ((stgWords U hbij x).drop n))
          (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)) = fun _ => 0 :=
        funext fun x => jcso_ioo_multi U xJ pos v P p sc0 s1 rest' hs _ _ _ _
      rw [e0]
      exact ZK60.StageX.IndDegLE.const 0
    | nil =>
      have e0 : (fun x : Fin N → K => jCsIOO U jcsEv xJ pos v .inp (Block.buildClaim P p
          (Block.claimPoint p ((stgWords U hbij x).take n))
          (Block.oneMinusProd ((stgWords U hbij x).drop n))
          (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero))
          = fun x => (sc0.2.toK U * Block.selK n e x)
              * mleAt (fun b => jXv xJ pos v (ZK60.J.siteRow (ZK60.J.sites - 1) * ZK60.J.width + sc0.1
                  + ZK60.B6b.TowerExec.rowIdx p.log b))
                (fun j : Fin p.log => Block.ptK U (Block.xrK n x) p.coords j)
            + Block.cmK n e x p.extRound * jXv xJ pos v (ZK60.J.maskPair (ZK60.J.sites - 1)).1
            + Block.cmK n e x p.extRound * U * jXv xJ pos v (ZK60.J.maskPair (ZK60.J.sites - 1)).2 :=
        funext fun x => jcso_ioo_val U hbij hU xJ pos v P p sc0 hs n e hN x
      rw [e0]
      refine Block.indDegLE_one_of_affAt (fun i => ?_)
      have hfam := Block.ptFam_ptK (N := N) U n p.coords hvars i
      have hmle : Block.AffAt i (fun x : Fin N → K =>
          mleAt (fun b => jXv xJ pos v (ZK60.J.siteRow (ZK60.J.sites - 1) * ZK60.J.width + sc0.1
              + ZK60.B6b.TowerExec.rowIdx p.log b))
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
  · have e0 : (fun x : Fin N → K => jCsIOO U jcsEv xJ pos v p.cm (Block.buildClaim P p
        (Block.claimPoint p ((stgWords U hbij x).take n))
        (Block.oneMinusProd ((stgWords U hbij x).drop n))
        (Block.maskCoef ((stgWords U hbij x).drop n) p.extRound) Fp2.zero)) = fun _ => 0 := by
      funext x
      rw [hcm]
      rfl
    rw [e0]
    exact ZK60.StageX.IndDegLE.const 0

/-- **OUT-C's IO identity on J** (J's `outc_identIn_w16`): OUTC-00's `In` table at the cube point `(c, 0)` is J's word
at plane `26`, column `4096·row + msbIndex c` (at `(c, 0)` `sel = 1` and the mask coefficient is `0`). -/
theorem jcso_identIn (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (P : Block.BlockParams)
    (lc h Q e rA rH iA iH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw L)
    {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (r mr : ℕ) (hr : r < 128) :
    stgTabK U hbij P (stgCsv U tag h64 lc h Q e rA rH iA iH (jCsIOO U jcsEv xJ pos) w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits r 7 ++ rhoC 0 12, mr, 0⟩)
      = jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (r * 4096 + msbIndex 12 c)) := by
  unfold stgTabK stgTabW
  dsimp only
  rw [show ∀ z, stgCsv U tag h64 lc h Q e rA rH iA iH (jCsIOO U jcsEv xJ pos) w .inp z
      = jCsIOO U jcsEv xJ pos w .inp z from fun _ => rfl]
  rw [jcso_ioo_val U hbij hU xJ pos w P _ (0, Fp2.one) rfl 12 1 (by omega) _]
  dsimp only
  rw [selK_cptS 12 c hN, cmK_cptS 12 c hN]
  have hz : (fun j : Fin 19 => Block.ptK U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 c i) : K)))
      (fixedBits r 7 ++ rhoC 0 12) j.val) = fun a => (bit (Fin.append (msbBits 7 r) c a) : K) :=
    funext fun a => ptK_fixedBits_rho U (by omega) r c a
  rw [hz, mleAt_bit, Fp2.toK_one, jcs_outPlane]
  have hp : ZK60.B6b.TowerExec.rowIdx 19 (Fin.append (msbBits 7 r) c) = msbIndex 7 (msbBits 7 r) * 2 ^ 12
      + msbIndex 12 c := jcs_packed_index (msbBits 7 r) c
  rw [hp, msbIndex_msbBits 7 r hr]
  simp only [one_mul, mul_one, zero_mul, add_zero]
  norm_num

end IOVal

/-! ## 2. OUTC-00 on J: the `A_out` plane `X` is J's plane `26` at the verdict row -/

section IO0

open ZK60.Exec.Link ZK60.StageX ZK60.TokenRun ZK60.Exec.StageCheck
open ZK60.Exec.StageV (OutcPub outcLay ocC_X)

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **OUTC-00'S DEFINE POLYNOMIAL AT THE BITS OF `c`, ON J** (J's `outc_io0_val_w16`): the `A_out` plane `X` at `c`
minus J's word at plane `26`, column `4096·row + msbIndex c`. -/
theorem jcso_io0_val (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols) (hrow : Vo.pub.verdictRow < 128) (c : Fin 12 → Bool) :
    stgΦB U hbij P0 Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) (OutcV.bga ch) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0))
      = shdOutcA U tag h64 O rA iA ocC_X w c
        - jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c)) := by
  set y : Fin (P0.draws 0) → K := fun a => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0 with hy
  have hIO := jcso_ioDeg U hbij hU xJ pos Vo.bp.endpointLogN (OutcPrivIO Vo.pub)
  have hdraws : P0.draws 0 = 12 := by rw [hP.1]; exact hdB
  have hN : stgN P0 0 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.dBits + 1 = 13; omega
  have hsh : Block.slotShape Vo.bp 0 = (12, 1, 2) := by
    rw [show Block.slotShape Vo.bp 0 = (Vo.pub.dBits, 1, 2) from rfl, hdB]
  let restTabs : List Block.Tab :=
    [.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩]
  have hdef : Vo.bp.define 0 ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, []⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take 12) 0 :: restTabs, ioPoly, []⟩ := by
    have h := outcDefIO_ok Vo.pub Vo.geo (stgWords U hbij y)
    rw [hdB, hlift, htB, hbo] at h
    exact h
  have hok : ∀ t ∈ restTabs, TabPrivOK (OutcPrivIO Vo.pub) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht
    · have e := tabPrivOK_outc_io0 Vo.pub Vo.geo.bOutRow
      rw [hbo, htB, hdB] at e
      exact e
    · exact absurd ht List.not_mem_nil
  have hcanT : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  let polyK : (ℕ → K) → K := fun g => g 0 * (g 1 - g 2)
  have hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (ioPoly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0) := by
    intro vals hv
    show ((vg vals 0).mul ((vg vals 1).sub (vg vals 2))).toK U = _
    rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 1) (vg_canon hv 2), vg_toK_map, vg_toK_map, vg_toK_map]
  have hpDeg : ∀ g : ℕ → (Fin (stgN P0 0) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE 2 (fun x => polyK (fun idx => g idx x)) := by
    intro g hg
    exact IndDegLE.mul (hg 0) (IndDegLE.sub (hg 1) (hg 2))
  have hfit : tabsFit 12 restTabs := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    · exact absurd ht List.not_mem_nil
  have hev := stgΦB_sa_eval U hbij hU tag h64 P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (OutcPrivIO Vo.pub) (jCsIOO U jcsEv xJ pos) w hlt hIO (OutcV.bga ch) [] 0 12 1
    2 12 rfl (by omega) le_rfl rfl hsh restTabs ioPoly y hdef hok hcanT polyK hpK hpDeg
  rw [hev, ite_eq_left hfit]
  have hcube := cube_eqDraw_single (M := P0.draws 0) (N := stgN P0 0) 12 (by omega) hN y c
    (fun a ha => by
      show (if h : a < 12 then (bit (c ⟨a, h⟩) : K) else 0) = _
      rw [dite_eq_left ha])
    (fun x : Fin (stgN P0 0) → K =>
      (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 0 0
      - (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 1 0)
  have hcs' : cubeSum (fun x : Fin (stgN P0 0) → K => polyK (fun idx => match idx with
      | 0 => eqDrawK 12 12 1 (by omega) y x
      | j + 1 => (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
          (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD j 0))
      = cubeSum (fun x : Fin (stgN P0 0) → K => eqDrawK 12 12 1 (by omega) y x *
          ((restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 0 0
          - (restTabs.map (stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 1 0)) := rfl
  rw [hcs', hcube]
  show stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (jCsIOO U jcsEv xJ pos) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩)
    - stgTabK U hbij Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (jCsIOO U jcsEv xJ pos) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩) = _
  rw [outc_identAx U hbij tag h64 hU O Vo rA rH iA iH (jCsIOO U jcsEv xJ pos) w hGb hOL hldo hlc hN c _,
    jcso_identIn U hbij hU tag h64 Vo.bp ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH xJ pos w hN c _ _ hrow]

/-- **OUTC-00 AT EVERY POINT, ON J** (J's `outc_io0_eq_w16`): OUTC-00's define polynomial vanishing at every draw gives
`x(c) = X(26·width + 4096·row + msbIndex c)` in `K`, and in the base field `stgPlB … ocC_X … c = piB (that word)`. -/
theorem jcso_io0_eq (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols) (hrow : Vo.pub.verdictRow < 128)
    (hzero : ∀ y : Fin (P0.draws 0) → K, stgΦB U hbij P0 Vo.bp (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA rH iA iH (jCsIOO U jcsEv xJ pos) w) (OutcV.bga ch) [] 0 (stgWords U hbij y) = 0)
    (c : Fin 12 → Bool) :
    algebraMap GF K (stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c)
        = jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c))
      ∧ stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c
        = Exec.Block.Join.W16.piB K
          (jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c))) := by
  have h := hzero (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0)
  rw [jcso_io0_val U hbij tag h64 hU O P0 Vo hP ch rA rH iA iH xJ pos w hlt hGb hOL hldo hdB hlift htB hbo hlc hrow c,
    shdOutcA_alg] at h
  have e := sub_eq_zero.mp h
  refine ⟨e, ?_⟩
  rw [← e, Exec.Block.Join.W16.piB_alg]

end IO0

/-! ## 3. OUT-C's committed data on J, `OutCSat` at a non-doomed reading, and the doom -/

section OutSat

open ZK60.Exec.Link ZK60.StageX ZK60.TokenRun ZK60.Exec.StageCheck
open ZK60.Exec.StageV (OutcPub outcLay ocC_X ocC_D ocC_DSQ ocC_LIMB ocC_MULT)
open ZK60.Out (OutCPublic OutCSat sigOf)

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **Stage OUT-C's committed data at a view, on J**: the `A_out` planes at header index `iA` (as W16R2's) and, as
`B_out`'s verdict row, J's plane `26` at row `row` read at the view (`jXv`), projected by `piB`. -/
noncomputable def jcsoData (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos row : ℕ)
    (w : StgVw Lq) : OutCData 1 12 12 12 12 where
  D := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_D) 1 w
  Dsq := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_DSQ) 1 w
  limb := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB) 12 w
  pl := fun p => stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff (ocC_X + p.val)) 12 w
  mult := stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 w
  bout := fun c => Exec.Block.Join.W16.piB K
    (jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (row * 4096 + msbIndex 12 c)))

/-- **`OutCSat` from the slot facts, on J** (J's `shd_outC_of_parts_w16`). -/
theorem jcso_outC_of_parts (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos row : ℕ) (w : StgVw Lq) {d : ℕ} (P : OutCPublic d) (b : ℕ)
    (hd : d ≤ 4096) (hlim : 32 + P.limbs ≤ 4096)
    (hio : ∀ c, (jcsoData U tag h64 O iA xJ pos row w).pl 0 c = (jcsoData U tag h64 O iA xJ pos row w).bout c)
    (htzc : let Dt := jcsoData U tag h64 O iA xJ pos row w
      let L := shdOutcLay (algebraMap GF K) P b hd hlim
      Dt.Dsq L.z0 - Dt.D L.z0 * Dt.D L.z0 = 0 ∧
      Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 0) = 0 ∧
      2 * Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - l3 (tzcLimbs (algebraMap GF K) P b Dt L 2) = 0 ∧
      Dt.Dsq L.z0 + l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - (P.ceps : GF)
        = ∑ i, liveW (algebraMap GF K) P b Dt L 0 i * liveW (algebraMap GF K) P b Dt L 0 i)
    (hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (jcsoData U tag h64 O iA xJ pos row w)
      ((jcsoData U tag h64 O iA xJ pos row w).D (fun _ => false)) j (msbBits 12 i.val) = 0)
    (hmar : sigOf b * limbSum (fun j : Fin P.limbs =>
        (jcsoData U tag h64 O iA xJ pos row w).limb (msbBits 12 (32 + j.val))) + ((b : GF) + (P.c : GF))
      = ∑ i : Fin d, (jcsoData U tag h64 O iA xJ pos row w).pl 3 (msbBits 12 i.val) * (P.wΔ i : GF))
    (hB : AllBytes (jcsoData U tag h64 O iA xJ pos row w).limb (outcP1 (jcsoData U tag h64 O iA xJ pos row w))
      (outcP2 (jcsoData U tag h64 O iA xJ pos row w))) :
    OutCSat P (fun i => (jcsoData U tag h64 O iA xJ pos row w).bout (msbBits 12 i.val)) b := by
  obtain ⟨t1, t2, t3, t4⟩ := htzc
  exact outC_of_facts (algebraMap GF K) P b (jcsoData U tag h64 O iA xJ pos row w)
    (shdOutcLay (algebraMap GF K) P b hd hlim) hB
    ⟨fun c => hio c, t1, t2, t3, t4, fun i j => hdz i j, hmar⟩

variable [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`OutCSat` AT A NON-DOOMED OUT-C READING, ON J** (J's `shd_outc_sat_rd_w16`), at `τ`'s view, on J's plane `26` at
the verdict row. The IO semantics is `jCsIOO` at `ev := jcsEv`; its locality needs J's root before OUT-C's header end
(`hpos`). -/
theorem jcso_sat_rd (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12) (hrow : (F b).pub.verdictRow < 128)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrLen absOf
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
        (jCsIOO U jcsEv xJ pos)) sshDgO k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) [])
    (hlk : (stgLkSqV 2 hdrLen e absOf (shd_ΛO U tag h64 O hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (F b).bp core)) []) :
    OutCSat P (fun i => (jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
      (msbBits 12 i.val)) b := by
  have hIOl : VwLoc (hdrLen + (7 + 2)) (jCsIOO U jcsEv xJ pos) := vwLoc_jCsIOO U jcsEv xJ pos _ hpos
  obtain ⟨hch, -⟩ := stg_rd_chal key domain _ 2 hdrLen _ G τ hdr core ch rs hrd
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
  have hrs7 : 7 ≤ rs.length := by rw [hrsl, hslen, ← hP.2]; exact hsl
  have hmem : ∀ k, k < 7 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hd0 : 0 < P0.draws 0 := by rw [hP.1]; show 0 < (F b).pub.dBits; omega
  have hd2 : 0 < P0.draws 2 := by
    have h7 : P0.draws 2 = 7 := by rw [hP.1]; rfl
    omega
  have hd4' : 0 < P0.draws 4 := by rw [hP.1]; show 0 < (F b).pub.llo + 2 + 1; omega
  have hd5 : 0 < P0.draws 5 := by rw [hP.1]; show 0 < (F b).pub.ldo + 10 + 1; omega
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  set w := stgVw absOf lg τ with hw
  have hzk : ∀ k, k ∈ stgDrawing P0 → ∀ y : Fin (P0.draws k) → K,
      stgΦB U hbij P0 (F b).bp
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2)
          (jCsIOO U jcsEv xJ pos) w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := fun k hk =>
    shd_outc_zero_rdA U hbij key domain absOf tag h64 P0 F b n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
      _ hIOl G lg τ hdr core ch rs hrd hP hgt hgeom hW k hk (hal k hk)
  have hlim7 := outc_limbs_le7 P hPv
  have hkN := outc_kN_bd P hPv
  -- OUTC-00
  have hio : ∀ c, (jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow w).pl 0 c
      = (jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow w).bout c := fun c =>
    (jcso_io0_eq U hbij tag h64 hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) xJ pos w hlt hGb hOL hldo
      hdB hlift htB hbo hlc hrow (hzk 0 (hmem 0 (by norm_num) hd0)) c).2
  -- OUTC-02 TZC
  obtain ⟨t1, t2, t3, t4⟩ := outc_tzc U hbij tag h64 hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 2).map Block.SlotRec.draws) (hlen 2 (by norm_num)) (hzk 2 (hmem 2 (by norm_num) hd2)) hGb hOL hldo hlc
    hOlt P hceps hPv.cepsa hPv.cepsb hdd hd4
  -- OUTC-05 DZC
  have hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow w)
      ((jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow w).D (fun _ => false)) j (msbBits 12 i.val) = 0 :=
    fun i j => outc_dzc_cb U hbij tag h64 hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
      ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num)) (hzk 5 (hmem 5 (by norm_num) hd5)) hGb hOL hldo hlc
      P hg0 hcn htn hkN hPv.tn _ (fun _ _ => rfl) _ rfl (msbBits 12 i.val)
      (by rw [msbIndex_msbBits 12 i.val (lt_of_lt_of_le (by omega : i.val < 4096) (by norm_num)), hdd]; exact i.isLt) j
  -- OUTC-04 LZC: the margin
  have hmar := outc_margin U hbij tag h64 hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num)) (hzk 4 (hmem 4 (by norm_num) hd4')) hGb hOL hllo hldo
    hdB hlift hdPad hlc P b hb hverd hcc hPv.c hlim hlim7 hdd hd4 hwl hwD hPv.w
  -- the bytes
  have hB := shd_outc_bytes_rd U tag h64 key domain absOf O hdrLen e (fun _ => (F b).bp) OutcV.bga G lg τ hdr core ch
    rs hrd hlk
  exact jcso_outC_of_parts U tag h64 O hdrLen xJ pos (F b).pub.verdictRow w P b hd4 (by omega) hio
    ⟨t1, t2, t3, t4⟩ hdz hmar hB

/-- **OUT-C'S DOOM FROM A FAILING `OutCSat`, ON J** (J's `shd_outc_doomAt_w16`): if `X` is J's plane `26` at the
verdict row at `τ`'s view and `OutCSat P X b` fails, every OUT-C reading has a doomed entrant. -/
theorem jcso_doomAt (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rA rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12) (hrow : (F b).pub.verdictRow < 128)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (X : Fin d → GF) (hnot : ¬ OutCSat P X b)
    (htie : X = fun i => (jcsoData U tag h64 O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
        (msbBits 12 i.val)) :
    StgDoomAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga hostOf absOf Fst
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ pos))
      sshDgO e (shd_ΛO U tag h64 O hdrLen) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hcon
  rcases not_or.mp hcon with ⟨h1, h23⟩
  rcases not_or.mp h23 with ⟨h2, -⟩
  simp only [not_exists, not_and, not_not] at h1
  rw [not_not] at h2
  apply hnot
  rw [htie]
  exact jcso_sat_rd U tag h64 hbij hU key domain absOf O P0 F b n0 hdrLen rH e xJ pos hpos G lg τ hdr
    core ch rs hrd hP hgt hgeom hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt hrow P hPv hb hverd hcc
    hlim hdd hd4 hwl hwD hg0 hcn htn hceps h1 h2

end OutSat

/-! ## 4. OUT-C's relation on J (`jcsOutRel`, S1) refused gives the doom -/

section Rel

open ZK60.Exec.Link ZK60.StageX ZK60.TokenRun ZK60.Exec.StageCheck
open ZK60.Exec.StageV (OutcPub outcLay)
open ZK60.Out (OutCPublic OutCSat)
open ZK60.RunShape.Shield (shieldS0)

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **The stage's reading of `B_out` is `jcsOutRel`'s**: at the installed column map `jcsPix0` and projection `piB`,
J's plane `26` at the public row is the OUT-C data's verdict row, wherever the view's matrix is J's matrix. -/
theorem jcso_tie (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos row : ℕ)
    (w : StgVw Lq) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (X : ℕ → K) (hrowR : row = Rp.row.val)
    (hX : jXv xJ pos w = X) :
    (fun i => jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 X ZK60.J.blocks (Rp.row, i))
      = fun i => (jcsoData U tag h64 O iA xJ pos row w).bout (msbBits 12 i.val) := by
  funext i
  have hi : i.val < 2 ^ 12 := by
    have h1 : i.val < 3072 := i.isLt
    omega
  unfold jcsPlane jcsoData
  dsimp only
  rw [msbIndex_msbBits 12 i.val hi, hX, hrowR, jcsPix0_eq]

variable [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUT-C'S DOOM FROM A REFUSED `jcsOutRel`, ON J** (S2's conclusion): at the installed reading (`π := piB`,
`pix0 := jcsPix0`), with the statement's verdict bound `b ≤ 1` (premise (d), ruling 2026-12-05 01:32:00Z: the
statement construction's check `ClassifyRunStatement::new_chunk`, `vdChk_le`, named here until J's verifier model
carries it), OUT-C's public data `(F b)` matching `Rp.out` and `Rp.row`, and the view's matrix being J's matrix (`hX`),
a refused `jcsOutRel` dooms every OUT-C reading at `τ`. -/
theorem jcso_doom_of_not_rel (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rA rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    -- premise (d): the statement's verdict bound
    (hb : b ≤ 1)
    (hverd : (F b).pub.verdict = b) (hrowR : (F b).pub.verdictRow = Rp.row.val)
    (hcc : (F b).pub.c = Rp.out.c) (hlim : (F b).pub.limbs = Rp.out.limbs) (hdd : (F b).pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ (F b).pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, (F b).pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = (F b).pub.g0) (hcn : Rp.out.cn = (F b).pub.cn) (htn : Rp.out.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = Rp.out.ceps)
    (X : (QB Lq → Dig) → ℕ → K) (hX : jXv xJ pos (stgVw absOf lg τ) = X G)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b X G) :
    StgDoomAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga hostOf absOf Fst
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ pos))
      sshDgO e (shd_ΛO U tag h64 O hdrLen) G lg τ := by
  have hrow : (F b).pub.verdictRow < 128 := by rw [hrowR]; exact Rp.row.isLt
  have hns : ¬ OutCSat Rp.out (fun i => jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 (X G) ZK60.J.blocks (Rp.row, i))
      b := fun h => hnot ⟨hb, h⟩
  exact jcso_doomAt U tag h64 hbij hU key domain absOf O P0 F b n0 hdrLen rA rH e xJ pos hpos hostOf Fst hrA G lg τ hP
    hgt hgeom hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt hrow Rp.out hPv hb hverd hcc hlim hdd
    (by decide) hwl hwD hg0 hcn htn hceps _ hns
    (jcso_tie U tag h64 O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ) Rp (X G) hrowR hX)

end Rel

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.RunShape.Shield (shieldS0)

/-- The fixture's OUT-C data at the installed carrier shape (`d = 3072`): zero weights, threshold `c`, no limb. -/
def jcsoOutP (c : ℤ) : ZK60.Out.OutCPublic shieldS0.d := ⟨fun _ => 0, c, 0, 0, 0, 0, 0⟩

/-- The fixture's run data at the installed carrier shape, threshold `c`, public row `0`. -/
def jcsoRp (c : ℤ) : ZK60.RunShape.ClassifyRunPublicP shieldS0 :=
  ⟨⟨2, 1, fun _ _ => 0, fun _ => false, fun _ => 0, 0⟩, [], jcsoOutP c, ⟨0, by decide⟩⟩

/-- The fixture's matrix: zero, in the base field. -/
def jcsoX : (QB 0 → Dig) → ℕ → GF := fun _ _ => 0

/-- **At the installed reading the OUT-C relation refuses** the zero matrix at threshold `1` with verdict `0` (the
verdict identity `0 = σ·δ + 1` fails): the refusal `jcso_doom_of_not_rel` starts from is inhabited at J's shape,
column map and projection. -/
theorem jcso_out_bad (G : QB 0 → Dig) :
    ¬ jcsOutRel (jcsoRp 1) (Exec.Block.Join.W16.piB GF) jcsPix0 0 jcsoX G := by
  rintro ⟨-, D, y, -, δ, ⟨bl, hδ, -⟩, hΔ⟩
  rw [ncs_sum0 (n := (jcsoRp 1).out.limbs) rfl] at hδ
  subst hδ
  simp [jcsoRp, jcsoOutP] at hΔ

/-- **A member of the doom event's bound, evaluated below `1`**: OUT-C's highest-degree define draw (slot `5`, `ldo + 11 =
23` draws of degree `sshDgO 5 = 12`) contributes `23·12/|K|`, which is below `1` over every extension of the base
field (`|K| ≥ gP`). (The doom event's full Fiat–Shamir bound is S4's.) -/
theorem jcso_bound_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] :
    ((23 * sshDgO 5 : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hK : 23 * sshDgO 5 < Fintype.card K := by
    have hgf : Fintype.card GF ≤ Fintype.card K :=
      Fintype.card_le_of_injective _ (algebraMap GF K).injective
    have hgP : Fintype.card GF = gP := ZMod.card gP
    have h5 : sshDgO 5 = 12 := rfl
    unfold gP at hgP
    omega
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): at J's installed carrier shape, column map `jcsPix0` and
projection `piB`, OUT-C's relation refuses the zero matrix at threshold `1` (so the doom lemma's premise is
inhabited at the installed reading), and a member of the doom event's bound evaluates below `1` over the base field. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 0 → Dig
  premises G := ¬ jcsOutRel (jcsoRp 1) (Exec.Block.Join.W16.piB GF) jcsPix0 0 jcsoX G
  honestAccepts _ := ((23 * sshDgO 5 : ℕ) : ℝ≥0∞) / Fintype.card GF < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, jcso_out_bad _, jcso_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC
