/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, a link of part (1): **the bind's values
batched at the draws ARE the executable's batched target** (`BatFinJ.batFin_J`'s named link `hTt`), at J's installed
block parameters.

The child's running target starts from `firstTarget (datB P x).v θ = Σ_q θ_q·v_q` (the bind's values `vfJ`, the
tower's claim values padded to `wT`); the executable's `claimBatch` returns `Σ_i w_i·value_i` over the batch's claim
list. Here:

* `oneSite_value` (a site claim's mapped value is the claim's value), `bal_value_J` (the LogUp balance claim's value
  at `jPk` is zero, as `mapBlockClaims` maps it), **`towerV_batch`** (the tower's claim values ARE the batch's claim
  values, claim by claim, `mapBlockClaims_ok` and `forall₂_getD` as in `ClaimHC.towerC_terms`);
* `foldTg_toK`, **`claimBatch_tg`** (an accepting `claimBatch`'s target read in `K` is `Σ_i w_i·value_i`);
* `firstTarget_padV` (the padded values' batch is the sum over the real claims);
* **`hTt_J`**: `firstTarget ((jfI ..).datB Pl x).v θ = tgt.toK U` on J's acceptance, with the claims reader's link
  `hx : x.2.2 = acc` (as in `FirstJ.jfJL_hW`) and the draws' reading link `hθ` (as in `jfJ_tabJ`).

No new premise; no probability bound. Witness `nonVacuity`: `claimBatch` at one claim of value `1` and draw `1` (width
`3`, `k = 1`) returns the target `1`, and with the draw `0` refused when zero draws are not allowed (failure fixture).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.OldPosJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.TgtValJ

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp TermJ WTerm BlockSrc claimBatch canon_add Role guard_some_iff)
open ZK60.J.Blk (towerClaims towerV)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (batchCl zipSum_range)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimHC (mapM_forall₂ mapBlockClaims_ok forall₂_getD)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. The tower's values are the batch's -/

/-- **A site claim's mapped value is the claim's value.** -/
theorem oneSite_value {g : SourceLayout} {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {v : Fp2}
    (h : oneSite g z = some (o, ts, v)) : v = z.value := by
  unfold oneSite at h
  rcases hm : (z.parts.take (z.parts.length - 2)).head? with _ | main
  · simp [hm] at h
  rcases hd : z.parts.drop (z.parts.length - 2) with _ | ⟨re, _ | ⟨im, _ | ⟨x, rest⟩⟩⟩
  · simp [hm, hd] at h
  · simp [hm, hd] at h
  rotate_left
  · simp [hm, hd] at h
  simp only [hm, hd, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, -, _, -, -, -, -, -, -, -, tss, -, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  exact heq.2.2.symm

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **The tower's claim values are the batch's claim values**, claim by claim, when the LogUp balance claim's value is
zero (`mapBlockClaims` maps it with value zero). -/
theorem towerV_batch (P : BlockParams) (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h P.logupSumClaim = some src)
    (hz0 : P.logupSumClaim.value = Fp2.zero) (q : Fin (towerClaims P acc).length) :
    towerV U P acc q = ((batchCl [(0, src.a), (36, src.h)]).getD q.1 (0, ([], Fp2.zero))).2.2.toK U := by
  obtain ⟨ma, mh, tss, hma, hmh, -, hsa, hsh⟩ := mapBlockClaims_ok hsrc
  let R : Cm × Block.ZClaim → ℕ × (List TermJ × Fp2) → Prop := fun x y => y.2.2 = x.2.value
  have hA : List.Forall₂ R (acc.claims.a.map fun c => (Cm.a, c)) ((ma.map Prod.snd).map fun c => (0, c)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine (mapM_forall₂ _ _ ma hma).imp fun z m hzm => ?_
    obtain ⟨o, ts, v⟩ := m
    exact oneSite_value hzm.2
  have hH : List.Forall₂ R (acc.claims.h.map fun c => (Cm.h, c)) ((mh.map Prod.snd).map fun c => (36, c)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine (mapM_forall₂ _ _ mh hmh).imp fun z m hzm => ?_
    obtain ⟨o, ts, v⟩ := m
    exact oneSite_value hzm.2
  have hB : R (Cm.h, P.logupSumClaim) (36, (tss.flatten, Fp2.zero)) := hz0.symm
  have hall : List.Forall₂ R (towerClaims P acc) (batchCl [(0, src.a), (36, src.h)]) := by
    have e : batchCl [(0, src.a), (36, src.h)]
        = (ma.map Prod.snd).map (fun c => (0, c)) ++ ((mh.map Prod.snd).map (fun c => (36, c))
          ++ [(36, (tss.flatten, Fp2.zero))]) := by
      simp [batchCl, hsa, hsh]
    rw [e]
    unfold towerClaims
    rw [List.append_assoc]
    exact List.rel_append hA (List.rel_append hH (List.Forall₂.cons hB List.Forall₂.nil))
  have hq := forall₂_getD (0, ([], Fp2.zero)) hall q.1 q.2
  show ((towerClaims P acc)[q.1]'q.2).2.value.toK U = _
  rw [← hq]

/-! ## 2. The executable's batched target in `K` -/

include hU in
/-- The batched target's fold read in `K`: its start plus the sum of draw times value. -/
theorem foldTg_toK : ∀ (l : List ((ℕ × (List TermJ × Fp2)) × Fp2)) (s : Fp2), s.Canon →
    (l.foldl (fun s p => s.add (p.2.mul p.1.2.2)) s).toK U
      = s.toK U + (l.map fun p => p.2.toK U * p.1.2.2.toK U).sum
  | [], s, _ => by simp
  | p :: l, s, hs => by
    rw [List.foldl_cons, foldTg_toK l _ (canon_add _ _), Fp2.toK_add U _ _ hs (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU, List.map_cons, List.sum_cons]
    ring

include hU in
/-- **An accepting `claimBatch`'s target read in `K`** is the sum over the batch's claims of draw times value. -/
theorem claimBatch_tg {k width : ℕ} {az : Bool} {groups : List (ℕ × List (List TermJ × Fp2))} {ws : List Fp2}
    {tg : Fp2} {ts : List WTerm} (h : claimBatch k width az groups ws = some (tg, ts)) :
    tg.toK U = ∑ i ∈ range (batchCl groups).length,
      (ws.getD i Fp2.zero).toK U * ((batchCl groups).getD i (0, ([], Fp2.zero))).2.2.toK U := by
  unfold claimBatch at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, hl, -, -, rfl, -⟩ := h
  rw [foldTg_toK U hU _ _ Fp2.canon_zero, Fp2.toK_zero, zero_add]
  exact zipSum_range (fun p : (ℕ × (List TermJ × Fp2)) × Fp2 => p.2.toK U * p.1.2.2.toK U)
    (0, ([], Fp2.zero)) Fp2.zero _ ws hl

/-- **The padded values' batch is the sum over the real claims.** -/
theorem firstTarget_padV {n wT : ℕ} (hn : n ≤ wT) (v : Fin n → K) (θ : Fin wT → K) :
    ZK60.B6b.firstTarget (padV v wT) θ = ∑ i ∈ range n, if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ * v ⟨i, h⟩
      else 0 := by
  unfold ZK60.B6b.firstTarget
  have hg : ∀ q : Fin wT, θ q * padV v wT q
      = (fun i : ℕ => if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ * v ⟨i, h⟩ else 0) q.1 := by
    intro q
    by_cases h : q.1 < n
    · simp only [padV, h, ↓reduceDIte]
    · simp only [padV, h, ↓reduceDIte, mul_zero]
  rw [Fintype.sum_congr _ _ hg, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ * v ⟨i, h⟩ else 0) wT,
    ← sum_range_add_sum_Ico _ hn]
  rw [sum_eq_zero (s := Ico n wT) fun i hi => by
    rw [dite_eq_right_iff.mpr fun h => absurd h (by have := (mem_Ico.mp hi).1; omega)], add_zero]

/-! ## 3. `hTt` at J's installed block parameters -/

section J

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **The LogUp balance claim's value at `jPk` is zero.** -/
theorem bal_value_J (k : ℕ) : (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim.value = Fp2.zero := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

variable [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

include hU in
/-- **`batFin_J`'s `hTt` at J's installed block parameters**: on an accepting claim map and `claimBatch`, with the
claims reader's list `x.2.2 = acc` and the draws' reading link `hθ`, the bind's values batched at `θ` are the
executable's batched target, read in `K`. -/
theorem hTt_J (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hnw : (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tgt : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tgt, ts))
    (hθ : ∀ q : Fin (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc) :
    ZK60.B6b.firstTarget ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A
      absOf nA dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U := by
  have hv : ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA
      dH posT rows xW2 rA rH Q hle k).datB Pl x).v
      = padV (towerV U (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT := by
    show (datLog tags L h64L A absOf nA dA dH posT rows (CfJ _ (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) wT)
      (vfJ U (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) wT) aRJ hRJ Pl x).v = _
    rw [← hx]
    unfold datLog
    split <;> rfl
  rw [hv, firstTarget_padV hnw, claimBatch_tg U hU hcb,
    ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ.batchCl_length _ acc hsrc]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length := mem_range.mp hi
  rw [dite_eq_left_of_eq_true (eq_true hi'), hθ ⟨i, hi'⟩,
    towerV_batch U _ acc hsrc (bal_value_J tag ioIn ioOut checkOpening Rp k) ⟨i, hi'⟩]

end J

end ZK60.Lib.SegmentRun.JTowerSound.TgtValJ

namespace ZK60.Lib.SegmentRun.JTowerSound.TgtValJ

open ZK60.Exec
open ZK60.B6b.TowerExec (claimBatch)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (batchCl)

/-- The component's non-vacuity (gate convention, module header): `claimBatch` at one claim of value `1`, draw `1`,
width `3`, `k = 1` returns the target `1`; at the draw `0` with zero draws not allowed it is refused. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := batchCl [(0, [([], Fp2.one)])] = [(0, ([], Fp2.one))]
  honestAccepts _ := (claimBatch 1 3 false [(0, [([], Fp2.one)])] [Fp2.one]).map Prod.fst = some (Fp2.zero.add
      (Fp2.one.mul Fp2.one))
    ∧ claimBatch 1 3 false [(0, [([], Fp2.one)])] [Fp2.zero] = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.TgtValJ
