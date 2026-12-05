/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L6: **the weights premise `hW` of
`LaterRung.rung_hand` / `base_hand` discharged**, with the receiver's claim weights the executable's outgoing weights
(`laterWeights`, `B6bTowerExec.lean`) computed from the incoming batch and the reading's draws.

The draws enter as canonical words: each value the model's reader (`rungRdCode`) draws, `ε`, the fold points, the
positions and the BAT draws, is taken as its canonical word (`HonestClassify.ofK`). On the executable's run those words
ARE the executable's draws: the reader's values are `challenge_fp2` of the digests read in `K` (the tower lane's
`eps_rd`, `rho_rd`, `beta_rd`, `pos_rd`, `RdExec.lean`) and canonical words agree when their readings in `K` do
(`Fp2.toK_injective`, `challengeFp2Of_canon`); that identification belongs to the executable inclusion (record item 2).

**What is defined and proved.**
* `wEps`, `wPts`, `wSc`, `wPairs`: the reading's draws as canonical words (the pairs carry the position as a number);
  `outW` (the outgoing weights: `generatorWeights` on the pairs, then `laterWeights` with the incoming weights
  `padded` and folded at the points), `outB` (the incoming batch with the next shape and the outgoing weights);
* `nrmB` (a batch normalised to a shape: canonical words, `rows·width` of them), `nrmB_shape` (it meets `hin`),
  `batchWt_nrmB` (it keeps the table of a batch already of that shape): the W2 statement reader's batch;
* `addPrefix_length`, `laterWeights_length`, `gw_some` (`generatorWeights` succeeds on the geometry and on positions
  inside the domain), **`outB_shape`** (the outgoing batch has the next rung's rows, width, `rows·width` canonical
  weights: the premise `hin` of the next application);
* **`hW_out`**: for every statement `x` and EVERY reading `r` (complete or not), the next claim at
  `batchWt (outB (bIn x) r)` on a table `X` is the rung's `nextVal` at the reading's draws on `fl X`: `hW` of
  `rung_hand` exactly; **`rung_hand_out`**: `rung_hand` with that receiver;
* `claimOut` (BASE's claim functional: `dotK` of the outgoing weights on the message cells), **`hWB_out`** (`hW` of
  `base_hand`), **`base_hand_out`**.
Premises: geometry (`hgeo`, `hh`, `hk`, `hrows`), the statement's incoming batch shaped and canonical (`hin`), and the
switch's read-outs on the next message's cells (`hsrc`, `huw`) with the encoder at each position the code's
coefficient form (`hencS`, `hencU`: `LaterNext.encLin_coefForm` + `divK_eq` at an instance). Each is a reading or a
shape of the instance; none carries a conclusion.

Fixtures (`nonVacuity`): `gw_some`'s premises at a one-cell shape with no pairs and its conclusion; `addPrefix_length`
at a two-entry list with a one-entry prefix. The module proves identities, no probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRung
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterNext
import ZK60Formal.HonestClassifySum

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterHw

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Lengths, and when `generatorWeights` succeeds -/

theorem addPrefix_length (w d : List Fp2) (h : d.length ≤ w.length) : (addPrefix w d).length = w.length := by
  show (vadd (w.take d.length) d ++ w.drop d.length).length = w.length
  rw [List.length_append, vadd_length, List.length_take, List.length_drop]
  omega

theorem laterWeights_length (s : Shp) (w coeff point : List Fp2) (sc eps : Fp2) (hcw : coeff.length ≤ w.length)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ w.length) :
    (laterWeights s w coeff point sc eps).length = w.length := by
  have h1 : (addPrefix w (coeff.map fun c => c.mul (sc.mul eps))).length = w.length :=
    addPrefix_length _ _ (by rw [List.length_map]; exact hcw)
  show ((addPrefix w (coeff.map fun c => c.mul (sc.mul eps))).take (s.width + s.pads)
    ++ addPrefix ((addPrefix w (coeff.map fun c => c.mul (sc.mul eps))).drop (s.width + s.pads))
      (maskTargetAdd point sc)).length = w.length
  rw [List.length_append, addPrefix_length _ _ (by rw [maskTargetAdd_length, List.length_drop, h1]; omega),
    List.length_take, List.length_drop, h1]
  omega

/-- **`generatorWeights` succeeds** when the NTT tables cover the source domain, the U part fits the next rung's
cells and every position is on the source domain. -/
theorem gw_some (nttLog : ℕ) (src : Shp) (mw : ℕ) (nxt : Shp) (pairs : List (ℕ × Fp2 × Fp2))
    (h1 : src.codeLog ≤ nttLog) (h2 : src.width + src.pads + mw + src.pads ≤ nxt.rows * nxt.width)
    (h3 : ∀ p ∈ pairs, p.1 < src.domain) : ∃ w, generatorWeights nttLog src mw nxt pairs = some w := by
  unfold generatorWeights
  dsimp only
  split_ifs with hc
  · exact ⟨_, rfl⟩
  · exact absurd (by simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]; exact ⟨⟨h1, h2⟩, h3⟩) hc

/-! ## 2. The reading's draws as canonical words, and the outgoing weights -/

section Out

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] (L : LRungP K μ ν M Sx) (gY : M → ν → K)

/-- `ε` drawn by the reader, as its canonical word. -/
noncomputable def wEps (r : List (List UInt8 × List Dig)) : Fp2 := ofK U hbij ((L.rd gY).eps (L.ldr r))

/-- The fold points drawn by the reader (`k` of them), as canonical words. -/
noncomputable def wPts (r : List (List UInt8 × List Dig)) : List Fp2 :=
  List.ofFn fun j : Fin L.k => ofK U hbij ((L.rd gY).rho (L.ldr r) j)

/-- The BAT scalar drawn by the reader, as its canonical word. -/
noncomputable def wSc (r : List (List UInt8 × List Dig)) : Fp2 := ofK U hbij ((L.rd gY).beta (L.ldr r) none)

/-- The batching pairs: each drawn position (as a number) with its two BAT draws as canonical words. -/
noncomputable def wPairs (r : List (List UInt8 × List Dig)) : List (ℕ × Fp2 × Fp2) :=
  List.ofFn fun q : Fin L.t => ((((L.rd gY).pos (L.ldr r) q : Fin (2 ^ L.h)) : ℕ),
    ofK U hbij ((L.rd gY).beta (L.ldr r) (some (q, false))), ofK U hbij ((L.rd gY).beta (L.ldr r) (some (q, true))))

/-- **The outgoing weights** (`replay`'s last line): `generatorWeights` on the pairs, then `laterWeights` with the
incoming weights `padded` and folded at the points; `[]` when `generatorWeights` refuses. -/
noncomputable def outW (nttLog : ℕ) (s nxt : Shp) (win : List Fp2) (r : List (List UInt8 × List Dig)) : List Fp2 :=
  match generatorWeights nttLog s s.maskWords nxt (wPairs U hbij L gY r) with
  | some w => laterWeights s w ((wPts U hbij L gY r).foldl shrink (padded s win)) (wPts U hbij L gY r)
      (wSc U hbij L gY r) (wEps U hbij L gY r)
  | none => []

/-- **The outgoing batch**: the incoming batch with the next shape and the outgoing weights. -/
noncomputable def outB (nttLog : ℕ) (s nxt : Shp) (b : Batch) (r : List (List UInt8 × List Dig)) : Batch :=
  { b with rows := nxt.rows, width := nxt.width, weights := outW U hbij L gY nttLog s nxt b.weights r }

/-- **A batch normalised to a shape**: the shape's rows and width, `rows·width` weights, each the canonical word of
the batch's weight read in `K` (target, transcript and policy kept). A statement reader returning `nrmB s b` meets
`hin` by construction (`nrmB_shape`) and keeps the batch's table when `b` already has the shape (`batchWt_nrmB`). -/
noncomputable def nrmB (s : Shp) (b : Batch) : Batch :=
  ⟨s.rows, s.width, List.ofFn (fun n : Fin (s.rows * s.width) => ofK U hbij ((b.weights.getD n Fp2.zero).toK U)),
    b.target, b.tr, b.allowZero⟩

theorem nrmB_shape (s : Shp) (b : Batch) :
    (nrmB U hbij s b).rows = s.rows ∧ (nrmB U hbij s b).width = s.width
      ∧ (nrmB U hbij s b).weights.length = s.rows * s.width ∧ ∀ a ∈ (nrmB U hbij s b).weights, a.Canon := by
  refine ⟨rfl, rfl, List.length_ofFn, fun a ha => ?_⟩
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp ha
  exact ofK_canon U hbij _

/-- **Normalising keeps the table** of a batch that already has the shape. -/
theorem batchWt_nrmB {R μ₀ : Type} [Fintype R] [Fintype μ₀] [DecidableEq R] [DecidableEq μ₀] (s : Shp) (b : Batch)
    (hr : b.rows = s.rows) (hw : b.width = s.width) (rowOf : ℕ → R) (colOf : ℕ → μ₀) :
    batchWt U (nrmB U hbij s b) rowOf colOf = batchWt U b rowOf colOf := by
  funext x c
  unfold batchWt
  show ∑ r ∈ range s.rows, ∑ i ∈ range s.width, _ = ∑ r ∈ range b.rows, ∑ i ∈ range b.width, _
  rw [hr, hw]
  refine sum_congr rfl fun r hr' => sum_congr rfl fun i hi => ?_
  have hlt : r * s.width + i < s.rows * s.width := by
    have h1 := mem_range.mp hr'
    have h2 := mem_range.mp hi
    calc r * s.width + i < r * s.width + s.width := by omega
      _ = (r + 1) * s.width := by ring
      _ ≤ s.rows * s.width := Nat.mul_le_mul_right _ h1
  have hg : (List.ofFn fun n : Fin (s.rows * s.width) => ofK U hbij ((b.weights.getD n Fp2.zero).toK U)).getD
      (r * s.width + i) Fp2.zero = ofK U hbij ((b.weights.getD (r * s.width + i) Fp2.zero).toK U) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hlt]
  show (if _ then ((List.ofFn fun n : Fin (s.rows * s.width) => ofK U hbij ((b.weights.getD n Fp2.zero).toK U)).getD
      (r * s.width + i) Fp2.zero).toK U else 0) = _
  rw [hg, toK_ofK]

theorem wPts_length (r : List (List UInt8 × List Dig)) : (wPts U hbij L gY r).length = L.k := List.length_ofFn

theorem wPairs_pos (s : Shp) (hh : L.h = s.codeLog) (r : List (List UInt8 × List Dig)) :
    ∀ p ∈ wPairs U hbij L gY r, p.1 < s.domain := by
  intro p hp
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp
  show (((L.rd gY).pos (L.ldr r) q : Fin (2 ^ L.h)) : ℕ) < 2 ^ s.codeLog
  rw [← hh]
  exact Fin.isLt _

theorem wPairs_canon (r : List (List UInt8 × List Dig)) :
    ∀ p ∈ wPairs U hbij L gY r, p.2.1.Canon ∧ p.2.2.Canon := by
  intro p hp
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨ofK_canon U hbij _, ofK_canon U hbij _⟩

/-- The pairs' generator weights exist on the geometry. -/
theorem wPairs_gw (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (r : List (List UInt8 × List Dig)) :
    ∃ w, generatorWeights nttLog s s.maskWords nxt (wPairs U hbij L gY r) = some w :=
  gw_some nttLog s s.maskWords nxt _ hgeo.1 hgeo.2 (wPairs_pos U hbij L gY s hh r)

/-- **The outgoing batch is shaped for the next rung**: its rows and width are the next shape's, it has `rows·width`
weights, each canonical (the premise `hin` of the next application). -/
theorem outB_shape (hU : U ^ 2 = algebraMap GF K 7) (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (b : Batch) (hbl : b.weights.length = s.rows * s.width)
    (hbc : ∀ a ∈ b.weights, a.Canon) (r : List (List UInt8 × List Dig)) :
    (outB U hbij L gY nttLog s nxt b r).rows = nxt.rows ∧ (outB U hbij L gY nttLog s nxt b r).width = nxt.width
      ∧ (outB U hbij L gY nttLog s nxt b r).weights.length = nxt.rows * nxt.width
      ∧ ∀ a ∈ (outB U hbij L gY nttLog s nxt b r).weights, a.Canon := by
  obtain ⟨w, hgw⟩ := wPairs_gw U hbij L gY nttLog s nxt hgeo hh r
  obtain ⟨hwl, hwc, -⟩ := dotK_generatorWeights U nttLog s s.maskWords nxt _ w hgw
    (wPairs_canon U hbij L gY r)
  obtain ⟨hcl, -, -⟩ := coeff_padded_toK U hU s b.weights (wPts U hbij L gY r)
    (by rw [wPts_length, hk]) hbl (by rw [← hk]; exact hrows) hbc
  have hw : (outB U hbij L gY nttLog s nxt b r).weights = laterWeights s w
      ((wPts U hbij L gY r).foldl shrink (padded s b.weights)) (wPts U hbij L gY r) (wSc U hbij L gY r)
      (wEps U hbij L gY r) := by
    show outW U hbij L gY nttLog s nxt b.weights r = _
    unfold outW
    rw [hgw]
  have hmw : s.maskWords = 1 + 2 * s.rowVars := rfl
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [hw, laterWeights_length _ _ _ _ _ _ (by rw [hcl, hwl]; have := hgeo.2; omega)
      (by rw [wPts_length, hwl, hk]; have := hgeo.2; omega), hwl]
  · rw [hw]
    exact laterWeights_canon _ _ _ _ _ _ hwc

/-- The next rung's cells of a table `X` (row-major on `nxt`'s width; rows read by `rowBits k'`, columns by
`colOf'`). -/
noncomputable def cellY {k' : ℕ} {μ' : Type} (nxt : Shp) (colOf' : ℕ → μ') (X : (Fin k' → Bool) → μ' → K) :
    ℕ → K :=
  fun n => X (rowBits k' (n / nxt.width)) (colOf' (n % nxt.width))

/-- **BASE's claim functional** at the outgoing weights: `v ↦ dotK (outW (bIn x) r)` on the message cells
(`colB n` the message coordinate of cell `n`). -/
noncomputable def claimOut (nttLog : ℕ) (s nxt : Shp) (bIn : Sx → Batch) {μB : Type} (colB : ℕ → μB)
    (xr : Sx × List (List UInt8 × List Dig)) : (μB → K) →ₗ[K] K where
  toFun v := dotK U (outW U hbij L gY nttLog s nxt (bIn xr.1).weights xr.2) (fun n => v (colB n))
  map_add' v v' := by
    unfold dotK
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by simp only [Pi.add_apply]; ring
  map_smul' c v := by
    unfold dotK
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun n _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

end Out

/-! ## 3. `hW` of `rung_hand` and of `base_hand` -/

section Hw

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] [DecidableEq μ] (L : LRungP K μ ν M Sx) (gY : M → ν → K)

include hU

/-- **The outgoing weights' claim is the rung's `nextVal`** on the cells `y` of any message `Y` the switch reads
(`hsrc`, `huw`, `hencS`, `hencU` at `Y`), for every incoming batch shaped and canonical, every reading. -/
theorem dotK_outW (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (colOf : ℕ → μ) (b : Batch) (hbr : b.rows = s.rows)
    (hbw : b.width = s.width) (hbl : b.weights.length = s.rows * s.width) (hbc : ∀ a ∈ b.weights, a.Canon)
    (Y : ν → K) (y : ℕ → K) (hsrc : ∀ i < s.width, L.src Y (colOf i) = y i)
    (huw : ∀ j < 1 + 2 * L.k, L.uw (L.upart Y) j = y (s.width + s.pads + j))
    (hencS : ∀ j : Fin (2 ^ L.h), L.enc (L.src Y) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.width s.pads y (fun l => y (s.width + l)))
    (hencU : ∀ j : Fin (2 ^ L.h), L.enc (L.upart Y) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads (fun i => y (s.width + s.pads + i))
      (fun l => y (s.width + s.pads + s.maskWords + l)))
    (r : List (List UInt8 × List Dig)) :
    dotK U (outW U hbij L gY nttLog s nxt b.weights r) y
      = (binLaterRung L.enc L.e L.k (batchWt U b (rowBits L.k) colOf) L.uw L.src L.upart).nextVal
        ((L.rd gY).eps (L.ldr r)) ((L.rd gY).rho (L.ldr r)) Y ((L.rd gY).pos (L.ldr r)) ((L.rd gY).beta (L.ldr r)) := by
  obtain ⟨w, hgw⟩ := wPairs_gw U hbij L gY nttLog s nxt hgeo hh r
  have hmw : s.maskWords = 1 + 2 * s.rowVars := rfl
  unfold outW
  rw [hgw]
  exact nextVal_exec U hU L.enc L.e L.k b colOf L.uw L.src L.upart nttLog s nxt
    (t := L.t) (fun q => (((L.rd gY).pos (L.ldr r) q : Fin (2 ^ L.h)) : ℕ))
    (fun q => ofK U hbij ((L.rd gY).beta (L.ldr r) (some (q, false))))
    (fun q => ofK U hbij ((L.rd gY).beta (L.ldr r) (some (q, true)))) w (wPts U hbij L gY r) (wSc U hbij L gY r)
    (wEps U hbij L gY r) hgw (wPts_length U hbij L gY r) hk hrows hbr hbw hbl hbc
    (by have := hgeo.2; rw [hk]; omega) (fun q => ⟨ofK_canon U hbij _, ofK_canon U hbij _⟩) (ofK_canon U hbij _)
    Y y ((L.rd gY).pos (L.ldr r)) ((L.rd gY).beta (L.ldr r)) ((L.rd gY).eps (L.ldr r)) ((L.rd gY).rho (L.ldr r))
    (fun j hj => by
      have hg : (wPts U hbij L gY r).getD j Fp2.zero = ofK U hbij ((L.rd gY).rho (L.ldr r) j) := by
        rw [List.getD_eq_getElem?_getD, wPts, List.getElem?_ofFn]
        simp [hj]
      rw [hg]
      exact toK_ofK U hbij _)
    (toK_ofK U hbij _) (toK_ofK U hbij _) (fun q => toK_ofK U hbij _) (fun q => toK_ofK U hbij _) hsrc huw
    (fun q => hencS _) (fun q => hencU _)

/-- **`hW` of `rung_hand`, discharged**: with the statement's incoming batch `bIn x` (shaped and canonical, `hin`)
and the receiver's weights `batchWt` of `outB (bIn x) r`, the next claim on every table `X` is the rung's `nextVal` at
the reading's draws on `fl X`, for EVERY statement and reading. -/
theorem hW_out (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (colOf : ℕ → μ) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {k' : ℕ} {μ' : Type} [Fintype μ'] [DecidableEq μ'] (colOf' : ℕ → μ') (fl : ((Fin k' → Bool) → μ' → K) → ν → K)
    (hsrc : ∀ X, ∀ i < s.width, L.src (fl X) (colOf i) = cellY nxt colOf' X i)
    (huw : ∀ X, ∀ j < 1 + 2 * L.k, L.uw (L.upart (fl X)) j = cellY nxt colOf' X (s.width + s.pads + j))
    (hencS : ∀ X (j : Fin (2 ^ L.h)), L.enc (L.src (fl X)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.width s.pads (cellY nxt colOf' X)
      (fun l => cellY nxt colOf' X (s.width + l)))
    (hencU : ∀ X (j : Fin (2 ^ L.h)), L.enc (L.upart (fl X)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads (fun i => cellY nxt colOf' X (s.width + s.pads + i))
      (fun l => cellY nxt colOf' X (s.width + s.pads + s.maskWords + l))) :
    ∀ x r (X : (Fin k' → Bool) → μ' → K),
      (∑ b, ∑ c, batchWt U (outB U hbij L gY nttLog s nxt (bIn x) r) (rowBits k') colOf' b c * X b c)
        = (L.lG (fun x => batchWt U (bIn x) (rowBits L.k) colOf) x).nextVal ((L.rd gY).eps (L.ldr r))
          ((L.rd gY).rho (L.ldr r)) (fl X) ((L.rd gY).pos (L.ldr r)) ((L.rd gY).beta (L.ldr r)) := by
  intro x r X
  obtain ⟨hbr, hbw, hbl, hbc⟩ := hin x
  obtain ⟨-, -, hol, -⟩ := outB_shape U hbij L gY hU nttLog s nxt hgeo hh hk hrows (bIn x) hbl hbc r
  rw [batchWt_claim, batchClaim_dotK U _ _ hol]
  exact dotK_outW U hU hbij L gY nttLog s nxt hgeo hh hk hrows colOf (bIn x) hbr hbw hbl hbc (fl X)
    (cellY nxt colOf' X) (hsrc X) (huw X) (hencS X) (hencU X) r

/-- **The hand-off rung → next rung at the executable's outgoing weights**: `rung_hand` with the rung's claim weights
`batchWt` of the statement's batch `bIn x` and the receiver's `batchWt` of `outB (bIn x) r`; `hW` is `hW_out`. -/
theorem rung_hand_out (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (colOf : ℕ → μ) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {μ' ν' M' : Type} [Fintype μ'] [DecidableEq μ'] (L' : LRungP K μ' ν' M' (Option (Sx × List (List UInt8 × List Dig))))
    (colOf' : ℕ → μ') (fl : ((Fin L'.k → Bool) → μ' → K) → ν → K)
    (hsrc : ∀ X, ∀ i < s.width, L.src (fl X) (colOf i) = cellY nxt colOf' X i)
    (huw : ∀ X, ∀ j < 1 + 2 * L.k, L.uw (L.upart (fl X)) j = cellY nxt colOf' X (s.width + s.pads + j))
    (hencS : ∀ X (j : Fin (2 ^ L.h)), L.enc (L.src (fl X)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.width s.pads (cellY nxt colOf' X)
      (fun l => cellY nxt colOf' X (s.width + l)))
    (hencU : ∀ X (j : Fin (2 ^ L.h)), L.enc (L.upart (fl X)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads (fun i => cellY nxt colOf' X (s.width + s.pads + i))
      (fun l => cellY nxt colOf' X (s.width + s.pads + s.maskWords + l)))
    (dat : Sx → RungData K (Fin (2 ^ L.h)) (Fin L.k → Bool)) (gY' : M' → ν' → K)
    (Vn : M → (Fin L'.k → Bool) → Fin (2 ^ L'.h) → K) (un : M → Fin (2 ^ L'.h) → K) (hxOf : L'.xOf = L.nextX)
    (hgY : ∀ m, gY m = fl (decodeRows L'.enc L'.e (Vn m)))
    (ha : L.a ≤ L.a₃) (ha' : L.a₃ ≤ L'.a) (τ : List (TItem × Dig)) (hlen : L'.a ≤ τ.length)
    (hst : (L'.lsub gY' (LRungP.nextWt (fun xr => batchWt U (outB U hbij L gY nttLog s nxt (bIn xr.1) xr.2)
      (rowBits L'.k) colOf')) (L.nextDat gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat Vn un)).St
      (τ.take L'.a) []) :
    rdAlive L.W (L.bat gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat) τ :=
  L.rung_hand L' gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat gY'
    (fun xr => batchWt U (outB U hbij L gY nttLog s nxt (bIn xr.1) xr.2) (rowBits L'.k) colOf') Vn un fl hxOf hgY
    (fun x r X => hW_out U hU hbij L gY nttLog s nxt hgeo hh hk hrows colOf bIn hin colOf' fl hsrc huw hencS hencU
      x r X)
    ha ha' τ hlen hst

/-- **`hW` of `base_hand`, discharged**: BASE's claim `claimOut` on every message `v` is the rung's `nextVal` at the
reading's draws on `fl v`, for every statement and reading. -/
theorem hWB_out (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (colOf : ℕ → μ) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {μB : Type} (colB : ℕ → μB) (fl : (μB → K) → ν → K)
    (hsrc : ∀ v, ∀ i < s.width, L.src (fl v) (colOf i) = v (colB i))
    (huw : ∀ v, ∀ j < 1 + 2 * L.k, L.uw (L.upart (fl v)) j = v (colB (s.width + s.pads + j)))
    (hencS : ∀ v (j : Fin (2 ^ L.h)), L.enc (L.src (fl v)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.width s.pads (fun n => v (colB n)) (fun l => v (colB (s.width + l))))
    (hencU : ∀ v (j : Fin (2 ^ L.h)), L.enc (L.upart (fl v)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads (fun i => v (colB (s.width + s.pads + i)))
      (fun l => v (colB (s.width + s.pads + s.maskWords + l)))) :
    ∀ x r (v : μB → K), claimOut U hbij L gY nttLog s nxt bIn colB (x, r) v
      = (L.lG (fun x => batchWt U (bIn x) (rowBits L.k) colOf) x).nextVal ((L.rd gY).eps (L.ldr r))
        ((L.rd gY).rho (L.ldr r)) (fl v) ((L.rd gY).pos (L.ldr r)) ((L.rd gY).beta (L.ldr r)) := by
  intro x r v
  obtain ⟨hbr, hbw, hbl, hbc⟩ := hin x
  exact dotK_outW U hU hbij L gY nttLog s nxt hgeo hh hk hrows colOf (bIn x) hbr hbw hbl hbc (fl v)
    (fun n => v (colB n)) (hsrc v) (huw v) (hencS v) (hencU v) r

/-- **The hand-off last later rung → BASE at the executable's outgoing weights**: `base_hand` with BASE's claim
`claimOut` (the outgoing weights on the message cells); `hW` is `hWB_out`. -/
theorem base_hand_out (nttLog : ℕ) (s nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hh : L.h = s.codeLog)
    (hk : L.k = s.rowVars) (hrows : s.rows ≤ 2 ^ L.k) (colOf : ℕ → μ) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {μB Z MB : Type} (colB : ℕ → μB) (fl : (μB → K) → ν → K)
    (hsrc : ∀ v, ∀ i < s.width, L.src (fl v) (colOf i) = v (colB i))
    (huw : ∀ v, ∀ j < 1 + 2 * L.k, L.uw (L.upart (fl v)) j = v (colB (s.width + s.pads + j)))
    (hencS : ∀ v (j : Fin (2 ^ L.h)), L.enc (L.src (fl v)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.width s.pads (fun n => v (colB n)) (fun l => v (colB (s.width + l))))
    (hencU : ∀ v (j : Fin (2 ^ L.h)), L.enc (L.upart (fl v)) j = encCo (algebraMap GF K (evalPt s.codeLog j).toGF)
      (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads (fun i => v (colB (s.width + s.pads + i)))
      (fun l => v (colB (s.width + s.pads + s.maskWords + l))))
    (dat : Sx → RungData K (Fin (2 ^ L.h)) (Fin L.k → Bool)) (pB : ℕ) (eFB : ZMod pB × ZMod pB ≃ K)
    (hB tB m2B : ℕ) (hnQB : tB ≤ m2B * 4) (gMt : MB → K) (gRB : MB → μB → K)
    (encB : (μB → K) →ₗ[K] (Fin (2 ^ hB) → K)) (eB : ℕ) (Dn : M → Fin (2 ^ hB) → K) (Mn : Z → Fin (2 ^ hB) → K)
    (A eA aB : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
    (xOfB : List (TItem × Dig) → Option (Sx × List (List UInt8 × List Dig)) × Z) (zOf : List (TItem × Dig) → Z)
    (decB : List UInt8 → MB) (relB : List (TItem × Dig) → Prop)
    (hxOf : ∀ hdr, xOfB hdr = (L.nextX hdr, zOf hdr))
    (hgY : ∀ m, gY m = fl (decodeRows encB eB (fun _ : Unit => Dn m) ()))
    (ha : L.a ≤ L.a₃) (ha' : L.a₃ ≤ aB) (τ : List (TItem × Dig)) (hlen : aB ≤ τ.length)
    (hst : (lbaseCSub pB eFB hB tB m2B hnQB gMt gRB (LRungP.baseH encB eB (claimOut U hbij L gY nttLog s nxt bIn colB))
      (L.baseDat gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat Dn Mn) A eA aB hasMsgB labB xOfB decB
      relB).St (τ.take aB) []) :
    rdAlive L.W (L.bat gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat) τ :=
  L.base_hand gY (fun x => batchWt U (bIn x) (rowBits L.k) colOf) dat pB eFB hB tB m2B hnQB gMt gRB encB eB
    (claimOut U hbij L gY nttLog s nxt bIn colB) Dn Mn A eA aB hasMsgB labB xOfB zOf decB relB fl hxOf hgY
    (fun x r v => hWB_out U hU hbij L gY nttLog s nxt hgeo hh hk hrows colOf bIn hin colB fl hsrc huw hencS hencU
      x r v)
    ha ha' τ hlen hst

end Hw

/-! ## Fixtures -/

/-- A one-cell shape (`w4`, one row, width one, one pad, one check, code log one). -/
def shp1 : Shp := ⟨.w4, 1, 1, 1, 1, 1⟩

/-- The component's non-vacuity (gate convention): `gw_some`'s three premises hold at `shp1` with `nttLog = 1`, no
pairs and a next shape of `4 × 1` cells (the source's width, pads, mask words `1 + 2·0` and pads make `4`), and its
conclusion follows; `addPrefix_length` on a two-entry list with a one-entry prefix. The module proves identities, no
probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := shp1.codeLog ≤ 1 ∧ shp1.width + shp1.pads + shp1.maskWords + shp1.pads
    ≤ (⟨.w4, 4, 1, 1, 1, 1⟩ : Shp).rows * (⟨.w4, 4, 1, 1, 1, 1⟩ : Shp).width
  honestAccepts _ := (∃ w, generatorWeights 1 shp1 shp1.maskWords ⟨.w4, 4, 1, 1, 1, 1⟩ [] = some w)
    ∧ (addPrefix [Fp2.zero, Fp2.one] [Fp2.one]).length = 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide⟩,
    gw_some 1 shp1 shp1.maskWords _ [] (by decide) (by decide) (fun _ h => absurd h List.not_mem_nil),
    addPrefix_length _ _ (by decide)⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterHw
