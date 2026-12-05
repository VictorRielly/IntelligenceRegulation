/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L35: **the W2 / W3 column links
at J's reading**: `LaterXCol.laterCols_link` restated at the reading the cover reads (`ljCoverJ`'s `hF2`/`hUu2`,
`hF3`/`hUu3` form), on any later rung built by `LaterJ.ljRung` at the executable's accepting replay.

* `folded_congr`: the model's folded value reads `ρ` only below `k`;
* `exRd_msgY`: the next rung's message named by the executable's reading is the round-`k + 1` message `w` (the next
  root's bytes at J);
* **`lj_link`**: at `ljRung` on the source shape `T.src`, at the executable's reading `exRd` of an accepting replay
  (its fold, positions and `laterCols` at the prover's root `rr (A.run G)`), when the rung's data reads the
  extracted table (`hV : (dat x).V = xLat ..` and `hu : (dat x).u = xLatU ..` at the cut reader of the run's log),
  then OUTSIDE `XEv` at the source role and root, for every `q`: the model's folded value at the reading's `ρ` and
  position `q` is the opened column's folded target, and the U row there is its U target. These are EXACTLY
  `ljCoverJ`'s links `hF2`, `hUu2` (W2: `x := w2X ..`, `dat := w2Dat ..`) and `hF3`, `hUu3` (W3: `dat := W2's
  nextDat`).

The reading's `ρ` is the executable's fold point (`RdExec.rho_rd`, `foldRounds_digs`, `foldRd_point`), its positions
the drawn ones (`RdExec.pos_rd`, `challengeIndices_idxOf`). Premises added: the identifications `hV`, `hu` (the
extractor choice: by `rfl` at the cut readers, `LaterXCol.cutRdD_root`), the Merkle query membership `hq` and the
lane bound `hL` (named, as in `LaterXCol`). Nothing carries a conclusion. No probability bound.

Witness (`nonVacuity`): `folded_congr`'s premise holds on `k = 0` for any two readings (`lxj_k0`); failure fixture
`lxj_neq`: two readings that differ at `0 < 1` (`0 ≠ 1` in `GF`) do not meet it at `k = 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXCol
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCovJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterXJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt (gens_len)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)

/-! ## 1. The folded value reads `ρ` below `k` -/

section Fold

variable {K : Type} [Field K]

/-- **The model's folded value reads the point only below `k`.** -/
theorem folded_congr {ι μ ν : Type} [Fintype ι] [Fintype μ] (k : ℕ) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin k → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K) (ρ ρ' : ℕ → K)
    (h : ∀ n < k, ρ n = ρ' n) (V : (Fin k → Bool) → ι → K) (j : ι) :
    (binLaterRung enc e k W uw src upart).folded ρ V j = (binLaterRung enc e k W uw src upart).folded ρ' V j := by
  simp only [LaterRung.folded, binLaterRung, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [h i i.isLt]

end Fold

/-! ## 2. The links at J's reading -/

section Link

variable (H : HIn → Dig)

/-- **The next message named by the executable's reading** is its round-`k + 1` message (`w`, the next root's bytes),
for any rung reading `k` fold rounds with identity decoder. -/
theorem exRd_msgY {F μ ν Sx : Type} [Field F] (L' : LRungP F μ ν (List UInt8) Sx) (hdec : L'.dec = id)
    (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (t2 t3 : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (m0 w mb : List UInt8) (hk : p.fold.rounds.length = L'.k) :
    L'.msgY (exRd H T root b p t2 t3 ptarget gens m0 w mb) = w := by
  unfold LRungP.msgY exRd hdRd
  rw [hdec]
  have hl : (fRd p.fold.rounds (foldDigs H p.fold.rounds ((laterT0 H T root b p).squeeze H).2)).length = L'.k := by
    rw [fRd_length _ _ (foldDigs_length H _ _), hk]
  rw [List.cons_append, List.getD_cons_succ, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hl,
    Nat.sub_self, List.cons_append, List.getD_cons_zero]
  rfl

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {α β Sx : Type} (T : Trans) (hn : 0 < T.src.width) (hnQ : T.src.checks ≤ idxCnt T.src.checks T.src.checks * 4)
  (e B : ℕ) (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)

/-- The rung on the source shape. -/
local notation "ℓR" => ljRung U hbij T.src hn hnQ e B W a a₃ kk xOf

include h64 hU in
/-- **THE W2 / W3 LINKS AT J's READING** (module header): outside `XEv` at the source role and the prover's root, on
an accepting replay at that root, a rung whose data reads the extracted table and U row has `ljCoverJ`'s `hF` and
`hUu` at the executable's reading. -/
theorem lj_link (gY : List UInt8 → ℕ → K) (Wt : Sx → (Fin T.src.rowVars → Bool) → Fin (T.src.width + T.src.pads) → K)
    (dat : Sx → RungData K (Fin (2 ^ T.src.codeLog)) (Fin T.src.rowVars → Bool)) (x : Sx)
    (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (Rl : List (QB L × Dig))
    (hX : ¬ XEv tags L h64 T.src.role A rr V G) (hL : 8 * T.src.lanes ≤ L) (hrows : T.src.rows ≤ 2 ^ T.src.rowVars)
    (b : Batch) (p : LaterP) (hc : 0 < T.src.checks) (hr : p.fold.rounds.length = T.src.rowVars)
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2)
    (hf : foldRounds (liftH G) p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T
      (rr (A.run G)) b p).squeeze (liftH G)).1).mul b.target)) ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze
      (liftH G)).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (pos : List ℕ) (t3 : Tr)
    (hpos : (t2.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      (liftH G) T.src.checks T.src.domain = some (pos, t3))
    (hpl : pos.length = p.cols.length) (gens : List (ℕ × Fp2 × Fp2))
    (hg : laterCols (liftH G) tags T (rr (A.run G)) point pos p.cols = some gens)
    (hq : ∀ o ∈ p.cols, ∀ hc : 8 * o.col.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags T.src.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hV : (dat x).V = xLat tags L h64 U T.src.role T.src.codeLog T.src.rowVars T.src.rows
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)))
    (hu : (dat x).u = xLatU tags L h64 U T.src.role T.src.codeLog T.src.rows
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)))
    (m0 w mb : List UInt8) :
    (∀ q : Fin (ℓR).t, ((ℓR).lG Wt x).folded (((ℓR).rd gY).rho ((ℓR).ldr (exRd (liftH G) T (rr (A.run G)) b p t2 t3
        ptarget gens m0 w mb))) (dat x).V (((ℓR).rd gY).pos ((ℓR).ldr (exRd (liftH G) T (rr (A.run G)) b p t2 t3
        ptarget gens m0 w mb)) q) = (gens.getD q gd0).2.1.toK U)
      ∧ (∀ q : Fin (ℓR).t, (dat x).u (((ℓR).rd gY).pos ((ℓR).ldr (exRd (liftH G) T (rr (A.run G)) b p t2 t3
        ptarget gens m0 w mb)) q) = (gens.getD q gd0).2.2.toK U) := by
  -- the fold digests and the point
  have hds : (foldDigs (liftH G) p.fold.rounds ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze
      (liftH G)).2).length = T.src.rowVars := by rw [foldDigs_length, hr]
  have hrd : foldRd p.fold.rounds (foldDigs (liftH G) p.fold.rounds ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze
      (liftH G)).2) [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze
      (liftH G)).1).mul b.target)) = some (point, ptarget) := by
    rw [← foldRounds_digs (liftH G) p.fold.rounds [] _ _ (padded T.src b.weights), hf]
    rfl
  have hpt := foldRd_point _ _ _ _ _ _ hrd
  rw [List.nil_append, hr, List.take_of_length_le (by rw [hds])] at hpt
  have hptl : point.length = T.src.rowVars := by rw [hpt, List.length_map, hds]
  have hpc : ∀ y ∈ point, y.Canon := by
    intro y hy
    rw [hpt] at hy
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
    exact ZK60.ProtocolClassify.challengeFp2Of_canon d
  have hposE := challengeIndices_idxOf (liftH G) _ T.src.checks T.src.domain pos t3 hc hpos
  have hgl : gens.length = T.src.checks := gens_len (liftH G) tags T _ point t2 p pos t3 gens hc hpos hpl hg
  -- the reading's point and positions
  have hrho : ∀ n < T.src.rowVars, ((ℓR).rd gY).rho ((ℓR).ldr (exRd (liftH G) T (rr (A.run G)) b p t2 t3 ptarget gens
      m0 w mb)) n = (point.getD n Fp2.zero).toK U := by
    intro n hn'
    have hgd : point.getD n Fp2.zero = challengeFp2Of ((foldDigs (liftH G) p.fold.rounds
        ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze (liftH G)).2).getD n zeroDig) := by
      rw [hpt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hds]; exact hn')]
      rfl
    rw [hgd]
    exact rho_rd U hbij T.src.codeLog T.src.rowVars T.src.checks (idxCnt T.src.checks T.src.checks) hnQ (gMJ U)
      (gRJ U) gY id m0 _ p.fold.rounds _ w _ mb _ hr hds n hn'
  have hpq : ∀ q : Fin (ℓR).t, ((((ℓR).rd gY).pos ((ℓR).ldr (exRd (liftH G) T (rr (A.run G)) b p t2 t3 ptarget gens
      m0 w mb)) q : Fin (2 ^ T.src.codeLog)) : ℕ) = pos.getD q 0 := by
    intro q
    rw [hposE]
    exact pos_rd U hbij T.src.codeLog T.src.rowVars T.src.checks (idxCnt T.src.checks T.src.checks) hnQ (gMJ U)
      (gRJ U) gY id m0 _ p.fold.rounds _ w _ mb _ hr hds (Link.sqDs_length _ _ _) q
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain ⟨h1, -⟩ := laterCols_link tags L h64 U hU A rr V G T hX Rl hL point pos p.cols gens hpl hg hq hpc hptl hrows
      (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart q (by rw [hgl]; exact q.isLt) _ (hpq q)
    rw [hV]
    exact (folded_congr T.src.rowVars (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart _ _ hrho _ _).trans h1
  · obtain ⟨-, h2⟩ := laterCols_link tags L h64 U hU A rr V G T hX Rl hL point pos p.cols gens hpl hg hq hpc hptl hrows
      (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart q (by rw [hgl]; exact q.isLt) _ (hpq q)
    rw [hu]
    exact h2

end Link

/-! ## Fixtures -/

/-- **Witness**: at `k = 0` any two readings meet `folded_congr`'s premise. -/
theorem lxj_k0 : ∀ n < 0, (fun _ => (0 : GF)) n = (fun _ => (1 : GF)) n := fun n hn => absurd hn (Nat.not_lt_zero n)

/-- **Failure fixture**: two readings that differ at `0` do not meet the premise at `k = 1`. -/
theorem lxj_neq : ¬ ∀ n < 1, (fun _ => (0 : GF)) n = (fun _ => (1 : GF)) n := fun h =>
  zero_ne_one (h 0 Nat.zero_lt_one)

/-- The component's non-vacuity (gate convention): `folded_congr`'s premise at `k = 0` (`lxj_k0`); failure fixture
`lxj_neq` (`k = 1`, readings `0` and `1`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ ∀ n < 1, (fun _ => (0 : GF)) n = (fun _ => (1 : GF)) n
  honestAccepts _ := ∀ n < 0, (fun _ => (0 : GF)) n = (fun _ => (1 : GF)) n

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lxj_neq, lxj_k0⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterXJ
