/-
D102 step 7, lane J7 tower soundness, the first rung's window core, part (1): **the column links `hF`, `hUu` of
`BatChainX.batChain_JX` (and `BatFinJ.batFin_J`) from the block prover's opened columns, outside the code's A/H
extraction failure event**.

`batChain_JX` named, for every prover log `Pl`, the links `hF` (the folded value of the child's table at each opened
position is the opened columns' folded value) and `hUu` (U's row there is their U value). Here both are proved in the
first rung's window-core setting: the block prover `A` (its output carries the `Core` with the A and H roots), the
verifier part `V` (whose queries hold the openings), the log `Pl = (A.runLog G).2 ++ R` (the prover's own log, then
anything), a statement naming the prover's roots, and the executable's accepting column loop `oldCols` at those roots:

* `mapM_getD_mem`: entry `i` of an accepting `mapM` is the image of a member;
* **`oldCols_at`**: pair `q` of an accepting `oldCols` comes from a zipped (position, column) at position `q`, both
  columns authenticated, and its values are `srcCol` of A's words then H's;
* `wX_congr`, **`uxLog_run`** (U's log row on the whole run's log, at the prover's roots, is `UxJ (cutsOf ..)
  (rootsOf ..)`; `Vx.vxLog_run`'s twin);
* **`hFU_auth`**: at `jfJL` with the log reader `absDigC (chainEncB ..)`, the code positions `Fin.val` and J's
  geometry (`nA`, `dA`, `dH`, `rows` from the first rung's shapes), outside `EvFirstAH` (a side event, bounded by
  `B6bFirstAH.firstAH_code_extract_fail`), `hF` and `hUu` hold at every child statement `(x, θ)`, by
  `Vx.vxJ_folded_of_auth` at each opened column (the child's `folded` does not read the batch weights).

Premises (none carries the conclusion): the statement names the prover's roots (`hxa`, `hxh`: the positional reader
`PosRd.posRoot_A`/`posRoot_H` gives them on the event's chain), the executable's accepting column loop at the prover's
roots (`hold`; on the tower verifier's acceptance, `o.aRoot`/`o.hRoot` tied to the prover's core), the fold point's
length and canonicity (`hkp`, `hp`, from `foldRd_point`), J's shape facts (roles, lane bounds, row count), and the
query premises `hqA`/`hqH` (the verifier part's queries contain every opening of the loop's columns: `V` runs the
openings). Failure of `¬ EvFirstAH` is the side event `Xw`.

No new probability bound. Witness `nonVacuity`: `mapM_getD_mem` on `[1, 2].mapM (· + 1)`: entry `1` (`3`) is the
image of the member `2`; failure fixture: past the result's length the default `0` is the image of no member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.OldPosJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.ColAuthJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (merkleEncV)
open ZK60.J.Blk (EvFirstAH)
open ZK60.B6b.TowerExec (Shp Role Col authenticate srcCol eqW oldCols OldCol FirstGeo)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Circuit (GF gP)

/-! ## 1. The accepting column loop, entry by entry -/

/-- **Entry `i` of an accepting `mapM` is the image of a member.** -/
theorem mapM_getD_mem {α β : Type} (f : α → Option β) (d : β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ i, i < r.length → ∃ x ∈ l, f x = some (r.getD i d)
  | [], r, h, i, hi => by
    rw [List.mapM_nil] at h
    have e : (some [] : Option (List β)) = some r := h
    cases e
    simp at hi
  | a :: l, r, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases i with _ | i
    · exact ⟨a, List.mem_cons_self .., by rw [List.getD_cons_zero]; exact hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_getD_mem f d l bs hbs i (by simp at hi; omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, by rw [List.getD_cons_succ]; exact hfx⟩

/-- **Pair `q` of an accepting column loop** comes from a zipped (position, column) at position `q` whose A and H
columns are authenticated against the roots, and its values are `srcCol` of A's words then H's. -/
theorem oldCols_at (H : HIn → Dig) (tags : Role → MTag) (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags Gf aRoot hRoot point pos cols = some gens) (q : ℕ) (hq : q < gens.length) :
    ∃ y ∈ List.zip pos cols, y.1 = pos.getD q 0 ∧ authenticate H tags Gf.a aRoot y.1 y.2.a = true
      ∧ authenticate H tags Gf.h hRoot y.1 y.2.h = true
      ∧ srcCol ((List.range (Gf.a.rows + Gf.h.rows)).map (eqW point)) (Gf.a.rows + Gf.h.rows)
          (y.2.a.words ++ y.2.h.words) = some ((gens.getD q gd0).2.1, (gens.getD q gd0).2.2) := by
  have hfst := OldPosJ.oldCols_fst H tags Gf aRoot hRoot point pos cols gens h q hq
  unfold oldCols at h
  obtain ⟨y, hy, hfy⟩ := mapM_getD_mem _ gd0 _ gens h q hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
    Option.some.injEq, exists_const] at hfy
  obtain ⟨-, h2, h3, fu, hfu, hg⟩ := hfy
  refine ⟨y, hy, ?_, h2, h3, ?_⟩
  · rw [← hfst, ← hg]
  · rw [← hg]
    exact hfu

/-! ## 2. U's log row on the whole run -/

section Log

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type}

/-- **The extracted columns read only the A and H cuts and roots.** -/
theorem wX_congr (nA dA dH : ℕ) (pos : ι → ℕ) (cu cu' : Cuts3 L) (rt rt' : RootsO) (h1 : cu.1 = cu'.1)
    (h3 : cu.2.2 = cu'.2.2) (r1 : rt.1 = rt'.1) (r3 : rt.2.2 = rt'.2.2) :
    wX tags L h64 nA dA dH pos cu rt = wX tags L h64 nA dA dH pos cu' rt' := by
  funext j
  unfold wX
  rw [h1, h3, r1, r3]

/-- **On the actual run U's log row is `UxJ` at the run's cuts and roots** (`vxLog_run`'s twin). -/
theorem uxLog_run {K : Type} [Field K] [Algebra GF K] (U : K) (nA dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {α : Type} (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig)
    (R : List (QB L × Dig)) :
    uxLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U nA dA dH pos rows ((A.runLog G).2 ++ R)
        (A.run G).2.aRoot (A.run G).2.hRoot
      = UxJ tags L h64 U nA dA dH pos rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) := by
  unfold uxLog UxJ
  rw [proverLog_runLog]
  rw [wX_congr tags L h64 nA dA dH pos
    (cutAt (absDigC (chainEncB key domain hs L hL)) (A.run G).2.aRoot (A.runLog G).2, [],
      cutAt (absDigC (chainEncB key domain hs L hL)) (A.run G).2.hRoot (A.runLog G).2)
    (cutsOf key domain hs hL A G) (some (A.run G).2.aRoot.toList, none, some (A.run G).2.hRoot.toList)
    (rootsOf (A.run G).2) (cutsOf_a key domain hs hL A G).symm (cutsOf_h key domain hs hL A G).symm rfl rfl]

end Log

/-! ## 3. `hF` and `hUu` outside the A/H extraction failure event -/

section Links

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (Gf : FirstGeo) (hn : 0 < Gf.a.width) (hnQ : Gf.a.checks ≤ idxCnt Gf.a.checks Gf.a.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (Gf.a.width + Gf.a.pads) → K) (Pb : BlockParams)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung at the block prover `A`, the chain reader `absDigC (chainEncB ..)`, the code positions `Fin.val`
and J's geometry. -/
local notation "jCA" A => jfJL U hbij Gf.a hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A
  (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.a.codeLog Gf.h.codeLog (fun j => (j : ℕ))
  (Gf.a.rows + Gf.h.rows) coef Pb xW2

include hU in
/-- **`hF` and `hUu` outside the code's A/H extraction failure event** (module header): on the log
`(A.runLog G).2 ++ R`, at a statement naming the prover's roots, at the executable's accepting column loop at those
roots, every opened position's folded value and U value of the child's table are the opened columns' values. -/
theorem hFU_auth {α β : Type} (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64)
      (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (hra : Gf.a.role = .a) (hrh : Gf.h.role = .h) (hLa : 8 * Gf.a.lanes ≤ L) (hLh : 8 * Gf.h.lanes ≤ L)
    (R : List (QB L × Dig)) (x : SxJ) (hxa : aRJ x = some (A.run G).2.aRoot) (hxh : hRJ x = some (A.run G).2.hRoot)
    (point : List Fp2) (hkp : point.length = kr) (hp : ∀ y ∈ point, y.Canon)
    (hrows : Gf.a.rows + Gf.h.rows ≤ 2 ^ kr)
    (posE : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldCols (liftH G) tags Gf (A.run G).2.aRoot (A.run G).2.hRoot point posE cols = some gens)
    (t : ℕ) (hgl : gens.length = t)
    (hqA : ∀ y ∈ List.zip posE cols, ∀ hc : 8 * y.2.a.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G y.1 ⟨⟨y.2.a.words, hc⟩, y.2.a.salt, y.2.a.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ y ∈ List.zip posE cols, ∀ hc : 8 * y.2.h.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G y.1 ⟨⟨y.2.h.words, hc⟩, y.2.h.salt, y.2.h.path⟩,
        v ∈ OC.queries G (A.bind V))
    (θ : Fin wT → K) :
    (∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jCA A).childG ((A.runLog G).2 ++ R) (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jCA A).datB ((A.runLog G).2 ++ R) x).V j = (gens.getD q gd0).2.1.toK U)
    ∧ (∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jCA A).uB ((A.runLog G).2 ++ R) x j = (gens.getD q gd0).2.2.toK U) := by
  have hV : ((jCA A).datB ((A.runLog G).2 ++ R) x).V
      = VxJ tags L h64 Gf.a.lanes Gf.a.codeLog Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ))
          kr (Gf.a.rows + Gf.h.rows) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) := by
    show (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.a.codeLog Gf.h.codeLog
      (fun j => (j : ℕ)) (Gf.a.rows + Gf.h.rows) (CfJ coef Pb wT) (vfJ U Pb wT) aRJ hRJ ((A.runLog G).2 ++ R) x).V = _
    unfold datLog
    rw [hxa, hxh]
    exact vxLog_run tags L h64 _ _ _ _ _ _ key domain hs hL A G R
  have hUr : (jCA A).uB ((A.runLog G).2 ++ R) x
      = UxJ tags L h64 U Gf.a.lanes Gf.a.codeLog Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ))
          (Gf.a.rows + Gf.h.rows) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) := by
    show uLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U Gf.a.lanes Gf.a.codeLog Gf.h.codeLog
      (fun j => (j : ℕ)) (Gf.a.rows + Gf.h.rows) aRJ hRJ ((A.runLog G).2 ++ R) x = _
    unfold uLog
    rw [hxa, hxh]
    exact uxLog_run tags L h64 U _ _ _ _ _ key domain hs hL A G R
  set J := (jCA A) with hJ
  subst hkp
  have hcol : ∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      (gens.getD q gd0).2.1.toK U = (ZK60.B6b.binLaterRung J.enc J.e point.length
          (ZK60.B6b.firstBatch (J.datB ((A.runLog G).2 ++ R) x).C θ) J.uw J.src
          J.upart).folded (fun n => (point.getD n Fp2.zero).toK U)
          (VxJ tags L h64 Gf.a.lanes Gf.a.codeLog Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ))
            point.length (Gf.a.rows + Gf.h.rows) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) j
        ∧ (gens.getD q gd0).2.2.toK U = UxJ tags L h64 U Gf.a.lanes Gf.a.codeLog Gf.h.codeLog
          (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ)) (Gf.a.rows + Gf.h.rows) (cutsOf key domain hs hL A G)
          (rootsOf (A.run G).2) j := by
    intro q j hj
    obtain ⟨y, hy, hy1, hauA, hauH, hsc⟩ :=
      oldCols_at (liftH G) tags Gf _ _ point posE cols gens hold q (by omega)
    rw [hy1, ← hj] at hauA hauH
    have hqA' := hqA y hy
    have hqH' := hqH y hy
    rw [hy1, ← hj] at hqA' hqH'
    exact vxJ_folded_of_auth tags L h64 key domain hs hL U hU point J.enc J.e
      (ZK60.B6b.firstBatch (J.datB ((A.runLog G).2 ++ R) x).C θ) J.uw J.src J.upart hp
      (Gf.a.rows + Gf.h.rows) hrows A V G hX Gf.a Gf.h hra hrh hLa hLh (fun j => (j : ℕ)) j y.2.a y.2.h hauA hauH
      hqA' hqH' _ _ hsc
  refine ⟨fun q j hj => ?_, fun q j hj => ?_⟩
  · rw [hV]
    exact ((hcol q j hj).1).symm
  · rw [hUr]
    exact ((hcol q j hj).2).symm

end Links

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): `mapM_getD_mem` on `[1, 2].mapM (· + 1)`: entry
`1` (`3`) is the image of the member `2`; failure fixture: past the result's length the default `0` is the image of no
member. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([1, 2] : List ℕ).mapM (fun n => some (n + 1)) = some [2, 3]
  honestAccepts _ := (∃ x ∈ ([1, 2] : List ℕ), some (x + 1) = some (([2, 3] : List ℕ).getD 1 0))
    ∧ ¬ ∃ x ∈ ([1, 2] : List ℕ), some (x + 1) = some (([2, 3] : List ℕ).getD 2 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, mapM_getD_mem (fun n : ℕ => some (n + 1)) 0 [1, 2] [2, 3] rfl 1 (by decide), by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.ColAuthJ
