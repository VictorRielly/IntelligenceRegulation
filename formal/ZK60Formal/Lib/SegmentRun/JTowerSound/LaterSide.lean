/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L38: **the later cover's six side
events inside four Merkle extraction failures** (`Xw` of the `.later` window).

`LaterCovJ.ljCoverJ` ends in the window's event or one of six failed column links (`hF2`, `hUu2`, `hF3`, `hUu3`, `hD`,
`hM`) at J's cut readers. Here the readers are the fixed extractors of `LaterXCol` on the log `(A.runLog G).2 ++ Rl`
(`Vr`, `Vn` := `xLat`, `ur`, `un` := `xLatU`, `Dn` := `xPair0` at BASE's role, `Mn` := `xPair0` at `.baseMask`), and
each link is PROVED outside one role's extraction failure event `LaterXCol.XEv` at the prover's root:

* **`side_w2`**: `hF2`, `hUu2` outside `XEv s2.role` at W2's root (`LaterXJ.lj_link` at `T2`, the statement `w2X`'s
  root by `LaterXRt.w2X_root`, W2's data at the cut readers by `LaterXRt.w2Dat_cut`, the replay's round count and
  column count by `LaterTgtJ.tgt_rep`);
* **`side_w3`**: `hF3`, `hUu3` outside `XEv s3.role` at W3's root (`lj_link` at `T3`; W3's table is W2's next data,
  read at W2's next message, `LaterXJ.exRd_msgY`: the next root's bytes; `root3 = p2.nextRoot`);
* `base_pos` (an accepted BASE column sits at the position BASE's reading draws, and authenticates there), and
  **`side_base`**: `hD`, `hM` outside `XEv sB.role` at BASE's data root and `XEv .baseMask` at its mask root
  (`LaterXCol.base_link`; the data reader at W3's next message `p3.nextRoot`, the mask reader at BASE's header position
  `aB − 1`, `LaterXRt.bHd_mask`);
* **`XwL`** (the four events' union), **`xwL_bound`** (`prH XwL ≤ 4·(collBound T Dig + (2T² + 2T)/|Dig|)`, the union
  of four `LaterXCol.xEv_bound`), `side4` (logic) and **`lj_sides`**: the cover's disjunction gives the window's event
  or `XwL`.

Premises named (none carries a conclusion): the four root decodes `rW (A.run G) = w2Root`, `r3f (A.run G) = root3`,
`rBf (A.run G) = rootB`, `rMf (A.run G) = pB.maskRoot` (the closure lanes'), the chain identities `root3 =
p2.nextRoot`, `rootB = p3.nextRoot` (`LaterDecJ.lj_dec`'s), the Merkle query membership `hq` and the lane bounds
`8·lanes ≤ L` (as in `LaterXCol`). No new primitive bound: `xwL_bound` is four instances of `xEv_bound`
(`first_one_extract_fail`) joined by `jprH_or`.

Witness (`nonVacuity`): `side4` concludes the side event when a W2 link fails and its extraction event holds
(`lsd_side`); failure fixture `lsd_fail`: with the event false, every link true and no extraction event the conclusion
fails, so the cover's case split is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXRt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterSide

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.J.Run (jprH_or)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ (tgt_rep)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterXJ (lj_link exRd_msgY)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXRt (w2X_root w2Dat_cut nextDat_cut bHd_mask)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX (bRd bRdC posB_bRd bpos_len)
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open scoped ENNReal

/-! ## 1. The six links outside the extraction events -/

section Side

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {α β : Type} (A : OC (QB L) Dig α)
  (V : α → OC (QB L) Dig β) (G : QB L → Dig) (Rl : List (QB L × Dig))
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

-- The cover's readers at the fixed extractors, on the log `(A.runLog G).2 ++ Rl`.
set_option quotPrecheck false in
local notation "ℓVn" => cutRdD A (xLat tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows) dVn ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓun" => cutRdD A (xLatU tags L h64 U s3.role s3.codeLog s3.rows) dun ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓDn" => cutRdD A (xPair0 tags L h64 U sB.role sB.codeLog) dDn ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓVr" => oRd A (xLat tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows) dVr ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓur" => oRd A (xLatU tags L h64 U s2.role s2.codeLog s2.rows) dur ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓMn" => oRd A (xPair0 tags L h64 U .baseMask sB.codeLog) dMn ((A.runLog G).2 ++ Rl)
local notation "ℓW2" => ljW2 U hbij s2 hn2 hq2 e2 B2 Wf a2 b2a kk (w2X J a₃F labF a2)
local notation "ℓW3" => ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2)
local notation "ℓGY2" => ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2) ℓVn
local notation "ℓWt2" => ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)
local notation "ℓWt3" => LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
  (w2X J a₃F labF a2) nttLog ℓVn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf))
local notation "ℓDat" => w2Dat U ℓVr ℓur
set_option quotPrecheck false in
local notation "ℓND2" => (ℓW2).nextDat ℓGY2 ℓWt2 ℓDat ℓVn ℓun

include h64 hU in
/-- **W2's links outside W2's extraction event** (`ljCoverJ`'s `hF2`, `hUu2`, at the fixed extractors). -/
theorem side_w2 (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2)
    (hc2 : 0 < s2.checks) (hR2 : replay (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root
      b2 p2).squeeze (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2
        (padded T2.src b2.weights) = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    (offK : Option Dig → UInt64) (pre Z τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace (liftH G) b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks
      T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK) ++ Z))
    (ha2 : a2 = pre.length + 4)
    (rW : α → Dig) (hrW : rW (A.run G) = w2Root) (hX : ¬ XEv tags L h64 s2.role A rW V G)
    (hL2 : 8 * s2.lanes ≤ L) (hrows2 : s2.rows ≤ 2 ^ s2.rowVars)
    (hq : ∀ o ∈ p2.cols, ∀ hc : 8 * o.col.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags s2.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u")) :
    (∀ q : Fin (ℓW2).t,
      ((ℓW2).lG ℓWt2 (w2X J a₃F labF a2 (τ.take a2))).folded (((ℓW2).rd ℓGY2).rho ((ℓW2).ldr r2))
        (ℓDat (w2X J a₃F labF a2 (τ.take a2))).V (((ℓW2).rd ℓGY2).pos ((ℓW2).ldr r2) q)
        = (gens2.getD q gd0).2.1.toK U)
    ∧ (∀ q : Fin (ℓW2).t,
      (ℓDat (w2X J a₃F labF a2 (τ.take a2))).u (((ℓW2).rd ℓGY2).pos ((ℓW2).ldr r2) q)
        = (gens2.getD q gd0).2.2.toK U) := by
  subst hrW hr2
  obtain ⟨hr, -, -, hpl, -⟩ := tgt_rep (liftH G) tags nttLog T2 _ b2 p2 b3 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2
  have hx := w2X_root J a₃F labF (liftH G) T2 (rW (A.run G)) b2 p2 _ ptarget2 gens2 _ kk offK pre Z τ hτ a2 ha2
  obtain ⟨hV, hu⟩ := w2Dat_cut U A ((A.runLog G).2 ++ Rl)
    (xLat tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows) dVr
    (xLatU tags L h64 U s2.role s2.codeLog s2.rows) dur (w2X J a₃F labF a2 (τ.take a2)) (rW (A.run G)) hx
  subst hs2
  exact lj_link (tags := tags) (L := L) (h64 := h64) (U := U) (hU := hU) (hbij := hbij) (T := T2) (hn := hn2)
    (hnQ := hq2) (e := e2) (B := B2) (W := Wf) (a := a2) (a₃ := b2a) (kk := kk) (xOf := w2X J a₃F labF a2)
    (gY := _) (Wt := _) (dat := _) (x := w2X J a₃F labF a2 (τ.take a2)) (A := A) (rr := rW) (V := V)
    (G := G) (Rl := Rl) (hX := hX) (hL := hL2) (hrows := hrows2) (b := b2) (p := p2) (hc := hc2) (hr := hr)
    (point := point2) (ptarget := ptarget2) (t2 := t22) (coeff := coeff2) (hf := hf2) (pos := pos2) (t3 := t32)
    (hpos := hpos2) (hpl := hpl) (gens := gens2) (hg := hg2) (hq := hq) (hV := hV) (hu := hu)
    (m0 := fpB [p2.fold.maskSum]) (w := p2.nextRoot.toList) (mb := ascii "scalar,ordered-source-and-u")

include h64 hU in
/-- **W3's links outside W3's extraction event** (`ljCoverJ`'s `hF3`, `hUu3`; W3's table is W2's next data, read at
W2's next message, the next root `p2.nextRoot = root3`). -/
theorem side_w3 (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2)
    (hR2 : replay (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root
      b2 p2).squeeze (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2
        (padded T2.src b2.weights) = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3)
    (hc3 : 0 < s3.checks) (hR3 : replay (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3
      b3 p3).squeeze (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2
        (padded T3.src b3.weights) = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    (hroot3 : root3 = p2.nextRoot)
    (r3f : α → Dig) (hr3f : r3f (A.run G) = root3) (hX : ¬ XEv tags L h64 s3.role A r3f V G)
    (hL3 : 8 * s3.lanes ≤ L) (hrows3 : s3.rows ≤ 2 ^ s3.rowVars)
    (hq : ∀ o ∈ p3.cols, ∀ hc : 8 * o.col.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags s3.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (xw : SxW K SxF Qc) (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (xw, r2))
    (hr3 : r3 = exRd (liftH G) T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u")) :
    (∀ q : Fin (ℓW3).t,
      ((ℓW3).lG ℓWt3 x3).folded (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).rho ((ℓW3).ldr r3))
        (ℓND2 x3).V (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).pos ((ℓW3).ldr r3) q)
        = (gens3.getD q gd0).2.1.toK U)
    ∧ (∀ q : Fin (ℓW3).t,
      (ℓND2 x3).u (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).pos ((ℓW3).ldr r3) q) = (gens3.getD q gd0).2.2.toK U) := by
  subst hr3f hx3 hr2 hr3
  obtain ⟨hk2, -, -, -, -⟩ := tgt_rep (liftH G) tags nttLog T2 _ b2 p2 b3 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2
  rw [hs2] at hk2
  obtain ⟨hr, -, -, hpl, -⟩ := tgt_rep (liftH G) tags nttLog T3 _ b3 p3 bB hR3 point3 ptarget3 t23 coeff3 pos3 t33
    gens3 hf3 hpos3 hg3
  have hmsg : (ℓW2).msgY (exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")) = p2.nextRoot.toList :=
    exRd_msgY (liftH G) (ℓW2) rfl T2 w2Root b2 p2 t22 t32 ptarget2 gens2 _ _ _ hk2
  have hV : (ℓND2 (some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))).V
      = xLat tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows
        (cutAt absAny (r3f (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (r3f (A.run G)) := by
    show ℓVn ((ℓW2).msgY _) = _
    rw [hmsg, cutRdD_root, hroot3]
  have hu : (ℓND2 (some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))).u
      = xLatU tags L h64 U s3.role s3.codeLog s3.rows
        (cutAt absAny (r3f (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (r3f (A.run G)) := by
    show ℓun ((ℓW2).msgY _) = _
    rw [hmsg, cutRdD_root, hroot3]
  subst hs3
  exact lj_link (tags := tags) (L := L) (h64 := h64) (U := U) (hU := hU) (hbij := hbij) (T := T3) (hn := hn3)
    (hnQ := hq3) (e := e3) (B := B3) (W := Wf) (a := a3) (a₃ := b3a) (kk := kk) (xOf := _)
    (gY := _) (Wt := _) (dat := _)
    (x := some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u"))) (A := A) (rr := r3f) (V := V)
    (G := G) (Rl := Rl) (hX := hX) (hL := hL3) (hrows := hrows3) (b := b3) (p := p3) (hc := hc3) (hr := hr)
    (point := point3) (ptarget := ptarget3) (t2 := t23) (coeff := coeff3) (hf := hf3) (pos := pos3) (t3 := t33)
    (hpos := hpos3) (hpl := hpl) (gens := gens3) (hg := hg3) (hq := hq) (hV := hV) (hu := hu)
    (m0 := fpB [p3.fold.maskSum]) (w := p3.nextRoot.toList) (mb := ascii "scalar,ordered-source-and-u")

/-- **An accepted BASE column sits at the position BASE's reading draws** (`bRdC`'s `posB` at the executable's
reading `bRd`), and authenticates there against the data root and the mask root. -/
theorem base_pos (H : HIn → Dig) (sB : Shp) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (rootB : Dig)
    (bB : Batch) (pB : BaseP) (tB : Tr) (hvB : verifyBase H tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    (q : Fin sB.checks) (c : BaseCol) (hcq : pB.cols[(q : ℕ)]? = some c) :
    (((bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
        (dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q : Fin (2 ^ sB.codeLog)) : ℕ) = c.pos
      ∧ authenticate H tags sB rootB c.pos c.data = true
      ∧ authenticate H tags (sB.withRole .baseMask) pB.maskRoot c.pos c.mask = true := by
  obtain ⟨-, -, lam, t1, pos, hd, -, -, hpos, hlen, -, hcols⟩ :=
    (verifyBase_eq_some_iff H tags sB rootB bB pB tB).mp hvB
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ lam t1 hd
  set ds := Link.sqDs H (baseT1 H ((baseT0 H sB rootB bB pB).squeeze H).2 pB) (idxCnt sB.checks sB.checks) with hds
  have hτ : dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))
      = [(fpB [bB.target, pB.maskTarget], [halves ((baseT0 H sB rootB bB pB).squeeze H).1]),
        (fpB pB.msg ++ fpB pB.pads, ds.map halves)] := rfl
  have hposE : pos = Link.idxOf sB.domain sB.checks ds :=
    challengeIndices_idxOf H _ sB.checks sB.domain pos tB hcB hpos
  have hpl : pos.length = sB.checks := bpos_len H sB _ pB pos tB hcB hpos
  have hq : (q : ℕ) < pos.length := by rw [hpl]; exact q.isLt
  have hqc : (q : ℕ) < pB.cols.length := by rw [← hlen]; exact hq
  have hcq' : pB.cols[(q : ℕ)] = c := by
    rw [List.getElem?_eq_getElem hqc] at hcq
    exact Option.some.inj hcq
  have hmem : (pos[(q : ℕ)], pB.cols[(q : ℕ)]) ∈ List.zip pos pB.cols := by
    rw [List.mem_iff_getElem]
    exact ⟨q, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  obtain ⟨⟨hqp, ha, hm⟩, -⟩ := hcols _ hmem
  rw [hcq'] at hqp ha hm
  dsimp only at hqp ha hm
  have hpq : ((bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
      (dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q : ℕ) = pos[(q : ℕ)] := by
    rw [hτ, posB_bRd U hbij sB (idxCnt sB.checks sB.checks) hqB _ _ _ _ ds
      (Link.sqDs_length H _ (idxCnt sB.checks sB.checks)) q]
    rw [← getD_eq_get pos q 0 hq, hposE]
    rfl
  rw [hpq, hqp]
  rw [hqp] at ha hm
  exact ⟨rfl, ha, hm⟩

include h64 in
/-- **BASE's links outside BASE's two extraction events** (`ljCoverJ`'s `hD`, `hM`: the data reader at W3's next
message, the next root `p3.nextRoot = rootB`; the mask reader at BASE's header position `aB − 1`, the mask root). -/
theorem side_base (T3 : Trans) (root3 : Dig) (b3 : Batch) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3)
    (hR3 : replay (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3
      b3 p3).squeeze (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2
        (padded T3.src b3.weights) = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hvB : verifyBase (liftH G) tags sB rootB bB pB = some tB)
    (hcB : 0 < sB.checks) (hrootB : rootB = p3.nextRoot)
    (rBf rMf : α → Dig) (hrBf : rBf (A.run G) = rootB) (hrMf : rMf (A.run G) = pB.maskRoot)
    (hXd : ¬ XEv tags L h64 sB.role A rBf V G) (hXm : ¬ XEv tags L h64 .baseMask A rMf V G)
    (hLB : 8 * sB.lanes ≤ L) (hLm : 8 * (sB.withRole .baseMask).lanes ≤ L)
    (hqd : ∀ c ∈ pB.cols, ∀ hc : 8 * c.data.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags sB.role) L h64).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqm : ∀ c ∈ pB.cols, ∀ hc : 8 * c.mask.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .baseMask) L h64).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
        v ∈ OC.queries G (A.bind V))
    (offK : Option Dig → UInt64) (pre K2 K3 : List (TItem × Dig)) (aB : ℕ)
    (haB : aB = (pre ++ K2 ++ K3).length + 3)
    (r3 : List (List UInt8 × List Dig))
    (hr3 : r3 = exRd (liftH G) T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u")) :
    (∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      ℓDn ((ℓW3).msgY r3)
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd (liftH G) sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.d.toK U)
    ∧ (∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      ℓMn (Block.absAt (LaterBaseRd.bHd (liftH G) (pre ++ K2 ++ K3) kk offK sB rootB bB pB) (aB - 1))
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd (liftH G) sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.m.toK U) := by
  subst hr3
  obtain ⟨hk3, -, -, -, -⟩ := tgt_rep (liftH G) tags nttLog T3 _ b3 p3 bB hR3 point3 ptarget3 t23 coeff3 pos3 t33
    gens3 hf3 hpos3 hg3
  rw [hs3] at hk3
  have hmsg : (ℓW3).msgY (exRd (liftH G) T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum])
      p3.nextRoot.toList (ascii "scalar,ordered-source-and-u")) = p3.nextRoot.toList :=
    exRd_msgY (liftH G) (ℓW3) rfl T3 root3 b3 p3 t23 t33 ptarget3 gens3 _ _ _ hk3
  have hhd : Block.absAt (LaterBaseRd.bHd (liftH G) (pre ++ K2 ++ K3) kk offK sB rootB bB pB) (aB - 1)
      = some pB.maskRoot.toList := by
    rw [haB, show (pre ++ K2 ++ K3).length + 3 - 1 = (pre ++ K2 ++ K3).length + 2 by omega]
    exact bHd_mask (liftH G) (pre ++ K2 ++ K3) kk offK sB rootB bB pB
  refine ⟨fun q c hcq => ?_, fun q c hcq => ?_⟩
  · obtain ⟨hpq, had, ham⟩ := base_pos U hbij tags (liftH G) sB hqB rootB bB pB tB hvB hcB q c hcq
    have hmc : c ∈ pB.cols := List.mem_of_getElem? hcq
    rw [← hrBf] at had
    rw [← hrMf] at ham
    have hl := (base_link tags L h64 U A rBf rMf V G sB hXd hXm Rl hLB hLm c _ hpq had ham (hqd c hmc)
      (hqm c hmc)).1
    rw [hmsg, cutRdD_root, show p3.nextRoot = rBf (A.run G) by rw [hrBf, hrootB]]
    exact hl
  · obtain ⟨hpq, had, ham⟩ := base_pos U hbij tags (liftH G) sB hqB rootB bB pB tB hvB hcB q c hcq
    have hmc : c ∈ pB.cols := List.mem_of_getElem? hcq
    rw [← hrBf] at had
    rw [← hrMf] at ham
    have hl := (base_link tags L h64 U A rBf rMf V G sB hXd hXm Rl hLB hLm c _ hpq had ham (hqd c hmc)
      (hqm c hmc)).2
    rw [hhd, ← hrMf]
    show cutRdD A _ dMn _ (rMf (A.run G)).toList _ = _
    rw [cutRdD_root]
    exact hl

end Side

/-! ## 2. The side event `Xw` of the `.later` window, its bound, and the cover's case split -/

section Xw

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {α β : Type}

/-- **The later window's side event**: W2's, W3's, BASE's data and BASE's mask extraction failures at the `absAny`
cut, each at its role and the prover's root. -/
def XwL (s2 s3 sB : Shp) (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig) (V : α → OC (QB L) Dig β)
    (G : QB L → Dig) : Prop :=
  XEv tags L h64 s2.role A rW V G ∨ XEv tags L h64 s3.role A r3f V G ∨ XEv tags L h64 sB.role A rBf V G
    ∨ XEv tags L h64 .baseMask A rMf V G

/-- **The side event's bound**: at most `4·(collBound T Dig + (2T² + 2T)/|Dig|)` (four `xEv_bound`s). -/
theorem xwL_bound (s2 s3 sB : Shp) (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig) (V : α → OC (QB L) Dig β)
    (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (XwL tags L h64 s2 s3 sB A rW r3f rBf rMf V)
      ≤ 4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig) := by
  have h1 := xEv_bound tags L h64 s2.role A rW V T hCm
  have h2 := xEv_bound tags L h64 s3.role A r3f V T hCm
  have h3 := xEv_bound tags L h64 sB.role A rBf V T hCm
  have h4 := xEv_bound tags L h64 .baseMask A rMf V T hCm
  unfold XwL
  refine le_trans (jprH_or _ _) ?_
  refine le_trans (add_le_add h1 (le_trans (jprH_or _ _) (add_le_add h2 (le_trans (jprH_or _ _)
    (add_le_add h3 h4))))) ?_
  refine le_of_eq ?_
  ring

/-- **The cover's case split** (logic): the six links, three of them per extraction event, give the event or a
side event. -/
theorem side4 {E F2 U2 F3 U3 D M X2 X3 XB XM : Prop} (h2 : ¬ X2 → F2 ∧ U2) (h3 : ¬ X3 → F3 ∧ U3)
    (hB : ¬ XB → ¬ XM → D ∧ M) (h : E ∨ ¬ F2 ∨ ¬ U2 ∨ ¬ F3 ∨ ¬ U3 ∨ ¬ D ∨ ¬ M) :
    E ∨ (X2 ∨ X3 ∨ XB ∨ XM) := by
  by_cases e2 : X2
  · exact Or.inr (Or.inl e2)
  by_cases e3 : X3
  · exact Or.inr (Or.inr (Or.inl e3))
  by_cases eB : XB
  · exact Or.inr (Or.inr (Or.inr (Or.inl eB)))
  by_cases eM : XM
  · exact Or.inr (Or.inr (Or.inr (Or.inr eM)))
  obtain ⟨f2, u2⟩ := h2 e2
  obtain ⟨f3, u3⟩ := h3 e3
  obtain ⟨d, m⟩ := hB eB eM
  rcases h with he | h | h | h | h | h | h
  · exact Or.inl he
  all_goals exact absurd (by assumption) h

/-- **THE LATER COVER'S SIDE EVENTS IN `XwL`**: from the cover's disjunction (`ljCoverJ`'s conclusion, its six
links stated through any propositions) and the three side lemmas' implications (`side_w2`, `side_w3`, `side_base`),
the window's event holds or `XwL`. -/
theorem lj_sides {E F2 U2 F3 U3 D M : Prop} (s2 s3 sB : Shp) (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (h2 : ¬ XEv tags L h64 s2.role A rW V G → F2 ∧ U2) (h3 : ¬ XEv tags L h64 s3.role A r3f V G → F3 ∧ U3)
    (hB : ¬ XEv tags L h64 sB.role A rBf V G → ¬ XEv tags L h64 .baseMask A rMf V G → D ∧ M)
    (h : E ∨ ¬ F2 ∨ ¬ U2 ∨ ¬ F3 ∨ ¬ U3 ∨ ¬ D ∨ ¬ M) :
    E ∨ XwL tags L h64 s2 s3 sB A rW r3f rBf rMf V G :=
  side4 h2 h3 hB h

end Xw

/-! ## Fixtures -/

/-- **Witness**: a failed W2 link with W2's extraction event holding gives the side event. -/
theorem lsd_side : False ∨ (True ∨ False ∨ False ∨ False) :=
  side4 (E := False) (F2 := False) (U2 := True) (F3 := True) (U3 := True) (D := True) (M := True)
    (fun h => absurd trivial h) (fun _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
    (Or.inr (Or.inl not_false))

/-- **Failure fixture**: with the event false, every link true and no extraction event, the cover's disjunction
fails, so the case split is load-bearing. -/
theorem lsd_fail : ¬ (False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True) := by
  simp

/-- The component's non-vacuity (gate convention): `lsd_side` (the side event reached through a failed W2 link),
failure fixture `lsd_fail`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True)
  honestAccepts _ := False ∨ (True ∨ False ∨ False ∨ False)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lsd_fail, lsd_side⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterSide
