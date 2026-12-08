/-
Profile J v2 (D109), the reduction lane, census port at the salted leaf, layer 5: **the later rungs' column links and
side events at S** (twins of `LaterXJ.lj_link`, `LaterSide.side_w2` / `side_w3` / `side_base` / `lj_sides`,
`LaterW2Any.vw2A_oRd` / `hng_oRd`), on `CenXSJ`'s salted extractors and `CenLatSJ`'s rule-`lrV2` reading facts.

* **`lj_linkS`**: outside `XEvS` at the source role and the prover's root, on an accepting `replayR lrV2`, a rung
  whose data reads `xLatS` / `xLatUS` has `ljCoverJR`'s `hF` and `hUu` at the executable's reading;
* **`side_w2S`**, **`side_w3S`**, **`side_baseS`**: the six links outside the four `XEvS` events;
* `lj_sidesS`: the cover's disjunction gives the window's event or `CenSrcSJ.XwLS`;
* `vw2AS_oRd`, `hng_oRdS`: the later cover's W2 reader at `xLatS` is `CenSrcSJ.Vw2AS` on the run log;
* **`ljCoverXS`** (twin of `LaterCovX.ljCoverX`): on the executable's accepting first rung, W2, W3 and BASE at rule
  `lrV2` and the window facts, the window's RunFS event holds or `XwLS`.

Premises as v1's, with the salted fits `32 + 8·lanes ≤ L` (named, public geometry) in place of `8·lanes ≤ L` and the
Merkle query memberships at the salted encoding `CenXSJ.encS`. None carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `lj_sidesS`'s case split reaches the side event from a failed W2 link
with W2's event (`lsS_side`); failure control: with the window event false, every link true and no extraction event
the conclusion fails (`lsS_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLat3SJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2Any
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCovX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS XEvS xLatS xLatUS xPair0S laterColsS_link baseS_link)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS XwLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLat3SJ

/-! ## 1. The W2 / W3 links at J's reading at S -/

section LinkS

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
open ZK60.Lib.SegmentRun.JTowerSound.LaterXJ
open ZK60.Lib.SegmentRun.JTowerSound

variable (H : HIn → Dig)
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {α β Sx : Type} (T : Trans) (hn : 0 < T.src.width) (hnQ : T.src.checks ≤ idxCnt T.src.checks T.src.checks * 4)
  (e B : ℕ) (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)
local notation "ℓR" => ljRung U hbij T.src hn hnQ e B W a a₃ kk xOf


include h64 hU in
/-- **THE W2 / W3 LINKS AT J's READING** (module header): outside `XEv` at the source role and the prover's root, on
an accepting replayR lrV2 at that root, a rung whose data reads the extracted table and U row has `ljCoverJ`'s `hF` and
`hUu` at the executable's reading. -/
theorem lj_linkS (gY : List UInt8 → ℕ → K) (Wt : Sx → (Fin T.src.rowVars → Bool) → Fin (T.src.width + T.src.pads) → K)
    (dat : Sx → RungData K (Fin (2 ^ T.src.codeLog)) (Fin T.src.rowVars → Bool)) (x : Sx)
    (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (Rl : List (QB L × Dig))
    (hL : 32 + 8 * T.src.lanes ≤ L) (hX : ¬ XEvS tags L h64 T.src.role T.src.lanes hL A rr V G) (hrows : T.src.rows ≤ 2 ^ T.src.rowVars)
    (b : Batch) (p : LaterP) (hc : 0 < T.src.checks) (hr : p.fold.rounds.length = T.src.rowVars)
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2)
    (hf : foldRounds (liftH G) p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T
      (rr (A.run G)) b p).squeeze (liftH G)).1).mul b.target)) ((laterT0 (liftH G) T (rr (A.run G)) b p).squeeze
      (liftH G)).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (pos : List ℕ) (t3 : Tr)
    (hpos : (t2.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      (liftH G) T.src.checks T.src.domain = some (pos, t3))
    (hpl : pos.length = p.cols.length) (gens : List (ℕ × Fp2 × Fp2))
    (hg : laterColsR lrV2 (liftH G) tags T (rr (A.run G)) point pos p.cols = some gens)
    (hq : ∀ o ∈ p.cols, ∀ hc : o.col.words.length = T.src.lanes,
      ∀ v ∈ (encS tags L h64 T.src.role T.src.lanes hL).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hV : (dat x).V = xLatS tags L h64 U T.src.role T.src.codeLog T.src.rowVars T.src.rows T.src.lanes hL
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)))
    (hu : (dat x).u = xLatUS tags L h64 U T.src.role T.src.codeLog T.src.rows T.src.lanes hL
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
  have hgl : gens.length = T.src.checks := gens_lenR lrV2 (liftH G) tags T _ point t2 p pos t3 gens hc hpos hpl hg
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
  · obtain ⟨h1, -⟩ := laterColsS_link tags L h64 U hU A rr V G T hL hX Rl point pos p.cols gens hpl hg hq hpc hptl hrows
      (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart q (by rw [hgl]; exact q.isLt) _ (hpq q)
    rw [hV]
    exact (folded_congr T.src.rowVars (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart _ _ hrho _ _).trans h1
  · obtain ⟨-, h2⟩ := laterColsS_link tags L h64 U hU A rr V G T hL hX Rl point pos p.cols gens hpl hg hq hpc hptl hrows
      (ℓR).enc (ℓR).e (Wt x) (ℓR).uw (ℓR).src (ℓR).upart q (by rw [hgl]; exact q.isLt) _ (hpq q)
    rw [hu]
    exact h2

end LinkS

/-! ## 2. The six links outside the extraction events at S -/

section SideS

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
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide
open ZK60.Lib.SegmentRun.JTowerSound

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
variable (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L) (hLB : 32 + 8 * sB.lanes ≤ L)
  (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)
set_option quotPrecheck false in
local notation "ℓVn" => cutRdD A (xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3) dVn ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓun" => cutRdD A (xLatUS tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3) dun ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓDn" => cutRdD A (xPair0S tags L h64 U sB.role sB.codeLog sB.lanes hLB) dDn ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓVr" => oRd A (xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) dVr ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓur" => oRd A (xLatUS tags L h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) dur ((A.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓMn" => oRd A (xPair0S tags L h64 U .baseMask sB.codeLog (sB.withRole .baseMask).lanes hLm) dMn ((A.runLog G).2 ++ Rl)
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
theorem side_w2S (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2)
    (hc2 : 0 < s2.checks) (hR2 : replayR lrV2 (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root
      b2 p2).squeeze (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2
        (padded T2.src b2.weights) = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterColsR lrV2 (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    (offK : Option Dig → UInt64) (pre Z τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace (liftH G) b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks
      T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK) ++ Z))
    (ha2 : a2 = pre.length + 4)
    (rW : α → Dig) (hrW : rW (A.run G) = w2Root) (hX : ¬ XEvS tags L h64 s2.role s2.lanes hL2 A rW V G)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars)
    (hq : ∀ o ∈ p2.cols, ∀ hc : o.col.words.length = s2.lanes,
      ∀ v ∈ (encS tags L h64 s2.role s2.lanes hL2).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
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
  obtain ⟨hr, -, -, hpl, -⟩ := tgt_repR lrV2 (liftH G) tags nttLog T2 _ b2 p2 b3 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2
  have hx := w2X_root J a₃F labF (liftH G) T2 (rW (A.run G)) b2 p2 _ ptarget2 gens2 _ kk offK pre Z τ hτ a2 ha2
  obtain ⟨hV, hu⟩ := w2Dat_cut U A ((A.runLog G).2 ++ Rl)
    (xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) dVr
    (xLatUS tags L h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) dur (w2X J a₃F labF a2 (τ.take a2)) (rW (A.run G)) hx
  subst hs2
  exact lj_linkS (tags := tags) (L := L) (h64 := h64) (U := U) (hU := hU) (hbij := hbij) (T := T2) (hn := hn2)
    (hnQ := hq2) (e := e2) (B := B2) (W := Wf) (a := a2) (a₃ := b2a) (kk := kk) (xOf := w2X J a₃F labF a2)
    (gY := _) (Wt := _) (dat := _) (x := w2X J a₃F labF a2 (τ.take a2)) (A := A) (rr := rW) (V := V)
    (G := G) (Rl := Rl) (hX := hX) (hL := hL2) (hrows := hrows2) (b := b2) (p := p2) (hc := hc2) (hr := hr)
    (point := point2) (ptarget := ptarget2) (t2 := t22) (coeff := coeff2) (hf := hf2) (pos := pos2) (t3 := t32)
    (hpos := hpos2) (hpl := hpl) (gens := gens2) (hg := hg2) (hq := hq) (hV := hV) (hu := hu)
    (m0 := fpB [p2.fold.maskSum]) (w := p2.nextRoot.toList) (mb := ascii "scalar,ordered-source-and-u")

include h64 hU in
/-- **W3's links outside W3's extraction event** (`ljCoverJ`'s `hF3`, `hUu3`; W3's table is W2's next data, read at
W2's next message, the next root `p2.nextRoot = root3`). -/
theorem side_w3S (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2)
    (hR2 : replayR lrV2 (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root
      b2 p2).squeeze (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2
        (padded T2.src b2.weights) = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterColsR lrV2 (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3)
    (hc3 : 0 < s3.checks) (hR3 : replayR lrV2 (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3
      b3 p3).squeeze (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2
        (padded T3.src b3.weights) = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterColsR lrV2 (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    (hroot3 : root3 = p2.nextRoot)
    (r3f : α → Dig) (hr3f : r3f (A.run G) = root3) (hX : ¬ XEvS tags L h64 s3.role s3.lanes hL3 A r3f V G)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars)
    (hq : ∀ o ∈ p3.cols, ∀ hc : o.col.words.length = s3.lanes,
      ∀ v ∈ (encS tags L h64 s3.role s3.lanes hL3).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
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
  obtain ⟨hk2, -, -, -, -⟩ := tgt_repR lrV2 (liftH G) tags nttLog T2 _ b2 p2 b3 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2
  rw [hs2] at hk2
  obtain ⟨hr, -, -, hpl, -⟩ := tgt_repR lrV2 (liftH G) tags nttLog T3 _ b3 p3 bB hR3 point3 ptarget3 t23 coeff3 pos3 t33
    gens3 hf3 hpos3 hg3
  have hmsg : (ℓW2).msgY (exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")) = p2.nextRoot.toList :=
    exRd_msgY (liftH G) (ℓW2) rfl T2 w2Root b2 p2 t22 t32 ptarget2 gens2 _ _ _ hk2
  have hV : (ℓND2 (some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))).V
      = xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3
        (cutAt absAny (r3f (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (r3f (A.run G)) := by
    show ℓVn ((ℓW2).msgY _) = _
    rw [hmsg, cutRdD_root, hroot3]
  have hu : (ℓND2 (some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))).u
      = xLatUS tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3
        (cutAt absAny (r3f (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (r3f (A.run G)) := by
    show ℓun ((ℓW2).msgY _) = _
    rw [hmsg, cutRdD_root, hroot3]
  subst hs3
  exact lj_linkS (tags := tags) (L := L) (h64 := h64) (U := U) (hU := hU) (hbij := hbij) (T := T3) (hn := hn3)
    (hnQ := hq3) (e := e3) (B := B3) (W := Wf) (a := a3) (a₃ := b3a) (kk := kk) (xOf := _)
    (gY := _) (Wt := _) (dat := _)
    (x := some (xw, exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum])
      p2.nextRoot.toList (ascii "scalar,ordered-source-and-u"))) (A := A) (rr := r3f) (V := V)
    (G := G) (Rl := Rl) (hX := hX) (hL := hL3) (hrows := hrows3) (b := b3) (p := p3) (hc := hc3) (hr := hr)
    (point := point3) (ptarget := ptarget3) (t2 := t23) (coeff := coeff3) (hf := hf3) (pos := pos3) (t3 := t33)
    (hpos := hpos3) (hpl := hpl) (gens := gens3) (hg := hg3) (hq := hq) (hV := hV) (hu := hu)
    (m0 := fpB [p3.fold.maskSum]) (w := p3.nextRoot.toList) (mb := ascii "scalar,ordered-source-and-u")

include h64 in
/-- **BASE's links outside BASE's two extraction events** (`ljCoverJ`'s `hD`, `hM`: the data reader at W3's next
message, the next root `p3.nextRoot = rootB`; the mask reader at BASE's header position `aB − 1`, the mask root). -/
theorem side_baseS (T3 : Trans) (root3 : Dig) (b3 : Batch) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3)
    (hR3 : replayR lrV2 (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3
      b3 p3).squeeze (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2
        (padded T3.src b3.weights) = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterColsR lrV2 (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hvB : verifyBaseR lrV2 (liftH G) tags sB rootB bB pB = some tB)
    (hcB : 0 < sB.checks) (hrootB : rootB = p3.nextRoot)
    (rBf rMf : α → Dig) (hrBf : rBf (A.run G) = rootB) (hrMf : rMf (A.run G) = pB.maskRoot)
    (hXd : ¬ XEvS tags L h64 sB.role sB.lanes hLB A rBf V G) (hXm : ¬ XEvS tags L h64 .baseMask (sB.withRole .baseMask).lanes hLm A rMf V G)
    (hqd : ∀ c ∈ pB.cols, ∀ hc : c.data.words.length = sB.lanes,
      ∀ v ∈ (encS tags L h64 sB.role sB.lanes hLB).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqm : ∀ c ∈ pB.cols, ∀ hc : c.mask.words.length = (sB.withRole .baseMask).lanes,
      ∀ v ∈ (encS tags L h64 .baseMask (sB.withRole .baseMask).lanes hLm).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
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
  obtain ⟨hk3, -, -, -, -⟩ := tgt_repR lrV2 (liftH G) tags nttLog T3 _ b3 p3 bB hR3 point3 ptarget3 t23 coeff3 pos3 t33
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
  · obtain ⟨hpq, had, ham⟩ := base_posR lrV2 U hbij tags (liftH G) sB hqB rootB bB pB tB hvB hcB q c hcq
    have hmc : c ∈ pB.cols := List.mem_of_getElem? hcq
    rw [← hrBf] at had
    rw [← hrMf] at ham
    have hl := (baseS_link tags L h64 U A rBf rMf V G sB hLB hLm hXd hXm Rl c _ hpq had ham (hqd c hmc)
      (hqm c hmc)).1
    rw [hmsg, cutRdD_root, show p3.nextRoot = rBf (A.run G) by rw [hrBf, hrootB]]
    exact hl
  · obtain ⟨hpq, had, ham⟩ := base_posR lrV2 U hbij tags (liftH G) sB hqB rootB bB pB tB hvB hcB q c hcq
    have hmc : c ∈ pB.cols := List.mem_of_getElem? hcq
    rw [← hrBf] at had
    rw [← hrMf] at ham
    have hl := (baseS_link tags L h64 U A rBf rMf V G sB hLB hLm hXd hXm Rl c _ hpq had ham (hqd c hmc)
      (hqm c hmc)).2
    rw [hhd, ← hrMf]
    show cutRdD A _ dMn _ (rMf (A.run G)).toList _ = _
    rw [cutRdD_root]
    exact hl

end SideS

/-! ## 3. The W2 reader and the side event's case split at S -/

section W2S

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (cutRdD_root)
open ZK60.Lib.SegmentRun.JTower (BatchGood)
open ZK60.Circuit (GF)

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **The later cover's W2 reader at S is `Vw2AS`** (twin of `LaterW2Any.vw2A_oRd`). -/
theorem vw2AS_oRd {γ : Type} (A : OC (QB L) Dig γ) (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L)
    (d : (Fin k → Bool) → Fin (2 ^ depth) → K) (G : QB L → Dig) (Rl : List (QB L × Dig)) (r : Dig) :
    oRd A (xLatS tags L h64 U ro depth k rows nw hr) d ((A.runLog G).2 ++ Rl) (some r.toList)
      = Vw2AS tags L h64 U ro depth k rows nw hr (A.runLog G).2 r := by
  show cutRdD A (xLatS tags L h64 U ro depth k rows nw hr) d ((A.runLog G).2 ++ Rl) r.toList = _
  rw [cutRdD_root, proverLog_runLog]
  rfl

/-- **`hng` at the later cover's reader at S** (twin of `LaterW2Any.hng_oRd`). -/
theorem hng_oRdS {μ : Type} [Fintype μ] {γ : Type} (A : OC (QB L) Dig γ) (ro : Role) (depth kv rows nw : ℕ)
    (hr : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ) (rowOf : ℕ → (Fin kv → Bool))
    (colOf : ℕ → μ) (b2 : Batch) (d : (Fin kv → Bool) → Fin (2 ^ depth) → K) (G : QB L → Dig)
    (Rl : List (QB L × Dig)) (r : Dig)
    (h : ¬ BatchGood U enc e rowOf colOf b2 (Vw2AS tags L h64 U ro depth kv rows nw hr (A.runLog G).2 r)) :
    ¬ BatchGood U enc e rowOf colOf b2 (oRd A (xLatS tags L h64 U ro depth kv rows nw hr) d ((A.runLog G).2 ++ Rl)
      (some r.toList)) := by
  rwa [vw2AS_oRd]

variable {α β : Type}

/-- **THE LATER COVER'S SIDE EVENTS IN `XwLS`** (twin of `LaterSide.lj_sides`). -/
theorem lj_sidesS {E F2 U2 F3 U3 D M : Prop} (s2 s3 sB : Shp) (h2 : 32 + 8 * s2.lanes ≤ L)
    (h3 : 32 + 8 * s3.lanes ≤ L) (hB : 32 + 8 * sB.lanes ≤ L) (hM : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)
    (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hw2 : ¬ XEvS tags L h64 s2.role s2.lanes h2 A rW V G → F2 ∧ U2)
    (hw3 : ¬ XEvS tags L h64 s3.role s3.lanes h3 A r3f V G → F3 ∧ U3)
    (hwB : ¬ XEvS tags L h64 sB.role sB.lanes hB A rBf V G →
      ¬ XEvS tags L h64 .baseMask (sB.withRole .baseMask).lanes hM A rMf V G → D ∧ M)
    (h : E ∨ ¬ F2 ∨ ¬ U2 ∨ ¬ F3 ∨ ¬ U3 ∨ ¬ D ∨ ¬ M) :
    E ∨ XwLS tags L h64 s2 s3 sB h2 h3 hB hM A rW r3f rBf rMf V G :=
  ZK60.Lib.SegmentRun.JTowerSound.LaterSide.side4 hw2 hw3 hwB h

end W2S

/-! ## 4. The cover of J's later window at S -/

section CovS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A hng_oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL side_w2 side_w3 side_base lj_sides side4)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovJ (ljCoverJ)
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX
open ZK60.Lib.SegmentRun.JTowerSound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ β : Type} (Adv : OC (QB L) Dig γ) (tags : Role → MTag) (h64 : 64 ≤ L) (G : QB L → Dig)
  (Rl : List (QB L × Dig))
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K)
  (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L) (hLB : 32 + 8 * sB.lanes ≤ L)
  (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)

set_option quotPrecheck false in
local notation "ℓVn" => cutRdD Adv (xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3) dVn
  ((Adv.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓun" => cutRdD Adv (xLatUS tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3) dun ((Adv.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓDn" => cutRdD Adv (xPair0S tags L h64 U sB.role sB.codeLog sB.lanes hLB) dDn ((Adv.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓVr" => oRd Adv (xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) dVr
  ((Adv.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓur" => oRd Adv (xLatUS tags L h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) dur ((Adv.runLog G).2 ++ Rl)
set_option quotPrecheck false in
local notation "ℓMn" => oRd Adv (xPair0S tags L h64 U .baseMask sB.codeLog (sB.withRole .baseMask).lanes hLm) dMn ((Adv.runLog G).2 ++ Rl)
local notation "ℓW2" => ljW2 U hbij s2 hn2 hq2 e2 B2 Wf a2 b2a kk (w2X J a₃F labF a2)
local notation "ℓW3" => ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2)
local notation "ℓGY2" => ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2) ℓVn
local notation "ℓWt2" => ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)
local notation "ℓWt3" => LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
  (w2X J a₃F labF a2) nttLog ℓVn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf))
local notation "ℓDat" => w2Dat U ℓVr ℓur
set_option quotPrecheck false in
local notation "ℓND2" => (ℓW2).nextDat ℓGY2 ℓWt2 ℓDat ℓVn ℓun
variable {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
  {w : W}


include hU h64 in
/-- **THE COVER OF J'S LATER WINDOW, "window event or `Xw`"** (module header): at the fixed extractors on the log
`(Adv.runLog G).2 ++ Rl`, on `ljCoverJ`'s facts with `hng` in `evLaterW2A`'s form, either the window's RunFS event
holds or the later window's side event `XwL` (four extraction failures at the `absAny` cut). -/
theorem ljCoverXS
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    -- the first rung's executable values
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 (liftH G) = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds (liftH G) rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices (liftH G) J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws (liftH G) t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w0 : List Fp2) (hgw : generatorWeights nttLog s mw s2 ps = some w0)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8)
    -- W2's accepting replayR lrV2
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2) (hx2 : T2.nxt = s3)
    (hc2 : 0 < s2.checks) (hR2 : replayR lrV2 (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze
      (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterColsR lrV2 (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replayR lrV2
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3) (hx3' : T3.nxt = sB)
    (hc3 : 0 < s3.checks) (hR3 : replayR lrV2 (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3 b3 p3).squeeze
      (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterColsR lrV2 (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- BASE's accepting run
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hvB : verifyBaseR lrV2 (liftH G) tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    -- the chain (keyed traces at the key offset `offK`)
    (offK : Option Dig → UInt64) (pre ZZ K2 K3 KB τ : List (TItem × Dig))
    (hK2 : K2 = (opTrace (liftH G) b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2
      gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK))
    (hK3 : K3 = (opTrace (liftH G) b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3
      gens3 (1 + 2 * T3.src.checks)))).map (keyE kk offK))
    (hKB : KB = (opTrace (liftH G) bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))).map
      (keyE kk offK))
    (hτR : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ))))
    (hpre : tRem Wf pre = some 0)
    (hok2 : Link.StpOK (fun c => Wf (c + offK kk)) b2.tr.counter
      (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))
    (hok3 : Link.StpOK (fun c => Wf (c + offK kk)) b3.tr.counter
      (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))
    (hokB : Link.StpOK (fun c => Wf (c + offK kk)) bB.tr.counter
      (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))
    -- the windows
    (ha2 : a2 = pre.length + 4)
    (hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)))).length
      + (lt3Stps ptarget2 gens2).length)
    (ha3 : a3 = (pre ++ K2).length + 4)
    (hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL p3 (idxCnt T3.src.checks
      T3.src.checks)))).length + (lt3Stps ptarget3 gens3).length)
    (haB : aB = (pre ++ K2 ++ K3).length + 3) (haP : aP = (pre ++ K2 ++ K3).length + 6)
    -- the first rung's reading links
    (ha2F : J.a₂ ≤ pre.length + 4)
    (hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd m0 (T.squeeze (liftH G)).1 rounds
      (foldDigs (liftH G) rounds t1) w2 (Link.sqDs (liftH G) tw J.m2)
        ++ [(mb, Link.sqDs (liftH G) (t5.absorb (liftH G) label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : J.childX (τ.take J.a₂) = some xθ)
    -- W2's batch, not good at the cut reader at W2's root
    (hr : b2.rows = s2.rows) (hwd : b2.width = s2.width) (hwb : b2.weights = firstW s w0 ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (Vw2AS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2 (Adv.runLog G).2 w2Root))
    -- BASE's labels; the readings
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2X J a₃F labF a2 (τ.take a2), r2))
    (hr3 : r3 = exRd (liftH G) T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    -- the window on the forest (`ljEvJ`'s facts)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3
        hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv (xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) dVr (xLatUS tags L h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) dur
        (xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3) dVn (xLatUS tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3) dun (xPair0S tags L h64 U sB.role sB.codeLog sB.lanes hLB) dDn (xPair0S tags L h64 U .baseMask sB.codeLog (sB.withRole .baseMask).lanes hLm) dMn P') sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (a : α)
    (hτC : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 - 1)))
    -- `LaterSide`'s named premises: the extraction events' parameters, the root decodes, the chain identities
    (V : γ → OC (QB L) Dig β) (rW r3f rBf rMf : γ → Dig) (hrW : rW (Adv.run G) = w2Root)
    (hr3f : r3f (Adv.run G) = root3) (hrBf : rBf (Adv.run G) = rootB) (hrMf : rMf (Adv.run G) = pB.maskRoot)
    (hroot3 : root3 = p2.nextRoot) (hrootB : rootB = p3.nextRoot)
    (hq2c : ∀ o ∈ p2.cols, ∀ hc : o.col.words.length = s2.lanes,
      ∀ v ∈ (encS tags L h64 s2.role s2.lanes hL2).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (Adv.bind V))
    (hq3c : ∀ o ∈ p3.cols, ∀ hc : o.col.words.length = s3.lanes,
      ∀ v ∈ (encS tags L h64 s3.role s3.lanes hL3).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (Adv.bind V))
    (hqd : ∀ c ∈ pB.cols, ∀ hc : c.data.words.length = sB.lanes,
      ∀ v ∈ (encS tags L h64 sB.role sB.lanes hLB).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (Adv.bind V))
    (hqm : ∀ c ∈ pB.cols, ∀ hc : c.mask.words.length = (sB.withRole .baseMask).lanes,
      ∀ v ∈ (encS tags L h64 .baseMask (sB.withRole .baseMask).lanes hLm).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
        v ∈ OC.queries G (Adv.bind V)) :
    (¬ Wd.St w ((Adv.runLog G).2 ++ Rl) (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((Adv.runLog G).2 ++ Rl) (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)))
    ∨ XwLS tags L h64 s2 s3 sB hL2 hL3 hLB hLm Adv rW r3f rBf rMf V G := by
  have hng' := hng_oRdS (tags := tags) (h64 := h64) (A := Adv) (U := U) (ro := s2.role) (depth := s2.codeLog)
    (kv := s2.rowVars) (rows := s2.rows) (nw := s2.lanes) (hr := hL2) (enc := encLin (ptsK s2.codeLog) (coefForm hn2)) (e := e2)
    (rowOf := rowBits s2.rowVars) (colOf := ljCol s2.width s2.pads hn2) (b2 := b2) (d := dVr) (G := G) (Rl := Rl)
    (r := w2Root) (h := hng)
  have hcov := ljCoverJR lrV2
    (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog) (s := s) (mw := mw)
    (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB) (hq2 := hq2) (hq3 := hq3)
    (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (Wf := Wf) (a2 := a2) (b2a := b2a) (a3 := a3) (b3a := b3a) (kk :=
    kk) (eB := eB) (hqB := hqB) (A := A) (eA := eA) (aB := aB) (aP := aP) (hasMsgB := hasMsgB) (labB := labB) (relB
    := relB) (hmP := hmP) (labP := labP) (Adv := Adv) (dVr := dVr) (dur := dur) (dVn := dVn) (dun := dun) (dDn :=
    dDn) (dMn := dMn) (R := R) (Ks := Ks) (off := off) (st := st) (hinj := hinj) (hst := hst) (hW := hW) (hW64 :=
    hW64) (tags := tags) (G := G) (hgeo2 := hgeo2) (hrows2 := hrows2) (hmw2 := hmw2) (h642 := h642) (hgeo3 := hgeo3)
    (hrows3 := hrows3) (hmw3 := hmw3) (h643 := h643) (hBr := hBr) (hp := hp) (heF := heF) (hm2 := hm2) (ht0 := ht0)
    (T := T) (rounds := rounds) (hkr := hkr) (eps := eps) (t1 := t1) (heps := heps) (x0 := x0) (point := point)
    (ptarget := ptarget) (t2 := t2) (c' := c') (hfr := hfr) (tw := tw) (pos := pos) (t3 := t3) (hpos := hpos) (t5 :=
    t5) (label := label) (gens := gens) (hgf := hgf) (z := z) (sc := sc) (tg := tg) (ps := ps) (t' := t') (hbt :=
    hbt) (w0 := w0) (hgw := hgw) (hm := hm) (xθ := xθ) (ts := ts) (hts := hts) (m0 := m0) (w2 := w2) (mb := mb) (T2
    := T2) (w2Root := w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2) (hx2 := hx2) (hc2 := hc2) (hR2 := hR2)
    (point2 := point2) (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2) (pos2 := pos2) (t32 := t32) (gens2 :=
    gens2) (hf2 := hf2) (hpos2 := hpos2) (hg2 := hg2) (T3 := T3) (root3 := root3) (p3 := p3) (bB := bB) (hs3 := hs3)
    (hx3' := hx3') (hc3 := hc3) (hR3 := hR3) (point3 := point3) (ptarget3 := ptarget3) (t23 := t23) (coeff3 :=
    coeff3) (pos3 := pos3) (t33 := t33) (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (rootB := rootB)
    (pB := pB) (tB := tB) (hvB := hvB) (hcB := hcB) (offK := offK) (pre := pre) (ZZ := ZZ) (K2 := K2) (K3 := K3) (KB
    := KB) (τ := τ) (hK2 := hK2) (hK3 := hK3) (hKB := hKB) (hτR := hτR) (hpre := hpre) (hok2 := hok2) (hok3 := hok3)
    (hokB := hokB) (ha2 := ha2) (hb2 := hb2) (ha3 := ha3) (hb3 := hb3) (haB := haB) (haP := haP) (ha2F := ha2F) (hrd
    := hrd) (hcx := hcx) (hr := hr) (hwd := hwd) (hwb := hwb) (hM0 := hM0) (hl0 := hl0) (hmP0 := hmP0) (hlP := hlP)
    (r2 := r2) (hr2 := hr2) (x3 := x3) (r3 := r3) (hx3 := hx3) (hr3 := hr3) (hwin := hwin) (hsh := hsh) (a := a)
    (hτC := hτC) (hgd := hgd) (xVr := xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) (xur := xLatUS tags L
    h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) (xVn := xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3) (xun := xLatUS
    tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3) (xDn := xPair0S tags L h64 U sB.role sB.codeLog sB.lanes hLB) (xMn := xPair0S tags L
    h64 U .baseMask sB.codeLog (sB.withRole .baseMask).lanes hLm) (H := liftH G) (P := (Adv.runLog G).2 ++ Rl) (hng := hng')
  refine lj_sidesS tags L h64 s2 s3 sB hL2 hL3 hLB hLm Adv rW r3f rBf rMf V G (fun hX => ?_) (fun hX => ?_) (fun hXd hXm => ?_) hcov
  · exact side_w2S (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog)
      (s := s) (mw := mw) (tsOf := tsOf) (s2 := s2) (s3 := s3) (hn2 := hn2) (hn3 := hn3) (hq2 := hq2) (hq3 := hq3)
      (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (Wf := Wf) (a2 := a2) (b2a := b2a) (a3 := a3) (b3a := b3a)
      (kk := kk) (tags := tags) (L := L) (h64 := h64) (A := Adv) (V := V) (G := G) (Rl := Rl) (dVr := dVr)
      (dur := dur) (dVn := dVn) (T2 := T2) (w2Root := w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2)
      (hc2 := hc2) (hR2 := hR2) (point2 := point2) (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2)
      (pos2 := pos2) (t32 := t32) (gens2 := gens2) (hf2 := hf2) (hpos2 := hpos2) (hg2 := hg2) (offK := offK)
      (pre := pre) (Z := K3 ++ (KB ++ ZZ)) (τ := τ) (hτ := by rw [hτR, hK2]) (ha2 := ha2) (rW := rW) (hrW := hrW)
      (hX := hX) (hL2 := hL2) (hL3 := hL3) (hrows2 := hrows2) (hq := hq2c) (r2 := r2) (hr2 := hr2)
  · exact side_w3S (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog)
      (s := s) (mw := mw) (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB)
      (hq2 := hq2) (hq3 := hq3) (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (Wf := Wf) (a2 := a2) (b2a := b2a)
      (a3 := a3) (b3a := b3a) (kk := kk) (eB := eB) (tags := tags) (L := L) (h64 := h64) (A := Adv) (V := V)
      (G := G) (Rl := Rl) (dVr := dVr) (dur := dur) (dVn := dVn) (dun := dun) (dDn := dDn) (T2 := T2)
      (w2Root := w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2) (hR2 := hR2) (point2 := point2)
      (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2) (pos2 := pos2) (t32 := t32) (gens2 := gens2)
      (hf2 := hf2) (hpos2 := hpos2) (hg2 := hg2) (T3 := T3) (root3 := root3) (p3 := p3) (bB := bB) (hs3 := hs3)
      (hc3 := hc3) (hR3 := hR3) (point3 := point3) (ptarget3 := ptarget3) (t23 := t23) (coeff3 := coeff3)
      (pos3 := pos3) (t33 := t33) (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (hroot3 := hroot3)
      (r3f := r3f) (hr3f := hr3f) (hX := hX) (hL2 := hL2) (hL3 := hL3) (hLB := hLB) (hrows3 := hrows3) (hq := hq3c)
      (xw := w2X J a₃F labF a2 (τ.take a2)) (r2 := r2) (hr2 := hr2) (x3 := x3) (r3 := r3) (hx3 := hx3)
      (hr3 := hr3)
  · exact side_baseS (U := U) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (s2 := s2) (s3 := s3) (sB := sB)
      (hn2 := hn2) (hn3 := hn3) (hq2 := hq2) (hq3 := hq3) (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (Wf := Wf)
      (a2 := a2) (b2a := b2a) (a3 := a3) (b3a := b3a) (kk := kk) (hqB := hqB) (nttLog := nttLog) (tags := tags)
      (L := L) (h64 := h64) (A := Adv) (V := V) (G := G) (Rl := Rl) (dDn := dDn) (dMn := dMn) (T3 := T3)
      (root3 := root3) (b3 := b3) (p3 := p3) (bB := bB) (hs3 := hs3) (hR3 := hR3) (point3 := point3)
      (ptarget3 := ptarget3) (t23 := t23) (coeff3 := coeff3) (pos3 := pos3) (t33 := t33) (gens3 := gens3)
      (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (rootB := rootB) (pB := pB) (tB := tB) (hvB := hvB) (hcB := hcB)
      (hrootB := hrootB) (rBf := rBf) (rMf := rMf) (hrBf := hrBf) (hrMf := hrMf) (hXd := hXd) (hXm := hXm)
      (hLB := hLB) (hLm := hLm) (hqd := hqd) (hqm := hqm) (offK := offK) (pre := pre) (K2 := K2) (K3 := K3)
      (aB := aB) (haB := haB) (r3 := r3) (hr3 := hr3)

end CovS

/-! ## Non-vacuity -/

/-- **Witness**: a failed W2 link with W2's event reaches the side event. -/
theorem lsS_side : False ∨ (True ∨ False ∨ False ∨ False) :=
  ZK60.Lib.SegmentRun.JTowerSound.LaterSide.side4 (E := False) (F2 := False) (U2 := True) (F3 := True) (U3 := True)
    (D := True) (M := True) (X2 := True) (X3 := False) (XB := False) (XM := False)
    (fun h => absurd trivial h) (fun _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
    (Or.inr (Or.inl not_false))

/-- **Failure control**: with the event false, every link true and no extraction event, the conclusion fails. -/
theorem lsS_fail : ¬ (False ∨ (False ∨ False ∨ False ∨ False)) := by
  intro h
  rcases h with h | h | h | h | h <;> exact h

/-- The component's non-vacuity: `lsS_side` (the case split reaches the side event); failure control `lsS_fail`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (False ∨ (False ∨ False ∨ False ∨ False))
  honestAccepts _ := False ∨ (True ∨ False ∨ False ∨ False)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lsS_fail, lsS_side⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ
