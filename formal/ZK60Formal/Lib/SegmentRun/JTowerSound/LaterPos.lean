/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L21: **the positional premises
of the later rungs' inclusion, discharged** (`LaterIncl.ljSix_exec`'s window order `h0`..`h4`, entries `en1`..`en5`
and whole-step facts `u0`..`u5`).

**What is proved.**
* `tRem_pfx`: a whole-step prefix followed by the keyed trace of steps `a ++ b` (fitting the rule) is whole-step up to
  the end of `a`'s operations, whatever follows;
* the later rung's step layout: `lStps_pre`, `lStps_split`, `lHd_len`, `lStps_len` (`4 + |ops rsL| + |laterT3| +
  |ops BAT|` operations), BASE's: `bStps_pre`, `bStps_split`, `bStps_len` (`7 + m2` operations);
* **`ljSix_pos`**: `ljSix_exec` with the window order, the receivers' entries (every window starts before the chain's
  end: BASE's trace alone has `7 + m2 > 6` operations past `|pre ++ K2 ++ K3|`) and the whole-step facts at each window
  (from `hpre`, `hok2`, `hok3`, `hokB` by `tRem_pfx`) DISCHARGED; the window positions stay named (`ha2`, `hb2`, `ha3`,
  `hb3`, `haB`, `haP`: W2's head at `|pre| + 4`, its BAT after `laterT3`, W3's likewise after `pre ++ K2`, BASE's at
  `|pre ++ K2 ++ K3| + 3`, BP's at `+ 6`).
Premises left in `ljSix_pos` (none carrying a conclusion): `ljSix_exec`'s others: the first rung's reading links (`hrd`,
`hcx`, `hts`: `LaterHrd.fL_readAll_J`, `batFin_J`'s `hcx`, `LaterHrd.tsOfJ_eq`), the steps' widths `hok2`, `hok3`,
`hokB` (`LaterWidths.stpOK_W2`/`W3`/`B` under `wJL`), BASE's `hT`, `hD`, `hM` at W3's reading.

Witness (`nonVacuity`): `bStps_len`'s count at `m2 = 0` is `7` (premise), and `tRem_pfx`'s whole-step conclusion at
the empty prefix and empty steps (`tRem` of `[]` is `some 0`); failure fixture: one squeeze entry alone is NOT whole
under the width-`2` rule (`tRem` is `some 1`), so the fitting premise `hok` is a real check. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterIncl

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterPos

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterIncl (ljSix_exec)
open ZK60.Circuit (GF gP)

/-! ## 1. Whole steps at a window -/

/-- **A window at a step's end is whole**: after a whole-step prefix `π`, the keyed trace of steps `ss = a ++ b`
fitting the rule is whole up to the end of `a`'s operations, whatever follows. -/
theorem tRem_pfx (H : HIn → Dig) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64)
    (π : List (TItem × Dig)) (t : Tr) (ss a b : List Link.Stp) (K Z : List (TItem × Dig))
    (hK : K = (opTrace H t (Link.stpsOps ss)).map (keyE k off)) (hss : ss = a ++ b) (hπ : tRem W π = some 0)
    (hok : Link.StpOK (fun c => W (c + off k)) t.counter ss) {n : ℕ} (hn : n = π.length + (Link.stpsOps a).length) :
    tRem W ((π ++ (K ++ Z)).take n) = some 0 := by
  subst hK hss hn
  rw [Link.stpsOps_append, Block.opTrace_append, List.map_append, List.append_assoc, ← List.append_assoc π,
    List.take_left' (by rw [List.length_append, List.length_map, Block.opTrace_length])]
  exact LaterRd.tRem_keyed H W k off π t a hπ (stpOK_left _ _ a b hok)

/-! ## 2. The steps' layout -/

section Layout

variable (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
  (wB : ℕ)

theorem lStps_pre : lStps T root b p m2 pt gens wB
    = lPre T root b ++ (rdStps (rsL p m2) ++ (lt3Stps pt gens ++ rdStps (rsLB wB))) := rfl

theorem lStps_split : lStps T root b p m2 pt gens wB
    = (lPre T root b ++ (rdStps (rsL p m2) ++ lt3Stps pt gens)) ++ rdStps (rsLB wB) := by
  unfold lStps
  simp only [List.append_assoc]

theorem lHd_len : (Link.stpsOps (lPre T root b ++ (rdStps (rsL p m2) ++ lt3Stps pt gens))).length
    = 4 + (Link.stpsOps (rdStps (rsL p m2))).length + (lt3Stps pt gens).length := by
  rw [Link.stpsOps_append, Link.stpsOps_append, List.length_append, List.length_append,
    len_ops_ab _ (LaterRd.abOnly_lt3 pt gens)]
  have e : (Link.stpsOps (lPre T root b)).length = 4 := rfl
  omega

theorem lStps_len : (Link.stpsOps (lStps T root b p m2 pt gens wB)).length
    = 4 + (Link.stpsOps (rdStps (rsL p m2))).length + (lt3Stps pt gens).length
      + (Link.stpsOps (rdStps (rsLB wB))).length := by
  rw [lStps_split, Link.stpsOps_append, List.length_append, lHd_len]

variable (s : Shp) (bp : BaseP)

theorem bStps_pre : LaterBaseRd.bStps s root b bp m2 = LaterBaseRd.bPre s root bp
    ++ (rdStps (LaterBaseRd.rsB0 b bp) ++ (LaterBaseRd.bMsg bp ++ rdStps (LaterBaseRd.rsB1 bp m2))) := rfl

theorem bStps_split : LaterBaseRd.bStps s root b bp m2 = (LaterBaseRd.bPre s root bp
    ++ (rdStps (LaterBaseRd.rsB0 b bp) ++ LaterBaseRd.bMsg bp)) ++ rdStps (LaterBaseRd.rsB1 bp m2) := by
  unfold LaterBaseRd.bStps
  simp only [List.append_assoc]

theorem bStps_len : (Link.stpsOps (LaterBaseRd.bStps s root b bp m2)).length = 7 + m2 := by
  rw [bStps_split, Link.stpsOps_append, List.length_append]
  have e1 : (Link.stpsOps (LaterBaseRd.bPre s root bp ++ (rdStps (LaterBaseRd.rsB0 b bp)
      ++ LaterBaseRd.bMsg bp))).length = 6 := rfl
  have e2 : (Link.stpsOps (rdStps (LaterBaseRd.rsB1 bp m2))).length = 1 + m2 := by
    show (Link.stpsOps [Link.Stp.ab _ _, Link.Stp.sq m2]).length = 1 + m2
    simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.append_nil, List.length_append,
      List.length_singleton, List.length_replicate]
  omega

end Layout

/-! ## 3. The inclusion with the positional premises discharged -/

section Six

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)
  (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
  {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
  (Mn : Z → Fin (2 ^ sB.codeLog) → K) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (zOf : List (TItem × Dig) → Z) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (H : HIn → Dig) (tags : Role → MTag)

include hU in
/-- **J's later rungs' window ESCAPES at the end of the executable's accepting chain, with the window order,
entries and whole-step facts DISCHARGED** (`ljSix_exec` with `h0`..`h4`, `en1`..`en5`, `u0`..`u5` from `hpre`, `hok2`,
`hok3`, `hokB` and the step layout; the window positions are the named `ha2`, `hb2`, `ha3`, `hb3`, `haB`, `haP`). -/
theorem ljSix_pos
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    -- the first rung's executable values
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w : List Fp2) (hgw : generatorWeights nttLog s mw s2 ps = some w)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8)
    -- W2's accepting replay
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2) (hx2 : T2.nxt = s3)
    (hc2 : 0 < s2.checks) (hR2 : replay H tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds H p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 H T2 w2Root b2 p2).squeeze
      H).1).mul b2.target)) ((laterT0 H T2 w2Root b2 p2).squeeze H).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb H (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      H T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols H tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replay
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3) (hx3' : T3.nxt = sB)
    (hc3 : 0 < s3.checks) (hR3 : replay H tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds H p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 H T3 root3 b3 p3).squeeze
      H).1).mul b3.target)) ((laterT0 H T3 root3 b3 p3).squeeze H).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb H (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      H T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols H tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- BASE's accepting run
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hacc : verifyBase H tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    -- the chain
    (off : Option Dig → UInt64) (pre ZZ K2 K3 KB τ : List (TItem × Dig))
    (hK2 : K2 = (opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2
      gens2 (1 + 2 * T2.src.checks)))).map (keyE kk off))
    (hK3 : K3 = (opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3
      gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off))
    (hKB : KB = (opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))).map
      (keyE kk off))
    (hτ : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ))))
    (hpre : tRem W pre = some 0)
    (hok2 : Link.StpOK (fun c => W (c + off kk)) b2.tr.counter
      (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) b3.tr.counter
      (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))
    (hokB : Link.StpOK (fun c => W (c + off kk)) bB.tr.counter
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
    (hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd m0 (T.squeeze H).1 rounds
      (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : J.childX (τ.take J.a₂) = some xθ)
    -- W2's batch
    (hr : b2.rows = s2.rows) (hw : b2.width = s2.width) (hwb : b2.weights = firstW s w ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (Vr (some w2Root.toList)))
    -- BASE's labels and links at W3's reading
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2X J a₃F labF a2 (τ.take a2), exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2
      (fpB [p2.fold.maskSum]) p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))
    (hr3 : r3 = exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (hT : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).nextT
      (ljGY3 sB hnB eB Dn)
      (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) nttLog Vn
        (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)))
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2
        e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
        (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3 r3
        = bB.target.toK U)
    (hD : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Dn ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).msgY r3)
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Mn (zOf (LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB))
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.m.toK U) :
    everSt W (handL W (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)
      nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB (w2Dat U Vr ur) un Mn A eA aB hasMsgB labB zOf
        relB aP hmP labP LaterBaseRd.extB)) τ := by
  -- lengths
  have hK2l : K2.length = (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2
      (1 + 2 * T2.src.checks))).length := by rw [hK2, List.length_map, Block.opTrace_length]
  have hK3l : K3.length = (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3
      (1 + 2 * T3.src.checks))).length := by rw [hK3, List.length_map, Block.opTrace_length]
  have hKBl : KB.length = (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks))).length := by
    rw [hKB, List.length_map, Block.opTrace_length]
  rw [lStps_len] at hK2l hK3l
  rw [bStps_len] at hKBl
  have hτl : τ.length = pre.length + K2.length + K3.length + KB.length + ZZ.length := by
    rw [hτ]
    simp only [List.length_append]
    omega
  have ha3' := ha3
  have hb3' := hb3
  have haB' := haB
  have haP' := haP
  simp only [List.length_append] at ha3' hb3' haB' haP'
  -- whole-step prefixes
  have hpre2 : tRem W (pre ++ K2) = some 0 := by
    rw [hK2]
    exact LaterRd.tRem_keyed H W kk off pre b2.tr _ hpre hok2
  have hpre3 : tRem W (pre ++ K2 ++ K3) = some 0 := by
    rw [hK3]
    exact LaterRd.tRem_keyed H W kk off (pre ++ K2) b3.tr _ hpre2 hok3
  have hτ2 : τ = (pre ++ K2) ++ (K3 ++ (KB ++ ZZ)) := by rw [hτ, List.append_assoc]
  have hτ3 : τ = (pre ++ K2 ++ K3) ++ (KB ++ ZZ) := by
    rw [hτ]
    simp only [List.append_assoc]
  -- the windows' whole-step facts
  have u0 : tRem W (τ.take a2) = some 0 := by
    rw [hτ]
    exact tRem_pfx H W kk off pre b2.tr _ _ _ K2 (K3 ++ (KB ++ ZZ)) hK2 (lStps_pre _ _ _ _ _ _ _ _) hpre hok2
      (by rw [ha2]; rfl)
  have u1 : tRem W (τ.take b2a) = some 0 := by
    rw [hτ]
    exact tRem_pfx H W kk off pre b2.tr _ _ _ K2 (K3 ++ (KB ++ ZZ)) hK2 (lStps_split _ _ _ _ _ _ _ _) hpre hok2
      (by rw [hb2, lHd_len]; omega)
  have u2 : tRem W (τ.take a3) = some 0 := by
    rw [hτ2]
    exact tRem_pfx H W kk off (pre ++ K2) b3.tr _ _ _ K3 (KB ++ ZZ) hK3 (lStps_pre _ _ _ _ _ _ _ _) hpre2 hok3
      (by rw [ha3, List.length_append]; rfl)
  have u3 : tRem W (τ.take b3a) = some 0 := by
    rw [hτ2]
    exact tRem_pfx H W kk off (pre ++ K2) b3.tr _ _ _ K3 (KB ++ ZZ) hK3 (lStps_split _ _ _ _ _ _ _ _) hpre2 hok3
      (by rw [hb3, lHd_len, List.length_append]; omega)
  have u4 : tRem W (τ.take aB) = some 0 := by
    rw [hτ3]
    exact tRem_pfx H W kk off (pre ++ K2 ++ K3) bB.tr _ _ _ KB ZZ hKB (bStps_pre _ _ _ _ _) hpre3 hokB
      (by rw [haB, List.length_append, List.length_append]; rfl)
  have u5 : tRem W (τ.take aP) = some 0 := by
    rw [hτ3]
    exact tRem_pfx H W kk off (pre ++ K2 ++ K3) bB.tr _ _ _ KB ZZ hKB (bStps_split _ _ _ _ _) hpre3 hokB
      (by rw [haP, List.length_append, List.length_append]; rfl)
  -- the window order and the entries
  have h0 : a2 ≤ b2a := by omega
  have h1 : b2a ≤ a3 := by omega
  have h2 : a3 ≤ b3a := by omega
  have h3 : b3a ≤ aB := by omega
  have h4 : aB ≤ aP := by omega
  have en5 : aP < τ.length := by omega
  have en4 : aB < τ.length := by omega
  have en3 : b3a < τ.length := by omega
  have en2 : a3 < τ.length := by omega
  have en1 : b2a < τ.length := by omega
  exact ljSix_exec (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog) (s := s)
    (mw := mw) (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB) (hq2 := hq2)
    (hq3 := hq3) (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (W := W) (a2 := a2) (b2a := b2a) (a3 := a3) (b3a := b3a)
    (kk := kk) (Vr := Vr) (ur := ur) (Vn := Vn) (eB := eB) (Dn := Dn) (hqB := hqB) (un := un) (Mn := Mn) (A := A) (eA
    := eA) (aB := aB) (aP := aP) (hasMsgB := hasMsgB) (labB := labB) (zOf := zOf) (relB := relB) (hmP := hmP) (labP :=
    labP) (H := H) (tags := tags) (hgeo2 := hgeo2) (hrows2 := hrows2) (hmw2 := hmw2) (h642 := h642) (hgeo3 := hgeo3)
    (hrows3 := hrows3) (hmw3 := hmw3) (h643 := h643) (hBr := hBr) (hp := hp) (heF := heF) (hm2 := hm2) (ht0 := ht0) (T
    := T) (rounds := rounds) (hkr := hkr) (eps := eps) (t1 := t1) (heps := heps) (x0 := x0) (point := point) (ptarget
    := ptarget) (t2 := t2) (c' := c') (hfr := hfr) (tw := tw) (pos := pos) (t3 := t3) (hpos := hpos) (t5 := t5) (label
    := label) (gens := gens) (hgf := hgf) (z := z) (sc := sc) (tg := tg) (ps := ps) (t' := t') (hbt := hbt) (w := w)
    (hgw := hgw) (hm := hm) (xθ := xθ) (ts := ts) (hts := hts) (m0 := m0) (w2 := w2) (mb := mb) (T2 := T2) (w2Root :=
    w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2) (hx2 := hx2) (hc2 := hc2) (hR2 := hR2) (point2 := point2)
    (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2) (pos2 := pos2) (t32 := t32) (gens2 := gens2) (hf2 := hf2)
    (hpos2 := hpos2) (hg2 := hg2) (T3 := T3) (root3 := root3) (p3 := p3) (bB := bB) (hs3 := hs3) (hx3' := hx3') (hc3
    := hc3) (hR3 := hR3) (point3 := point3) (ptarget3 := ptarget3) (t23 := t23) (coeff3 := coeff3) (pos3 := pos3) (t33
    := t33) (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (rootB := rootB) (pB := pB) (tB := tB) (hacc
    := hacc) (hcB := hcB) (off := off) (pre := pre) (ZZ := ZZ) (K2 := K2) (K3 := K3) (KB := KB) (τ := τ) (hK2 := hK2)
    (hK3 := hK3) (hKB := hKB) (hτ := hτ) (hpre := hpre) (hok2 := hok2) (hok3 := hok3) (hokB := hokB) (ha2 := ha2) (hb2
    := hb2) (ha3 := ha3) (hb3 := hb3) (haB := haB) (haP := haP) (ha2F := ha2F) (hrd := hrd) (hcx := hcx) (hr := hr)
    (hw := hw) (hwb := hwb) (hng := hng) (hM0 := hM0) (hl0 := hl0) (hmP0 := hmP0) (hlP := hlP) (x3 := x3) (r3 := r3)
    (hx3 := hx3) (hr3 := hr3) (hT := hT) (hD := hD) (hM := hM) (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4)
    (en1 := en1) (u1 := u1) (en2 := en2) (u2 := u2) (en3 := en3) (u3 := u3) (en4 := en4) (u4 := u4) (en5 := en5) (u5
    := u5) (u0 := u0)

end Six

end ZK60.Lib.SegmentRun.JTowerSound.LaterPos

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterPos

open ZK60.Exec

/-- The component's non-vacuity (gate convention): BASE's step count at `m2 = 0` is `7` (`bStps_len`, premise), and
the empty prefix is whole (`tRem` of `[]` is `some 0`, `tRem_pfx`'s conclusion at no steps); failure fixture: one
squeeze entry under the width-`2` rule is NOT whole (`tRem` is `some 1`), so `tRem_pfx`'s fitting premise is a real
check. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (sh : ZK60.B6b.TowerExec.Shp) (r : Dig) (b : ZK60.B6b.TowerExec.Batch) (p : ZK60.B6b.TowerExec.BaseP),
    (Link.stpsOps (LaterBaseRd.bStps sh r b p 0)).length = 7
  honestAccepts _ := tRem (fun _ => 1) ([] : List (TItem × Dig)) = some 0
    ∧ tRem (fun _ => 2) [((TItem.squeeze 0 : TItem), zeroDig)] ≠ some 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun sh r b p => bStps_len r b 0 sh p, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterPos
