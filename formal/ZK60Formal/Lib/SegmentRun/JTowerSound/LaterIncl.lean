/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L19: **the inclusion's second
half at the executable**: the W2 batch the reader names is the executable's (as a list, not only in `K`), each later
rung's reading and outgoing weights at the executable's accepting `replay`, BASE's rung at its statement, BP alive at
the end, and J's later rungs' window ESCAPING at the end of the executable's accepting chain when the executable's W2
batch is not `BatchGood`.

**Canonicity check (session 7 NEXT, item 1).** `firstW`'s output is CANONICAL and of length `rows·width` of the next
shape: the generator weights are canonical of that length (`dotK_generatorWeights`, the BAT pairs are
`challenge_fp2`s: `pairsOfDs_canon`), `firstW_canon` keeps canonicity and `firstW_length` the length (given the
geometry `width + pads + (1 + 2·|point|) ≤ rows·width`, `hm`). So the normalised W2 batch IS the executable's batch
as a list (`nrmB_wts`): no reading through `toK` only is needed.

**What is proved.**
* `pairsOfDs_canon`, `nrmB_wts`, `firstW_shp`;
* **`w2BIn_exec`**: at the first rung's executable reading (`w2Wts_exec`'s premises), the W2 incoming batch
  `w2BIn` the reader names has the executable's weights `firstW s w ts sc ε point`;
* **`lj_replay`**: on an accepting `replay` of a later rung (transform `T` with `T.src = s`, `T.nxt = nxt`) whose
  keyed steps `lStps` sit on the header after a whole-step prefix, J's rung `ljRung` on `s` reads the statement
  `exRd` (`readAll_exec`) and the executable's outgoing weights are `outW` of the incoming weights at that reading
  (`replay_outW`, matched by the determinism of the fold rounds, the positions and the columns);
* **`ljBP_exec`**: BP (BASE's positions window of `ljCB`) is ALIVE at the end of BASE's accepting `verifyBase`
  (`bp_alive_exec`), BASE's rung at its statement being `baseRungOf` at the executable's incoming weights given W3's
  reading at BASE's header (`hx`) and W3's outgoing weights there (`hw`);
* **`ljSix_exec`** (the inclusion's second half, assembled): on the chain `pre ++ K2 ++ K3 ++ KB ++ _` of W2's and
  W3's accepting `replay` and BASE's accepting `verifyBase`, an executable W2 batch that is NOT `BatchGood` of the
  table its root names (`evLaterW2`'s conjunct) makes J's later rungs' window ESCAPE at the end (`ljSix_end`), with
  W2's doomed start from `w2x_doomed_exec` and BP alive from `ljBP_exec`, its weights link `hw` DISCHARGED (W2's
  batch by `w2BIn_exec`, W2's and W3's outgoing weights by `lj_replay`).
Premises left (none carrying a conclusion): the first rung's reading links `hrd`, `hcx`, `hts`; the steps' widths
`hok2`, `hok3`, `hokB` (from `LaterWidths.stpOK_W2`/`stpOK_W3`/`stpOK_B` under `wJL`); the window positions, order
and receivers' whole-step entries; BASE's target link `hT` and column links `hD`, `hM` (extraction facts, the side
events `Xw`) at W3's reading.

Witness (`nonVacuity`): `pairsOfDs` on one position and two digests yields canonical draws; failure fixture: the
non-canonical word `w2eNC` is not canonical (so `nrmB_wts` needs `hc`). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2E
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBaseRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstW

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterIncl

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK_generatorWeights)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (pairsOfDs ofK_toK exRd drawField_eq replay_outW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps readAll_exec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.HonestClassify (ofK)
open ZK60.Circuit (GF gP)

/-! ## 1. Canonical words -/

/-- **The BAT pairs read off digests are canonical.** -/
theorem pairsOfDs_canon : ∀ (gs : List (ℕ × Fp2 × Fp2)) (ds : List Dig),
    ∀ p ∈ pairsOfDs gs ds, p.2.1.Canon ∧ p.2.2.Canon
  | [], _ => by
    intro p hp
    simp [pairsOfDs] at hp
  | _ :: _, [] => by
    intro p hp
    simp [pairsOfDs] at hp
  | _ :: _, [_] => by
    intro p hp
    simp [pairsOfDs] at hp
  | g :: gs, d0 :: d1 :: ds => by
    intro p hp
    simp only [pairsOfDs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨ZK60.ProtocolClassify.challengeFp2Of_canon _, ZK60.ProtocolClassify.challengeFp2Of_canon _⟩
    · exact pairsOfDs_canon gs ds p hp

section Canon

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

include hU in
/-- **Normalising a batch of canonical weights of the shape's length keeps its weights** (as a list). -/
theorem nrmB_wts (s : Shp) (b : Batch) (hl : b.weights.length = s.rows * s.width) (hc : ∀ a ∈ b.weights, a.Canon) :
    (nrmB U hbij s b).weights = b.weights := by
  unfold nrmB
  dsimp only
  apply List.ext_getElem
  · rw [List.length_ofFn, hl]
  · intro n h1 h2
    rw [List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    exact ofK_toK U hU hbij _ (hc _ (List.getElem_mem h2))

include U in
/-- **`firstW`'s output is canonical and of the next shape's length** (given the generator weights at canonical pairs
and the geometry `hm`). -/
theorem firstW_shp (nttLog : ℕ) (s : Shp) (mw : ℕ) (nxt : Shp) (ps : List (ℕ × Fp2 × Fp2)) (w : List Fp2)
    (hgw : generatorWeights nttLog s mw nxt ps = some w) (hpc : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon)
    (ts : List WTerm) (sc eps : Fp2) (point : List Fp2)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ nxt.rows * nxt.width) :
    (firstW s w ts sc eps point).length = nxt.rows * nxt.width ∧ ∀ x ∈ firstW s w ts sc eps point, x.Canon := by
  obtain ⟨hwl, hwc, -⟩ := dotK_generatorWeights U nttLog s mw nxt ps w hgw hpc
  refine ⟨?_, FirstW.firstW_canon s w ts sc eps point hwc⟩
  rw [FirstW.firstW_length s w ts sc eps point (by rw [hwl]; exact hm), hwl]

end Canon

/-! ## 2. The W2 incoming batch at the executable -/

section W2In

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (H : HIn → Dig)

include hU in
/-- **The W2 incoming batch the reader names has the executable's weights** (`firstW` of the first rung's accepting
values; `w2Wts_exec`, then `nrmB_wts` by `firstW_shp`). -/
theorem w2BIn_exec (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w : List Fp2) (hgw : generatorWeights nttLog s mw nxt ps = some w)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ nxt.rows * nxt.width)
    (xθ : Sx × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8) (x : SxW K Sx Qc)
    (hx : x.1 = some (some xθ, hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
      ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))])) :
    (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).weights = firstW s w ts sc eps point := by
  have hwt := w2Wts_exec U hU hbij J a₃F labB nttLog s nxt mw tsOf H hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point
    ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t' hbt w hgw xθ ts hts m0 w2 mb
  obtain ⟨-, hpairs⟩ := LaterExec.draws_digs H t5 label ptarget gens z sc tg ps t' hbt
  have hpc : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon := by
    rw [hpairs]
    exact pairsOfDs_canon _ _
  obtain ⟨hl, hc⟩ := firstW_shp U nttLog s mw nxt ps w hgw hpc ts sc eps point hm
  have hwB : (w2B U hbij J a₃F labB nttLog s nxt mw tsOf x).weights = firstW s w ts sc eps point := by
    show w2Wts U hbij J a₃F labB nttLog s nxt mw tsOf x.1 = _
    rw [hx]
    exact hwt
  unfold w2BIn
  rw [nrmB_wts U hU hbij nxt _ (by rw [hwB, hl]) (by rw [hwB]; exact hc)]
  exact hwB

end W2In

/-! ## 3. A later rung at the executable's accepting `replay` -/

section Rung

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)
variable {Sx : Type} (s nxt : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4) (e B : ℕ)
  (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx) (gY : List UInt8 → ℕ → K)

include hU in
/-- **J's later rung at the executable's accepting `replay`**: on the header `pre ++ keyed trace of lStps ++ Z` (the
accepting run's fold rounds, positions and columns, `hf`, `hpos`, `hg`), `ljRung` on `s = T.src` reads the statement
`exRd` at its window, and the executable's outgoing weights are `outW` of the incoming weights at that reading. -/
theorem lj_replay (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) (hsrc : T.src = s)
    (hnxt : T.nxt = nxt) (hc : 0 < s.checks) (h : replay H tags nttLog T root b p = some b')
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3))
    (hg : laterCols H tags T root point pos p.cols = some gens)
    (off : Option Dig → UInt64) (pre Z : List (TItem × Dig)) (hpre : tRem W pre = some 0)
    (hok : Link.StpOK (fun c => W (c + off kk)) b.tr.counter
      (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens (1 + 2 * T.src.checks)))
    (ha : a = pre.length + 4)
    (ha3 : a₃ = pre.length + 4 + (Link.stpsOps (rdStps (rsL p (idxCnt T.src.checks T.src.checks)))).length
      + (lt3Stps ptarget gens).length) :
    (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).nextX (pre ++ ((opTrace H b.tr (Link.stpsOps
        (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens (1 + 2 * T.src.checks)))).map
        (keyE kk off) ++ Z))
      = some (xOf ((pre ++ ((opTrace H b.tr (Link.stpsOps
          (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens (1 + 2 * T.src.checks)))).map
          (keyE kk off) ++ Z)).take a),
        exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) p.nextRoot.toList
          (ascii "scalar,ordered-source-and-u"))
      ∧ ∀ m0 w mb, b'.weights = outW U hbij (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) gY nttLog s nxt b.weights
          (exRd H T root b p t2 t3 ptarget gens m0 w mb) := by
  obtain ⟨hr, -, -, eps, t1, hd, -⟩ := (replay_eq_some_iff H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  have hL := ljRung_rd U hbij s hn hnQ e B W a a₃ kk xOf
  dsimp only at hL
  obtain ⟨-, -, -, -, hM, hl0, hlf, hlN, hlB, hp, heF, -, -, -⟩ := hL
  have hk : (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).k = p.fold.rounds.length := by
    show s.rowVars = _
    rw [hr, hsrc]
  have hm2 : (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).m2 = idxCnt T.src.checks T.src.checks := by
    show idxCnt s.checks s.checks = _
    rw [hsrc]
  have ht : (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).t = T.src.checks := by
    show s.checks = _
    rw [hsrc]
  have hra := readAll_exec H (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) kk off T root b p _ _ hd _ _ point ptarget t2
    coeff hf pos t3 hpos gens hk hm2 ht hM hl0 hlf hlN hlB pre Z hpre hok ha ha3
  refine ⟨?_, ?_⟩
  · show ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).readAll _).map _ = _
    rw [hra]
    rfl
  · have hh : (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).h = T.src.codeLog := by
      show s.codeLog = _
      rw [hsrc]
    have hk' : (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).k = T.src.rowVars := by
      show s.rowVars = _
      rw [hsrc]
    obtain ⟨point', ptarget', t2', coeff', pos', t3', gens', hf', hpos', hg', -, -, hW⟩ :=
      replay_outW U hU hbij gY H tags nttLog (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) hp heF T root b p b' hh hk'
        ht hm2 (by rw [hsrc]; exact hc) h
    rw [hf] at hf'
    simp only [Option.some.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf'
    rw [hpos] at hpos'
    simp only [Option.some.injEq, Prod.mk.injEq] at hpos'
    obtain ⟨rfl, rfl⟩ := hpos'
    rw [hg, Option.some.injEq] at hg'
    subst hg'
    intro m0 w mb
    rw [hW m0 w mb, hsrc, hnxt]

end Rung

/-! ## 4. BASE's rung at its statement, and BP alive at the end, at J's instance -/

section BP

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Sx : Type} (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2 a3 b3 : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)
  (nttLog : ℕ) (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (bIn : Sx → Batch)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
  {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
  (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
  (Mn : Z → Fin (2 ^ sB.codeLog) → K) (A eA : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (zOf : List (TItem × Dig) → Z) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (H : HIn → Dig) (tags : Role → MTag)

include hU in
/-- **BP is alive at the end of BASE's accepting run, at J's instance** (`LaterBaseRd.bp_alive_exec` at `ljCB`, BASE's
window at the targets absorb `|preB| + 3`, BP's at the pads absorb `|preB| + 6`, header-read message `extB`). BASE's
rung at its statement is `baseRungOf` at the executable's incoming weights given W3's reading at BASE's header
(`hx`) and W3's outgoing weights there the executable's BASE batch's (`hw`); `hT` (W3's next target is the batch's),
`hD`, `hM` (the opened columns' links, extraction facts) are the remaining links, each at W3's reading. -/
theorem ljBP_exec (root : Dig) (bB : Batch) (pB : BaseP) (t : Tr) (hacc : verifyBase H tags sB root bB pB = some t)
    (hc : 0 < sB.checks) (off : Option Dig → UInt64) (preB ZB : List (TItem × Dig)) (hpre : tRem W preB = some 0)
    (hok : Link.StpOK (fun c => W (c + off kk)) bB.tr.counter
      (LaterBaseRd.bStps sB root bB pB (idxCnt sB.checks sB.checks)))
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (x3 : Option (Sx × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX
      (LaterBaseRd.bHd H preB kk off sB root bB pB) = some (x3, r3))
    (hw : (outB U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf) (ljGY3 sB hnB eB Dn)
      nttLog s3 sB (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x3) r3).weights
        = bB.weights)
    (hT : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextT (ljGY3 sB hnB eB Dn)
      (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn))
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2
        a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat Vn un) x3 r3 = bB.target.toK U)
    (hD : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Dn ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).msgY r3)
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB root bB pB (idxCnt sB.checks sB.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Mn (zOf (LaterBaseRd.bHd H preB kk off sB root bB pB))
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB root bB pB (idxCnt sB.checks sB.checks))) q) = c.m.toK U) :
    rdAlive W (tailSubE W (ljCB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB
        Dn hqB dat un Mn A eA (preB.length + 3) hasMsgB labB zOf relB) 1 (preB.length + 6) hmP labP
        LaterBaseRd.extB)
      (preB ++ ((opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB root bB pB (idxCnt sB.checks sB.checks)))).map
        (keyE kk off) ++ ZB)) := by
  unfold ljCB
  refine LaterBaseRd.bp_alive_exec H U hbij tags hU sB root bB pB t hacc sB.width sB.pads eB hnB rfl rfl hc hqB _ _
    A eA hasMsgB labB _ relB hmP labP W kk off preB ZB hpre hok hM0 hl0 hmP0 hlP ?_ ?_ ?_ ?_
  · rw [hx]
    dsimp only [LRungP.baseH]
    unfold ljClaimB
    dsimp only
    rw [hw]
    rfl
  · rw [hx]
    exact hT
  · intro q c hq
    rw [hx]
    exact hD q c hq
  · intro q c hq
    rw [hx]
    exact hM q c hq

end BP

/-! ## 5. J's later rungs' window escapes at the end of the executable's accepting chain -/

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
/-- **J's later rungs' window ESCAPES at the end of the executable's accepting chain** when the executable's W2 batch
is not `BatchGood` of the table its root names (`evLaterW2`'s conjunct). The chain `τ` is a whole-step prefix `pre`,
then the keyed traces of W2's accepting `replay` (`K2`), W3's (`K3`) and BASE's accepting `verifyBase` (`KB`), then
anything. W2's statement is read by `w2X` (option (A)), W2's incoming batch is `w2BIn`, its data `w2Dat`; every
hand-off is J's (`ljSix_handOK`); W2's doomed start is `w2x_doomed_exec`; BP alive at the end is `ljBP_exec`, whose
weights link is DISCHARGED here (W2's batch through `w2BIn_exec`, W2's and W3's outgoing weights through `lj_replay`).
Premises: the shapes; the first rung's executable values and reading links (`hrd`, `hcx`, `hts`); the executable's
runs; the steps' widths (`hok2`, `hok3`, `hokB`); the window positions; the receivers' entries (`en*`, `t*`) and
window order (`h0`..`h4`); BASE's links `hT`, `hD`, `hM` at W3's reading `(x3, r3)` (`hx3`, `hr3` name it). -/
theorem ljSix_exec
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
    (h0 : a2 ≤ b2a) (h1 : b2a ≤ a3) (h2 : a3 ≤ b3a) (h3 : b3a ≤ aB) (h4 : aB ≤ aP)
    (en1 : b2a < τ.length) (u1 : tRem W (τ.take b2a) = some 0)
    (en2 : a3 < τ.length) (u2 : tRem W (τ.take a3) = some 0)
    (en3 : b3a < τ.length) (u3 : tRem W (τ.take b3a) = some 0)
    (en4 : aB < τ.length) (u4 : tRem W (τ.take aB) = some 0)
    (en5 : aP < τ.length) (u5 : tRem W (τ.take aP) = some 0)
    (u0 : tRem W (τ.take a2) = some 0)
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
  subst ha2 haB haP
  -- lengths
  have hK2l : 4 ≤ K2.length := by
    rw [hK2, List.length_map, Block.opTrace_length]
    unfold lStps
    rw [Link.stpsOps_append, List.length_append]
    have e : (Link.stpsOps (lPre T2 w2Root b2)).length = 4 := rfl
    omega
  -- W2's doomed start
  have hdoom := w2x_doomed_exec U hU hbij J a₃F labF nttLog s mw tsOf s2 hn2 hq2 e2 B2 W b2a kk Vr ur H
    (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2X J a₃F labF (pre.length + 4)) Vn)
    hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t'
    hbt w hgw xθ ts hts m0 w2 mb b2.tr T2 w2Root b2
    (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)) ++ (lt3Stps ptarget2 gens2
      ++ rdStps (LaterRd.rsLB (1 + 2 * T2.src.checks)))) kk off pre (K3 ++ (KB ++ ZZ)) τ
    (by rw [hτ, hK2]; rfl) ha2F hrd hcx hr hw hwb hng
  -- the prefixes' whole steps
  have hpre2 : tRem W (pre ++ K2) = some 0 := by
    rw [hK2]
    exact LaterRd.tRem_keyed H W kk off pre b2.tr _ hpre hok2
  have hpre3 : tRem W (pre ++ K2 ++ K3) = some 0 := by
    rw [hK3]
    exact LaterRd.tRem_keyed H W kk off (pre ++ K2) b3.tr _ hpre2 hok3
  -- W3's reading at BASE's header, and W2's within it
  set K0B := (opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bPre sB rootB pB))).map (keyE kk off) with hK0B
  have hbHd : LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB
      = (pre ++ K2) ++ ((opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks)
        ptarget3 gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off) ++ K0B) := by
    unfold LaterBaseRd.bHd
    rw [← hK3]
    simp only [List.append_assoc]
    rfl
  obtain ⟨hn3x, hW3⟩ := lj_replay U hU hbij H tags nttLog s3 sB hn3 hq3 e3 B3 W a3 b3a kk
    (ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2X J a₃F labF (pre.length + 4))).nextX
    (ljGY3 sB hnB eB Dn) T3 root3 b3 p3 bB hs3 hx3' hc3 hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3 hpos3 hg3
    off (pre ++ K2) K0B hpre2 hok3 ha3 hb3
  have hK3l : 4 ≤ K3.length := by
    rw [hK3, List.length_map, Block.opTrace_length]
    unfold lStps
    rw [Link.stpsOps_append, List.length_append]
    have e : (Link.stpsOps (lPre T3 root3 b3)).length = 4 := rfl
    omega
  have htk3 : ((pre ++ K2) ++ ((opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks
      T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off) ++ K0B)).take a3
      = pre ++ (K2 ++ (K3 ++ K0B).take 4) := by
    rw [← hK3, ha3, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  obtain ⟨hn2x, hW2⟩ := lj_replay U hU hbij H tags nttLog s2 s3 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk
    (w2X J a₃F labF (pre.length + 4)) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2X J a₃F labF (pre.length + 4)) Vn) T2 w2Root b2 p2 b3 hs2 hx2 hc2 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2 off pre ((K3 ++ K0B).take 4) hpre hok2 rfl hb2
  have htk2 : (pre ++ ((opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks)
      ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk off) ++ (K3 ++ K0B).take 4)).take (pre.length + 4)
      = τ.take (pre.length + 4) := by
    have hle : pre.length + 4 ≤ (pre ++ K2).length := by
      rw [List.length_append]
      omega
    rw [← hK2, hτ, ← List.append_assoc pre K2, ← List.append_assoc pre K2, List.take_append_of_le_length hle,
      List.take_append_of_le_length hle]
  have hxB : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2X J a₃F labF (pre.length + 4))).nextX (LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB)
      = some (x3, r3) := by
    rw [hbHd]
    refine hn3x.trans ?_
    have e2 : (ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2X J a₃F labF (pre.length + 4))).nextX
        (pre ++ (K2 ++ (K3 ++ K0B).take 4)) = some (w2X J a₃F labF (pre.length + 4) (τ.take (pre.length + 4)),
          exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
            (ascii "scalar,ordered-source-and-u")) := by
      rw [hK2]
      refine hn2x.trans ?_
      rw [htk2]
    rw [htk3, e2, hx3, hr3]
  -- W2's incoming batch, and the weights link
  have hx1 : (w2X J a₃F labF (pre.length + 4) (τ.take (pre.length + 4))).1 = some (some xθ, hdRd m0 (T.squeeze H).1
      rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
    show ((fL J a₃F labF).readAll (τ.take (pre.length + 4))).map
      (fun r => (J.childX ((τ.take (pre.length + 4)).take J.a₂), r)) = _
    rw [hrd, List.take_take, Nat.min_eq_left ha2F, hcx]
    rfl
  have hw2in := w2BIn_exec U hU hbij J a₃F labF nttLog s s2 mw tsOf H hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point
    ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t' hbt w hgw hm xθ ts hts m0 w2 mb _ hx1
  have hwB : (outB U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2X J a₃F labF (pre.length + 4))) (ljGY3 sB hnB eB Dn) nttLog s3 sB (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3
        B2 B3 W (pre.length + 4) b2a a3 b3a kk (w2X J a₃F labF (pre.length + 4)) nttLog Vn
        (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) x3) r3).weights = bB.weights := by
    rw [hx3, hr3]
    show outW U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2X J a₃F labF (pre.length + 4))) (ljGY3 sB hnB eB Dn) nttLog s3 sB (outW U hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W
        (pre.length + 4) b2a kk (w2X J a₃F labF (pre.length + 4))) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W
          (pre.length + 4) b2a a3 b3a kk (w2X J a₃F labF (pre.length + 4)) Vn) nttLog s2 s3
          (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf (w2X J a₃F labF (pre.length + 4)
            (τ.take (pre.length + 4)))).weights
          (exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
            (ascii "scalar,ordered-source-and-u")))
        (exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
          (ascii "scalar,ordered-source-and-u")) = _
    rw [hw2in, ← hwb]
    unfold ljW2
    rw [← hW2]
    unfold ljW3
    rw [← hW3]
  have hBP := ljBP_exec U hU hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
    (w2X J a₃F labF (pre.length + 4)) nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB
    (w2Dat U Vr ur) un Mn A eA hasMsgB labB zOf relB hmP labP H tags rootB bB pB tB hacc hcB off (pre ++ K2 ++ K3) ZZ
    hpre3 hokB hM0 hl0 hmP0 hlP x3 r3 hxB hwB hT hD hM
  have hτB : τ = (pre ++ K2 ++ K3) ++ ((opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB
      (idxCnt sB.checks sB.checks)))).map (keyE kk off) ++ ZZ) := by
    rw [hτ, ← hKB]
    simp only [List.append_assoc]
  refine ljSix_end U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
    (w2X J a₃F labF (pre.length + 4)) nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB
    (w2Dat U Vr ur) un Mn A eA ((pre ++ K2 ++ K3).length + 3) hasMsgB labB zOf relB ((pre ++ K2 ++ K3).length + 6) hmP
    labP LaterBaseRd.extB hU hgeo2 hrows2 hmw2 h642 (w2_hin U hbij J a₃F labF nttLog s s2 mw tsOf) hgeo3 hrows3 hmw3
    h643 hBr h0 h1 h2 h3 h4 τ en1 u1 en2 u2 en3 u3 en4 u4 en5 u5 ?_ u0 hdoom
  rw [hτB]
  exact hBP

end Six

end ZK60.Lib.SegmentRun.JTowerSound.LaterIncl

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterIncl

open ZK60.Exec ZK60.B6b

/-- The component's non-vacuity (gate convention): `pairsOfDs` on one position and two digests yields canonical BAT
draws (`pairsOfDs_canon`, premise); failure fixture: the non-canonical word `LaterW2E.w2eNC` (`c0 = p`) is NOT
canonical, so `nrmB_wts`'s canonicity premise is a real check (a non-canonical weight is replaced by its canonical
word). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ p ∈ LaterExec.pairsOfDs [(3, Fp2.zero, Fp2.zero)] [zeroDig, zeroDig], p.2.1.Canon ∧ p.2.2.Canon
  honestAccepts _ := ¬ LaterW2E.w2eNC.Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), pairsOfDs_canon _ _, fun h => absurd h.1 (by
    show ¬ (LaterW2E.w2eNC.c0.v.toNat < ZK60.Circuit.gP)
    rw [show LaterW2E.w2eNC.c0.v.toNat = ZK60.Circuit.gP from rfl]
    exact lt_irrefl _)⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterIncl
