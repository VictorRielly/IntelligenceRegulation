/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L24: **the later rungs' step
parses `hok2`, `hok3`, `hokB` of `LaterPos.ljSix_pos` under the forest rule `wJL`**, from the transcript counters on
the chain.

`replay` continues on the incoming batch's transcript: an accepting later rung's outgoing transcript IS the run of its
steps `lStps` from the incoming one (`rep_tr`), so its counter advances by the steps' squeezes, `k + 1 + m2 + wB`
(`rep_ctr`, `stpsSq_lStps`). With W2's starting counter at the first rung's end (`kr + 1 + m2 + wB`, the tower lane's
counter on `K_open`) and `K_open`'s offset `oJ`, `LaterWidths.stpOK_W2` / `stpOK_W3` / `stpOK_B` give the three step
parses at the counters the chain reaches.

**What is proved.**
* `stpsSq_rdStps`, **`stpsSq_lStps`** (a later rung's steps have `k + 1 + m2 + wB` squeezes);
* **`rep_tr`** (an accepting `replay`'s outgoing transcript is the run of `lStps` from the incoming one, at the named
  fold, positions and columns), **`rep_ctr`** (its counter);
* **`ljHok`**: `ljSix_pos`'s `hok2`, `hok3`, `hokB` at the rule `wJL pr wT g kr m2 wB (nsLat …)` (the later runs read
  off the replays' own shapes), from W2's starting counter `hc2`, `K_open`'s offset `hoff`, W2's and W3's accepting
  `replay` and the runs' positivity and size.
Premises named (none carrying a conclusion): `hc2 : b2.tr.counter = ofNat (kr + 1 + m2 + wB)` (the first rung's end on
`K_open`: the tower lane's counter fact), `hoff : off kk = ofNat (oJ …)`, the positivity of the runs and the 64-bit
bound (numbers of the profile).

Witness (`nonVacuity`): `stpsSq_rdStps` on two rounds of `1` and `3` squeezes gives `4`; failure fixture: the absorb
steps alone (`lPre`-shaped `ab` steps) have NO squeeze, so a counter computed from them would not advance (`0 ≠ 4`).
No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgtJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWidths

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterCtr

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB tH_eq lt3_ops ldraws_tr stpsSq_lPre
  abOnly_lt3)
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt (gens_len)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)

/-! ## 1. Squeeze counts -/

/-- The squeezes of a run of message rounds: the sum of the rounds' squeeze counts. -/
theorem stpsSq_rdStps : ∀ rs : List (List UInt8 × List UInt8 × ℕ),
    Link.stpsSq (rdStps rs) = (rs.map (fun r => r.2.2)).sum
  | [] => rfl
  | r :: rs => by
    rw [rdStps_cons, Link.stpsSq_cons, Link.stpsSq_cons, stpsSq_rdStps rs, List.map_cons, List.sum_cons]
    simp [Link.Stp.nsq]

/-- The fold rounds' squeezes: one per round. -/
theorem fRs_sq (ms : List (Fp2 × Fp2)) : ((fRs ms).map (fun r => r.2.2)).sum = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    show 1 + ((fRs ms).map (fun r => r.2.2)).sum = ms.length + 1
    omega

/-- **A later rung's steps have `k + 1 + m2 + wB` squeezes** (`ε`, the `k` fold rounds, the positions, the BAT). -/
theorem stpsSq_lStps (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (ptarget : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    Link.stpsSq (lStps T root b p m2 ptarget gens wB) = p.fold.rounds.length + 1 + m2 + wB := by
  unfold lStps
  rw [Link.stpsSq_append, Link.stpsSq_append, Link.stpsSq_append, stpsSq_lPre, stpsSq_ab _ (abOnly_lt3 ptarget gens),
    stpsSq_rdStps, stpsSq_rdStps]
  unfold rsL rsLB
  rw [List.map_cons, List.map_append, List.sum_cons, List.sum_append, fRs_sq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-! ## 2. The outgoing transcript of an accepting `replay` -/

section Rep

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **An accepting `replay`'s outgoing transcript is the run of its steps** from the incoming batch's transcript, at
the named fold, positions and columns. -/
theorem rep_tr (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) (hn : 0 < T.src.checks)
    (h : replay H tags nttLog T root b p = some b')
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3))
    (hg : laterCols H tags T root point pos p.cols = some gens) :
    b'.tr = runOps H b.tr (Link.stpsOps (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens
      (1 + 2 * T.src.checks))) := by
  obtain ⟨-, -, -, eps, t1, hd, -, point', ptarget', t2', coeff', hf', pos', t3', hpos', hpl, gens', hg', sc, tg,
    pairs, t4, hdr, w, -, rfl⟩ := (replay_eq_some_iff H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf'
  rw [hpos] at hpos'
  simp only [Option.some.injEq, Prod.mk.injEq] at hpos'
  obtain ⟨rfl, rfl⟩ := hpos'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  have hgl : gens.length = T.src.checks := gens_len H tags T root point t2 p pos t3 gens hn hpos hpl hg
  have h3 := tH_eq H T root b p _ _ hd _ _ (point, ptarget, t2, coeff) hf pos t3 hpos
  show t4 = _
  rw [ldraws_tr H _ _ _ _ _ _ _ _ hdr, hgl, lt3_ops, ← h3]
  unfold lStps
  rw [Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append, runOps_append, runOps_append, runOps_append]

/-- **The counter after an accepting `replay`**: the incoming counter plus `k + 1 + m2 + wB`. -/
theorem rep_ctr (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) (hn : 0 < T.src.checks)
    (h : replay H tags nttLog T root b p = some b')
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3))
    (hg : laterCols H tags T root point pos p.cols = some gens) :
    b'.tr.counter = b.tr.counter + UInt64.ofNat (p.fold.rounds.length + 1 + idxCnt T.src.checks T.src.checks
      + (1 + 2 * T.src.checks)) := by
  rw [rep_tr H tags nttLog T root b p b' hn h point ptarget t2 coeff pos t3 gens hf hpos hg, runOps_counter,
    Link.opsCtr_stpsOps, stpsSq_lStps]

end Rep

/-! ## 3. The three step parses at J's rule -/

section Hok

variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (wT g kr m2 wB : ℕ)
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **`hok2`, `hok3`, `hokB` of `ljSix_pos` at the forest rule `wJL`** (the later runs `nsLat` read off W2's, W3's
and BASE's shapes), from W2's starting counter at the first rung's end (`hc2`), `K_open`'s offset (`hoff`), and W2's
and W3's accepting `replay` at the named fold, positions and columns. -/
theorem ljHok (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < wB) (kk : Option Dig) (off : Option Dig → UInt64)
    (hoff : off kk = UInt64.ofNat (oJ pr wT g))
    -- W2's accepting replay
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hc2n : 0 < T2.src.checks)
    (hR2 : replay H tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds H p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 H T2 w2Root b2 p2).squeeze
      H).1).mul b2.target)) ((laterT0 H T2 w2Root b2 p2).squeeze H).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb H (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      H T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols H tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replay
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hc3n : 0 < T3.src.checks)
    (hR3 : replay H tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds H p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 H T3 root3 b3 p3).squeeze
      H).1).mul b3.target)) ((laterT0 H T3 root3 b3 p3).squeeze H).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb H (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      H T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols H tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- BASE
    (sB : Shp) (rootB : Dig) (pB : BaseP)
    -- W2's starting counter: the first rung's end on `K_open`
    (hc2 : b2.tr.counter = UInt64.ofNat (kr + 1 + m2 + wB))
    -- the runs' positivity and size
    (hm22 : 0 < idxCnt T2.src.checks T2.src.checks) (hm23 : 0 < idxCnt T3.src.checks T3.src.checks)
    (hm2B : 0 < idxCnt sB.checks sB.checks)
    (h64 : oL pr wT g kr m2 wB + (p2.fold.rounds.length + 1 + idxCnt T2.src.checks T2.src.checks
      + (1 + 2 * T2.src.checks)) + (p3.fold.rounds.length + 1 + idxCnt T3.src.checks T3.src.checks
      + (1 + 2 * T3.src.checks)) + 1 < 2 ^ 64) :
    let W := wJL pr wT g kr m2 wB (nsLat p2.fold.rounds.length (idxCnt T2.src.checks T2.src.checks)
      (1 + 2 * T2.src.checks) p3.fold.rounds.length (idxCnt T3.src.checks T3.src.checks) (1 + 2 * T3.src.checks)
      (idxCnt sB.checks sB.checks))
    Link.StpOK (fun c => W (c + off kk)) b2.tr.counter
        (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks))
      ∧ Link.StpOK (fun c => W (c + off kk)) b3.tr.counter
        (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks))
      ∧ Link.StpOK (fun c => W (c + off kk)) bB.tr.counter (bStps sB rootB bB pB (idxCnt sB.checks sB.checks)) := by
  intro W
  have hc3 := rep_ctr H tags nttLog T2 w2Root b2 p2 b3 hc2n hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
  have hcB := rep_ctr H tags nttLog T3 root3 b3 p3 bB hc3n hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3 hpos3 hg3
  rw [hc3, hc2, Link.u64_ofNat_add, Link.u64_ofNat_add] at hcB
  rw [hc2, Link.u64_ofNat_add] at hc3
  rw [hoff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2]
    exact stpOK_W2 pr wT g kr m2 wB p2.fold.rounds.length (idxCnt T2.src.checks T2.src.checks) (1 + 2 * T2.src.checks)
      p3.fold.rounds.length (idxCnt T3.src.checks T3.src.checks) (1 + 2 * T3.src.checks) (idxCnt sB.checks sB.checks) hp T2 w2Root b2 p2 ptarget2 gens2 rfl hm22 (by omega)
      (by omega)
  · rw [hc3]
    exact stpOK_W3 pr wT g kr m2 wB p2.fold.rounds.length (idxCnt T2.src.checks T2.src.checks) (1 + 2 * T2.src.checks)
      p3.fold.rounds.length (idxCnt T3.src.checks T3.src.checks) (1 + 2 * T3.src.checks) (idxCnt sB.checks sB.checks) hp T3 root3 b3 p3 ptarget3 gens3 rfl hm22 (by omega) hm23
      (by omega) (by omega)
  · rw [hcB]
    exact stpOK_B pr wT g kr m2 wB p2.fold.rounds.length (idxCnt T2.src.checks T2.src.checks) (1 + 2 * T2.src.checks)
      p3.fold.rounds.length (idxCnt T3.src.checks T3.src.checks) (1 + 2 * T3.src.checks) (idxCnt sB.checks sB.checks) hp sB rootB bB pB hm22 (by omega) hm23 (by omega) hm2B (by omega)

end Hok

end ZK60.Lib.SegmentRun.JTowerSound.LaterCtr

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterCtr

open ZK60.Exec
open ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): two rounds of `1` and `3` squeezes have `4` squeezes
(`stpsSq_rdStps`); failure fixture: two absorb steps alone have none, so the counter needs the rounds' squeezes. No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.stpsSq (rdStps [([1], [2], 1), ([3], [4], 3)]) = 4
  honestAccepts _ := Link.stpsSq [Link.Stp.ab [1] [2], Link.Stp.ab [3] [4]] ≠ 4

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show Link.stpsSq (rdStps [([1], [2], 1), ([3], [4], 3)]) = 4 by rw [stpsSq_rdStps]; rfl,
    show Link.stpsSq [Link.Stp.ab [1] [2], Link.Stp.ab [3] [4]] ≠ 4 by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterCtr
