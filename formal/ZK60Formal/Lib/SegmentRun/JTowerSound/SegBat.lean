/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (e), session 11:
**segment 3 of `segsJ` is the executable run**: `blockT3`'s absorbs, then the BAT's label and `1 + 2·|gens|` draws.

After the positions (`SegExec.exec_seg2`), `firstBlockReplay` absorbs the scalar target and, per position, its index
and its pair (`blockT3`), then `firstBatchW` runs `draws`: the label absorb, the scalar draw and two draws per position.
These are segment 3's steps `t3Stps ptarget gens ++ batStps wB` (`SegJ.lean`) with `wB = 1 + 2·|gens|`; segment 3 reads
`ptarget` and `gens` off the chain (`ptJ`, `gensJ`), which are the executable's (`SegPt.readers_seg2`):

* `gens_fold`, **`blockT3_ops`** (`blockT3` is the run of `t3Stps`);
* `drawField_tr`, `foldl_drawStep_tr` (with `TowerExec.foldl_drawStep_none`), **`draws_tr`** (an accepting `draws`
  leaves the run of `batStps (1 + 2·|gens|)`);
* `stpsSq_s2` (segment 2 squeezes `|rounds| + 1 + m2` times), `seg2Tr_key`, `seg2Tr_counter`;
* **`exec_seg3`**: the executable's transcript after `draws` is the run of segment 3's steps from the positions'
  transcript;
* **`seg3_chain`**: on the nest chain of segments 1 and 2 at the executable's target, the executable's final transcript
  ends at the chain's last digest after segment 3's heads (read off that chain), and the new entries are its trace.

No probability bound. Witness `nonVacuity`: `stpsSq` of `batStps 3` is `3` (one scalar draw and one position's two), and
`TowerExec.foldl_drawStep_none` on a one-position list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegPt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds firstOpeningProfile oldCols drawFields
  claimBatch blockT3 draws drawStep drawField)

section SegBat

variable (H : HIn → Dig)

/-- `blockT3`'s per-position absorbs are the run of their steps. -/
theorem gens_fold : ∀ (gens : List (ℕ × Fp2 × Fp2)) (t : Tr),
    gens.foldl (fun t g => (t.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-w2-old-targets") [g.2.1, g.2.2]) t
      = runOps H t (Link.stpsOps (gens.flatMap (fun g =>
          [Link.Stp.ab (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
            Link.Stp.ab (ascii "b6b-w2-old-targets") (fpB [g.2.1, g.2.2])])))
  | [], _ => rfl
  | g :: gs, t => by
    rw [List.foldl_cons, List.flatMap_cons, Link.stpsOps_append, runOps_append, gens_fold gs]
    rfl

/-- **`blockT3` is the run of `t3Stps`.** -/
theorem blockT3_ops (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    blockT3 H t ptarget gens = runOps H t (Link.stpsOps (t3Stps ptarget gens)) := by
  unfold blockT3 t3Stps
  rw [Link.stpsOps_cons]
  exact gens_fold H gens _

/-- An accepting draw is one squeeze. -/
theorem drawField_tr (t : Tr) (z : Bool) (w : Fp2) (t' : Tr) (h : drawField H t z = some (w, t')) :
    t' = (t.squeeze H).2 := by
  unfold drawField at h
  dsimp only at h
  split_ifs at h
  exact (congrArg Prod.snd (Option.some.inj h)).symm

/-- An accepting run of `drawStep` (two draws per position) is the run of `2·|gens|` squeezes. -/
theorem foldl_drawStep_tr (z : Bool) : ∀ (gens : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2))
    (t : Tr) (tg' : Fp2) (ps' : List (ℕ × Fp2 × Fp2)) (t' : Tr),
    gens.foldl (drawStep H z) (some (tg, ps, t)) = some (tg', ps', t') →
    t' = runOps H t (List.replicate (2 * gens.length) Op.squeeze)
  | [], tg, ps, t, tg', ps', t', h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]
    rfl
  | g :: gs, tg, ps, t, tg', ps', t', h => by
    rw [List.foldl_cons] at h
    rcases h1 : drawField H t z with _ | ⟨a, ta⟩
    · have e : drawStep H z (some (tg, ps, t)) g = none := by simp only [drawStep, h1]
      rw [e, ZK60.B6b.TowerExec.foldl_drawStep_none] at h
      cases h
    · rcases h2 : drawField H ta z with _ | ⟨u, tu⟩
      · have e : drawStep H z (some (tg, ps, t)) g = none := by simp only [drawStep, h1, h2]
        rw [e, ZK60.B6b.TowerExec.foldl_drawStep_none] at h
        cases h
      · have e : drawStep H z (some (tg, ps, t)) g
            = some ((tg.add (a.mul g.2.1)).add (u.mul g.2.2), ps ++ [(g.1, a, u)], tu) := by
          simp only [drawStep, h1, h2]
        rw [e] at h
        rw [foldl_drawStep_tr z gs _ _ tu tg' ps' t' h, drawField_tr H ta z u tu h2, drawField_tr H t z a ta h1,
          List.length_cons, show 2 * (gs.length + 1) = 2 * gs.length + 1 + 1 by ring, List.replicate_succ,
          List.replicate_succ]
        rfl

/-- **An accepting `draws` leaves the run of `batStps (1 + 2·|gens|)`** (the label absorb, the scalar draw, two draws
per position). -/
theorem draws_tr (t : Tr) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws H t (ascii "b6b-w2-bat-weights") target gens z = some (sc, tg, ps, t')) :
    t' = runOps H t (Link.stpsOps (batStps (1 + 2 * gens.length))) := by
  unfold draws at h
  rcases h1 : drawField H (t.absorb H (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) z
    with _ | ⟨s, ts⟩
  · rw [h1] at h
    cases h
  · rw [h1] at h
    dsimp only at h
    rcases h2 : gens.foldl (drawStep H z) (some (target.mul s, [], ts)) with _ | ⟨tg2, ps2, t2⟩
    · rw [h2] at h
      cases h
    · rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2.2, foldl_drawStep_tr H z gens _ _ ts tg2 ps2 t2 h2, drawField_tr H _ z s ts h1]
      unfold batStps
      rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_nil, List.append_nil,
        show 1 + 2 * gens.length = 2 * gens.length + 1 by ring]
      rfl

/-- **Segment 2 squeezes `|rounds| + 1 + m2` times.** -/
theorem stpsSq_s2 (P : JSegP) (o : JHd) (x : Fp2) :
    Link.stpsSq (s2 P o x) = o.rung.fold.rounds.length + 1 + P.m2 := by
  unfold s2
  simp only [Link.stpsSq_cons, Link.stpsSq_append, stpsSq_folds, foldAb, List.length_map, Link.Stp.nsq]
  simp only [Link.stpsSq, List.map_nil, List.sum_nil]
  omega

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- The positions' transcript (segment 2's run from `seg1Tr`) is keyed `K_open`. -/
theorem seg2Tr_key (P : JSegP) (o : JHd) (cA cC : Tr) (x : Fp2) :
    (runOps H (seg1Tr domain pr H P o cA cC (Tr.newTagged H (ascii firstOpeningProfile) P.kOpen))
      (Link.stpsOps (s2 P o x))).key = some P.kOpen := by
  rw [runOps_key]
  exact seg1Tr_key domain pr H P o cA cC _ rfl

/-- The positions' transcript is at counter `|rounds| + 1 + m2`. -/
theorem seg2Tr_counter (P : JSegP) (o : JHd) (cA cC : Tr) (x : Fp2) :
    (runOps H (seg1Tr domain pr H P o cA cC (Tr.newTagged H (ascii firstOpeningProfile) P.kOpen))
      (Link.stpsOps (s2 P o x))).counter = UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2) := by
  rw [runOps_counter, Link.opsCtr_stpsOps, seg1Tr_counter domain pr H P o cA cC _ rfl, stpsSq_s2, UInt64.zero_add]

/-- **Item 3 (e): the executable's transcript after `draws` is the run of segment 3's steps** from the positions'
transcript `t4` (at `ptarget`, the pairs `gens` and `wB = 1 + 2·|gens|`). -/
theorem exec_seg3 (t4 : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (wB : ℕ) (hwB : wB = 1 + 2 * gens.length)
    (hbt : draws H (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens z = some (sc, tg, ps, t5)) :
    t5 = runOps H t4 (Link.stpsOps (t3Stps ptarget gens ++ batStps wB)) := by
  rw [Link.stpsOps_append, runOps_append, ← blockT3_ops, hwB]
  exact draws_tr H _ ptarget gens z sc tg ps t5 hbt

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **Segment 3 continues the executable run on the chain**: on the nest chain of segments 1 and 2 at the executable's
target, with segment 3's heads read off that chain, the executable's transcript after `draws` ends at the chain's last
digest after segment 3's heads, and the new entries, read through `toTK`, are its run's trace read through `keyE`
(premises: `readers_seg2`'s, `draws` accepting, `wB = 1 + 2·|gens|`, segment 3's widths and fits at counter
`|rounds| + 1 + m2`). -/
theorem seg3_chain (tags : ZK60.B6b.TowerExec.Role → MTag) (P : JSegP) (o : JHd) (cA cC : Tr)
    (hkA : cA.key = some P.kOpen) (hkC : cC.key = some P.kOpen) (h0A : cA.counter = 0) (h0C : cC.counter = 0)
    (hpA : cA.state = o.prevA) (hpC : cC.state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
    (tgt : Fp2) (ts : List ZK60.B6b.TowerExec.WTerm)
    (hcb : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts))
    (eps : Fp2) (t2 : Tr)
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o tgt)), NIt.Fits R L (.std (some P.kOpen) it))
    (heps : (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G (ctxTr domain pr (liftH G) P o cA cC).state)
      o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r)
    (pos : List ℕ) (t4 : Tr)
    (hpos : (r.2.2.1.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
      (liftH G) P.G.a.checks P.G.a.domain = some (pos, t4))
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldCols (liftH G) tags P.G o.aRoot o.hRoot r.1 pos o.rung.cols = some gens)
    (z : Bool) (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (hwB : P.wB = 1 + 2 * gens.length)
    (hbt : draws (liftH G) (blockT3 (liftH G) t4 r.2.1 gens) (ascii "b6b-w2-bat-weights") r.2.1 gens z
      = some (sc, tg, ps, t5))
    (h3ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (t3Stps r.2.1 gens ++ batStps P.wB))
    (h3fit : ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps r.2.1 gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it)) :
    t5.state = (nestEncB R P.key domain hs L hL).lastD G ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
          ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
        ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
          ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap (stepsK R L off W hW hW64).items))
    ∧ (((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
          ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
        ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
          ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap (stepsK R L off W hW hW64).items)).drop
          ((nestEncB R P.key domain hs L hL).chainFrom G
            ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
            ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)).length).map (toTE (toTK R L off))
      = (opTrace (liftH G) t4 (Link.stpsOps (t3Stps r.2.1 gens ++ batStps P.wB))).map (keyE (some P.kOpen) off) := by
  obtain ⟨-, -, hP, -, hG⟩ := readers_seg2 pr R L domain off W hW hW64 hs hL G tags P o cA cC hkA hkC h0A
    h0C hpA hpC hpF h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws tb hws tgt ts hcb eps t2 h2ok h2fit heps r hfr pos t4
    hpos hm2 gens hold
  have hc2 := exec_seg2_chain domain pr R L off W hW hW64 hs hL G P o cA cC hkA hkC h0A h0C hpA hpC hpF h1ok h1fit
    hrA hrC hrF hcnt hctx hgeo tgt eps t2 h2ok h2fit heps r hfr pos t4 hpos hm2
  have h4 := exec_seg2 (liftH G) domain pr P o cA cC tgt eps t2 heps r hfr pos t4 hpos hm2
  have hk4 : t4.key = some P.kOpen := by
    rw [h4]
    exact seg2Tr_key (liftH G) domain pr P o cA cC tgt
  have hc4 : t4.counter = UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2) := by
    rw [h4]
    exact seg2Tr_counter (liftH G) domain pr P o cA cC tgt
  have h5 := exec_seg3 (liftH G) t4 r.2.1 gens z sc tg ps t5 P.wB hwB hbt
  unfold seg3
  rw [hP, hG, h5]
  exact runSteps_nest R L off W hW hW64 P.key domain hs hL G _ t4 (some P.kOpen) _ _ hk4 hc4 h3ok h3fit hc2.1

end SegBat

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegBat

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (drawStep)

/-- The fixture's oracle: every query answered by the all-zero digest. -/
def nvH : HIn → Dig := fun _ => ⟨List.replicate 32 0, rfl⟩

/-- The component's non-vacuity (gate convention): segment 3's BAT run for one position (`wB = 1 + 2·1 = 3`) has three
squeezes (`stpsSq (batStps 3) = 3`; `exec_seg3`'s premise `wB = 1 + 2·|gens|` holds at `wB = 3` for one position and
FAILS at `wB = 1`); and a refused draw run stays refused (`TowerExec.foldl_drawStep_none` on one position). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (3 : ℕ) = 1 + 2 * [((0 : ℕ), Fp2.zero, Fp2.zero)].length
  honestAccepts _ := Link.stpsSq (batStps 3) = 3 ∧ (1 : ℕ) ≠ 1 + 2 * [((0 : ℕ), Fp2.zero, Fp2.zero)].length
    ∧ [((0 : ℕ), Fp2.zero, Fp2.zero)].foldl (drawStep nvH true) none = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl, by decide, ZK60.B6b.TowerExec.foldl_drawStep_none nvH true _⟩

end ZK60.Lib.SegmentRun.JTowerSound.SegBat
