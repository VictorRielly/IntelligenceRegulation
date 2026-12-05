/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 5 (session 13):
**the whole first-rung window from the tower verifier's acceptance**.

On an accepting `towerVerify` (the block tower's `verify_attached`) whose first rung is the installed executable
`firstBlock` (the bridgeH lane's `fH` form: `firstBlock H tags G kOpen nttLog allowZero src expand`), with the head
program's output `o` carrying the verifier's roots, values, source claims and decoded rung, every executable value
`seg3_chain` (`SegBat.lean`) asks for exists and the chain of J's three segments IS the executable's run:

* `mapM_some_length`, `oldCols_length` (an accepting `oldCols` has one pair per position), `firstBatchW_draws` (an
  accepting BAT has accepting draws);
* `WinC`: `seg3_chain`'s conclusion as a predicate (the transcript after the BAT's draws ends at the chain's last digest
  after the three segments, and segment 3's entries are its trace);
* **`win_exec`**: from `towerVerify … = some t'` (the bind and the first rung accept): the bind's draws `ws`
  (`bind_blk`), the batched target `tgt` (`claimBatch`), `ε`, the fold rounds, the positions, the old-column pairs,
  the BAT's draws, and `WinC` at the anchor's and the context's pre-transcripts `anchorPre K_open pk` and
  `new_tagged("b6b-native-tower-plan", K_open)`.

Named premises (as in `seg3_chain` and `bind_parent`): `hsq` (the block transcript's draw counter is `cnt`), the
decoded rung is the output's (`hdec`), the output's `prev` digests are the three pre-transcripts' states (on the
wrapper `wrapJ` they hold by `rfl` at `liftH G`, `SegBind.lean`), `hm2`, `hwB`, and the profile's widths and fits of
the three segments' steps (quantified over the values the run computes).

No probability bound. Witness `nonVacuity`: `mapM_some_length` on a concrete accepting `mapM`, and a refusing one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegBind
import ZK60Formal.B6bFirstExecSpec
import ZK60Formal.B6bTowerExecSpec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds firstOpeningProfile oldCols drawFields
  claimBatch blockT3 draws BlockCfg firstBlock firstBlockReplay firstBatchW towerVerify bindBlock context decodeTower
  FirstRungP Role Shp WTerm firstBlockReplay_eq_some_iff towerVerify_ok_iff)

section WinExec

/-- **An accepting `mapM` keeps the length.** -/
theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM f = some bs → bs.length = l.length
  | [], bs, h => by
    rw [List.mapM_nil] at h
    have e : (some [] : Option (List β)) = some bs := h
    cases e
    rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    rcases hf : f a with _ | b
    · rw [hf] at h
      cases h
    · rcases hl : l.mapM f with _ | bs'
      · rw [hf, hl] at h
        cases h
      · rw [hf, hl] at h
        have e : (some (b :: bs') : Option (List β)) = some bs := h
        cases e
        rw [List.length_cons, List.length_cons, mapM_some_length f l bs' hl]

variable (H : HIn → Dig)

/-- **An accepting `oldCols` has one pair per position and column.** -/
theorem oldCols_length (tags : Role → MTag) (G : ZK60.B6b.TowerExec.FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) (pos : List ℕ) (cols : List ZK60.B6b.TowerExec.OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags G aRoot hRoot point pos cols = some gens) :
    gens.length = min pos.length cols.length := by
  unfold oldCols at h
  rw [mapM_some_length _ _ _ h, List.length_zip]

/-- **An accepting BAT has accepting draws.** -/
theorem firstBatchW_draws (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (t : Tr) (label : List UInt8)
    (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2)) (allowZero : Bool)
    (b : ZK60.B6b.TowerExec.Batch)
    (h : firstBatchW H nttLog src maskWords nxt t label eps ptarget point ts gens allowZero = some b) :
    ∃ sc tg ps t5, draws H t label ptarget gens allowZero = some (sc, tg, ps, t5) := by
  unfold firstBatchW at h
  rcases hd : draws H t label ptarget gens allowZero with _ | ⟨sc, tg, ps, t5⟩
  · rw [hd] at h
    simp at h
  · exact ⟨sc, tg, ps, t5, rfl⟩

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **`seg3_chain`'s conclusion** at the target `tgt`, the positions' transcript `t4`, the scalar target `pt`, the
pairs `gens` and the transcript after the BAT's draws `t5`: `t5`'s state is the chain's last digest after J's three
segments, and segment 3's entries, read through `toTK`, are the trace of its steps from `t4`. -/
def WinC (P : JSegP) (o : JHd) (tgt : Fp2) (t4 : Tr) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (t5 : Tr) : Prop :=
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
      = (opTrace (liftH G) t4 (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map (keyE (some P.kOpen) off)

/-- **Item 5: the whole first-rung window from the tower verifier's acceptance.** On an accepting `towerVerify` with
the installed first rung `firstBlock … o.src expand` at the output's roots and values, every executable value of the
window exists (the bind's draws, the batched target, `ε`, the fold rounds, the positions, the old-column pairs, the
BAT's draws) and the chain of J's three segments at the batched target is the executable's run (`WinC`), the anchor's
and the context's pre-transcripts being `anchorPre K_open pk` and `new_tagged("b6b-native-tower-plan", K_open)`. -/
theorem win_exec (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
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
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tb : Tr) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr)
      (r : List Fp2 × Fp2 × Tr × List Fp2) (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr),
      drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
        (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)
      ∧ claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G
          (ctxTr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
            (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2)
      ∧ foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r
      ∧ (r.2.2.1.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH G) P.G.a.checks P.G.a.domain = some (pos, t4)
      ∧ oldCols (liftH G) tags P.G o.aRoot o.hRoot r.1 pos o.rung.cols = some gens
      ∧ draws (liftH G) (blockT3 (liftH G) t4 r.2.1 gens) (ascii "b6b-w2-bat-weights") r.2.1 gens P.z
          = some (sc, tg, ps, t5)
      ∧ WinC domain pr R L off W hW hW64 hs hL G P o tgt t4 r.2.1 gens t5 := by
  obtain ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, -, -⟩ :=
    (towerVerify_ok_iff (liftH G) tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t').mp hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  obtain ⟨-, hws⟩ := bind_blk (liftH G) domain pr P o outer houter hwT P.kOpen P.zB trial parent ws hb
  have hpar := bind_parent (liftH G) domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplay (liftH G) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH G) C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk), hfp] at hf'
  obtain ⟨-, tgt, ts, hcb, -, -, -, eps, t2, heps, -, point, ptarget, t3, c', hfr, pos, t4, hpos, hlen, gens, hold,
    hbat⟩ := (firstBlockReplay_eq_some_iff (liftH G) tags P.G P.kOpen nttLog P.z o.src _ ws o.aRoot o.hRoot o.rung
      b2).mp hf'
  obtain ⟨sc, tg, ps, t5, hbt⟩ := firstBatchW_draws (liftH G) nttLog _ _ _ _ _ eps ptarget point ts gens P.z b2 hbat
  have hwB' : P.wB = 1 + 2 * gens.length := by
    rw [oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, hlen, min_self]
    exact hwB
  refine ⟨ws, trial, tgt, ts, eps, t2, (point, ptarget, t3, c'), pos, t4, gens, sc, tg, ps, t5, hws, hcb, heps, hfr,
    hpos, hold, hbt, ?_⟩
  exact seg3_chain domain pr R L off W hW hW64 hs hL G tags P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) (anchorPre_key (liftH G) P.kOpen pk) rfl
    (anchorPre_counter (liftH G) P.kOpen pk) rfl hpA hpC hpF h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws trial hws tgt ts
    hcb eps t2 (h2ok tgt) (h2fit tgt) heps (point, ptarget, t3, c') hfr pos t4 hpos hm2 gens hold P.z sc tg ps t5 hwB'
    hbt (h3ok ptarget gens) (h3fit ptarget gens)

end WinExec

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.WinExec

open ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `mapM_some_length`'s premise is met by a concrete accepting
`mapM` (two entries kept), its conclusion holds there, and a refusing map (`none` on every entry) is not accepting,
so the premise is not trivially true. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := [1, 2].mapM (fun x : ℕ => some x) = some [1, 2]
  honestAccepts _ := [1, 2].length = [1, 2].length
    ∧ [1].mapM (fun _ : ℕ => (none : Option ℕ)) ≠ some [1]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, mapM_some_length (fun x : ℕ => some x) [1, 2] [1, 2] rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.WinExec
