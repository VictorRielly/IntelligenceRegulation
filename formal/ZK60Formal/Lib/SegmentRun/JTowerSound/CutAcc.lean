/-
D102 step 7, lane J7 tower soundness, record item 6, chain part (b') (session 17): **the BAT cut on acceptance.**

`CutJ.tRem_a3` parses the chain at `a₃ = n1J + n2J + 1 + 2·c` when the pair list segment 3 reads off the chain has
`c` entries (`hc`). On an accepting tower verifier (`win_exec`'s premises) that count is the decoded rung's column
count, so `a₃ = n1J + n2J + wB` with no new premise:

* `tau3_eq`: segment 3's read (the chain of segment 1 and segment 2 at the target read off segment 1's chain, cut at
  `n1J + n2J`) IS the chain at the executable's target (`tgtJ_seg1`, `chainFrom_append`, `len_seg1`, `len_seg2`);
* **`gensJ_acc`**: on acceptance, `gensJ` at that read has one pair per old column (`readers_seg2`, `oldCols_length`,
  and the positions' count of `firstBlockReplay_eq_some_iff`);
* **`tRem_a3_acc`**: `tRem_a3` at `c := |cols|`, the cut written `n1J + n2J + wB` (`hwB`).

No probability bound. Witness `nonVacuity`: `oldCols_length`'s arithmetic at a concrete pair list (`min 2 2 = 2`)
and the cut identity `1 + 2·c = wB` at `c = 2`, `wB = 5`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds firstOpeningProfile oldCols drawFields
  claimBatch blockT3 draws BlockCfg firstBlock firstBlockReplay firstBatchW towerVerify bindBlock context decodeTower
  FirstRungP Role Shp WTerm firstBlockReplay_eq_some_iff towerVerify_ok_iff)

section CutAcc

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **Segment 3's read is the chain at the executable's target**: the chain of segment 1 and segment 2 at the target
read off segment 1's chain, cut at `n1J + n2J`, is the chain of segment 1 then segment 2 at the target `claimBatch`
computes from the bind's draws. -/
theorem tau3_eq (P : JSegP) (o : JHd)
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
    (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts))
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o tgt)), NIt.Fits R L (.std (some P.kOpen) it)) :
    ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o ++
      seg2 R L P o (tgtJ R L pr P o (((nestEncB R P.key domain hs L hL).chainFrom G []
        ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take (n1J pr P o)))).flatMap
          (stepsK R L off W hW hW64).items)).take (n1J pr P o + n2J P o)
      = (nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items) := by
  have hk : i0J pr o + P.wT ≤ n1J pr P o := by
    unfold n1J
    omega
  rw [tgtJ_seg1 R L off W hW hW64 domain hs hL G pr P o h1ok h1fit (n1J pr P o) hk ws tb hws tgt ts hcb,
    List.flatMap_append, ChainEnc.chainFrom_append]
  refine List.take_of_length_le ?_
  rw [ChainEnc.chainFrom_length, ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add,
    len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo,
    len_seg2 R L off W hW hW64 P o tgt h2ok h2fit]

/-- **On acceptance, segment 3 reads one pair per old column**: at `win_exec`'s premises, `gensJ` at segment 3's read
(`tau3_eq`'s left side) has `|cols|` entries. -/
theorem gensJ_acc (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks)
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
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    (gensJ R L pr P o (((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o ++
      seg2 R L P o (tgtJ R L pr P o (((nestEncB R P.key domain hs L hL).chainFrom G []
        ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take (n1J pr P o)))).flatMap
          (stepsK R L off W hW hW64).items)).take (n1J pr P o + n2J P o))).length = o.rung.cols.length := by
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
    -⟩ := (firstBlockReplay_eq_some_iff (liftH G) tags P.G P.kOpen nttLog P.z o.src _ ws o.aRoot o.hRoot o.rung
      b2).mp hf'
  have hrd := readers_seg2 pr R L domain off W hW hW64 hs hL G tags P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) (anchorPre_key (liftH G) P.kOpen pk) rfl
    (anchorPre_counter (liftH G) P.kOpen pk) rfl hpA hpC hpF h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws trial hws tgt ts
    hcb eps t2 (h2ok tgt) (h2fit tgt) heps (point, ptarget, t3, c') hfr pos t4 hpos hm2 gens hold
  rw [tau3_eq domain pr R L off W hW hW64 hs hL G P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws trial hws tgt ts hcb
    (h2ok tgt) (h2fit tgt), hrd.2.2.2.2, oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens
    hold, hlen, min_self]

/-- **The step parse at the BAT cut on acceptance**: `tRem_a3` at `c := |cols|`, the cut written `n1J + n2J + wB`,
with `a₃ ≤ |chain|`. -/
theorem tRem_a3_acc (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length) (n : ℕ)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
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
    tRem W ((cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (n1J pr P o + n2J P o + P.wB)) = some 0
    ∧ n1J pr P o + n2J P o + P.wB ≤ (cChain (nestEncB R P.key domain hs L hL) (toTK R L off)
      (stepsK R L off W hW hW64) G (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).length := by
  have hc := gensJ_acc domain pr R L off W hW hW64 hs hL G tags P o C nttLog expand outer bytes t' hkO hGg hzB houter
    hwT pk hpk hsq hpA hpC hpF hdec hm2 h1ok h1fit hrA hrC hrF hcnt hctx hgeo h2ok h2fit hv
  have h := tRem_a3 R L off P.key domain hs hL W hW hW64 pr G P o n o.rung.cols.length hl hok h1ok h1fit hrA hrC hrF
    hcnt hctx hgeo h2ok h2fit h3ok h3fit hc
  rw [← hwB] at h
  exact h

end CutAcc

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.CutAcc

/-- The component's non-vacuity (gate convention): the arithmetic of `gensJ_acc`'s last step at a concrete count (two
positions, two columns: `min 2 2 = 2` pairs) and of `tRem_a3_acc`'s cut (`1 + 2·2 = 5 = wB`), and a refusing case
(`min 1 2 ≠ 2`: fewer positions than columns would not give one pair per column). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([1, 2] : List ℕ).length = ([3, 4] : List ℕ).length
  honestAccepts _ := min ([1, 2] : List ℕ).length ([3, 4] : List ℕ).length = ([3, 4] : List ℕ).length
    ∧ (1 + 2 * 2 : ℕ) = 5 ∧ min ([1] : List ℕ).length ([3, 4] : List ℕ).length ≠ ([3, 4] : List ℕ).length

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, ⟨rfl, rfl, by decide⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.CutAcc
