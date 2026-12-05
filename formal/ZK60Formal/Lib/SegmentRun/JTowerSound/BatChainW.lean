/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (6): **the BAT round alive on the
event's chain with no named link left**.

`BatChainX.batChain_JX` took the tower verifier's acceptance (`hv`, `houter`) and, for every prover log, the named
links `hF`, `hUu` (the opened columns) and `hrecv` (W2's claim). Here all of them are discharged on J's acceptance:

* `hv`, `houter` by `W2HandJ.jAccW_tv` / `t5_vSJ` (the outer transcript is the one after `M`);
* `hrecv` by `W2HandJ.jAccW_w2` (`W2GoodB` at the installed first rung's batch and rung's W2 root) and
  `HrecvJ.hrecv_good`, the batch identified with `batChain_JX`'s values by determinism (`replay_vals`);
* `hF`, `hUu` by `ColAuthJ.hFU_auth` on the block prover's log `(A.runLog G).2 ++ Rl`, outside `EvFirstAH` (the side
  event, `B6bFirstAH.firstAH_code_extract_fail`), with the statement's roots `aRJ`/`hRJ` from the positional reader
  (`xJ_roots`, `PosRd.posRoot_A`/`posRoot_H` on J's reading of the chain).

**`batChain_JW`**: on `JAccW` of the block prover's output `A.run G = o.jo` at `{ Jp with first := f }`, the
executable's values exist and, for every log suffix `Rl` and verifier part `V` whose queries contain the opened columns'
openings (`hqA`, `hqH`, named links on `V`), outside `EvFirstAH` the BAT is alive on the event's chain.

Premises added beyond `batChain_JX`'s (none carries the conclusion): `hPm`, `hd1` (J's `M` field and slot degrees),
the ties of `jAccW_tv` (`hse`, `hf`, `htg`, `hcf`, `hrA`, `hrH`, `hva`, `hvh`), `hA` (the block prover's output),
`hW2` (W2's `Good`, whose failure is the later rungs' event), J's code shapes (`hra`, `hrh`, `hLa`, `hLh`,
`hrowsK`); `hdec` reads the output's own bytes (`o.jo.1.2 = some bytes →`). Removed: `hv`, `houter`, `outer`,
`bytes`, `t'`.

No probability bound. Witness `nonVacuity`: `pos_length`'s count `min n (4 · m)` at `n = 3`, `m = 1` squeeze is `3`;
failure fixture: at `m = 0` squeezes it is `0`, not `3`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.W2HandJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterIncl

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BatChainW

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (merkleEncV)
open ZK60.J.Blk (EvFirstAH)
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP FirstBlock Batch LaterTail bindBlock firstBlockReplay_eq_some_iff
  towerVerify_ok_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Circuit (GF gP)

/-! ## 1. The replay's batch at `batChain_JX`'s values -/

section Vals

variable (H : HIn → Dig) (tags : Role → MTag)

/-- **The accepting replay's batch at given accepting values** (determinism): the replay that accepts on the same
draws `ws`, whose claim batch, `ε`, fold rounds, positions, old columns, BAT draws and generator weights are the given
accepting ones, hands on `firstW` of those values with the draws' target, on the W2 geometry. -/
theorem replay_vals (Gf : ZK60.B6b.TowerExec.FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (aR hR : Dig) (p : FirstRungP) (b2 : Batch)
    (hr : firstBlockReplay H tags Gf kOpen nttLog z src parent ws aR hR p = some b2)
    (tgt : Fp2) (ts : List WTerm) (hcb : claimBatch Gf.k Gf.a.width z [(0, src.a), (Gf.a.rows, src.h)] ws
      = some (tgt, ts))
    (eps : Fp2) (t2 : Tr) (heps : (firstStartT H Gf (firstT0 H kOpen Gf parent) aR hR tgt p.fold.maskSum).challengeFp2 H
      = (eps, t2))
    (point : List Fp2) (ptarget : Fp2) (t3 : Tr) (c' : List Fp2)
    (hfr : foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t2 [] = some (point, ptarget, t3, c'))
    (posE : List ℕ) (t4 : Tr)
    (hpos : (t3.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H Gf.a.checks
      Gf.a.domain = some (posE, t4))
    (gens : List (ℕ × Fp2 × Fp2)) (hold : oldCols H tags Gf aR hR point posE p.cols = some gens)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr)
    (hdr : draws H (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens z = some (sc, tg, ps, t5))
    (wg : List Fp2) (hgw : generatorWeights nttLog Gf.a Gf.uWords Gf.w2 ps = some wg) :
    b2 = ⟨Gf.w2.rows, Gf.w2.width, firstW Gf.a wg ts sc eps point, tg, t5, z⟩
      ∧ p.fold.rounds.length = Gf.k ∧ 0 < Gf.a.checks ∧ posE.length = p.cols.length := by
  obtain ⟨-, tgt', ts', hcb', hkr, ⟨hc0, -, -⟩, -, eps', t2', heps', -, point', ptarget', t3', c'', hfr', pos', t4',
    hpos', hlen, gens', hold', hbat⟩ := (firstBlockReplay_eq_some_iff H tags Gf kOpen nttLog z src parent ws aR hR p
      b2).mp hr
  have e1 := hcb'.symm.trans hcb
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := heps'.symm.trans heps
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := hfr'.symm.trans hfr
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
  have e4 := hpos'.symm.trans hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have e5 := hold'.symm.trans hold
  simp only [Option.some.injEq] at e5
  subst e5
  obtain ⟨sc', tg', ps', t5', w, hdr', hgw', hb⟩ := firstBatchW_eq H nttLog _ _ _ _ _ eps' ptarget' point' ts' gens' z
    b2 hbat
  have e6 := hdr'.symm.trans hdr
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e6
  have e7 := hgw'.symm.trans hgw
  simp only [Option.some.injEq] at e7
  subst e7
  exact ⟨hb, hkr, hc0, hlen⟩

end Vals

/-! ## 2. The positions' and the fold point's shapes -/

section Shapes

variable (H : HIn → Dig)

/-- **The accepting positions number `n`** (given `n ≤ 4 · idxCnt n n`). -/
theorem pos_length (t : Tr) (n bound : ℕ) (pos : List ℕ) (t' : Tr) (hn : 0 < n) (hnQ : n ≤ idxCnt n n * 4)
    (h : t.challengeIndices H n bound = some (pos, t')) : pos.length = n := by
  rw [challengeIndices_idxOf H t n bound pos t' hn h, Link.idxOf_length, Link.sqDs_length]
  omega

/-- **The accepting fold rounds' point** has one canonical coordinate per round. -/
theorem fold_point (ms : List (Fp2 × Fp2)) (tgt : Fp2) (t : Tr) (point : List Fp2) (ptarget : Fp2) (t' : Tr)
    (c' : List Fp2) (h : foldRounds H ms [] tgt t [] = some (point, ptarget, t', c')) :
    point.length = ms.length ∧ ∀ y ∈ point, y.Canon := by
  have hd := foldRounds_digs H ms [] tgt t []
  rw [h, Option.map_some] at hd
  have hp := foldRd_point ms (foldDigs H ms t) [] point tgt ptarget hd.symm
  rw [List.nil_append] at hp
  subst hp
  refine ⟨?_, ?_⟩
  · rw [List.length_map, List.length_take, foldDigs_length H ms t, min_self]
  · intro y hy
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
    exact canon_challengeFp2Of d

end Shapes

/-! ## 3. The statement's roots on the event's chain -/

section Roots

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd) (n : ℕ)

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

/-- **The positional reader returns the block output's roots** at the bind's window of the event's chain. -/
theorem xJ_roots (hdrLen : ℕ) (hlen : o.jo.1.1.length = hdrLen)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) (cl : List (TItem × Dig) → Acc) :
    aRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl ((jXC).take (i0J pr o))) = some o.jo.2.aRoot
      ∧ hRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl ((jXC).take (i0J pr o))) = some o.jo.2.hRoot := by
  obtain ⟨r, hr⟩ := heads_seg1 R L off P.key domain hs hL W hW hW64 pr G P o n hl hok
  have hp := rdJ_cChain_take R L off P.key domain hs hL pr G W hW hW64 o.jo (bindAb o ++ [.sq P.wT]) r h1ok h1fit
    (i0J pr o) (by unfold i0J; omega)
  rw [← hr] at hp
  have ha := posRoot_A pr P.key domain off G o.jo _ hp
  have hh := posRoot_H pr P.key domain off G o.jo _ hp
  rw [hlen] at ha hh
  exact ⟨ha, hh⟩

end Roots

/-! ## 4. `batChain_JX` with no named link -/

section ChainW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC : Type} {Jp : ZK60.J.Blk.JParams SrcC FirstRungP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ) (hdrLen : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) (A : OC (QB L) Dig ZK60.J.Blk.JOut)
  {μ ι Rw : Type} [Fintype ι] (enc : (μ → K) →ₗ[K] (ι → K)) (eW : ℕ) (rowOf : ℕ → Rw) (colOf : ℕ → μ)
  (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows, on the block prover's log, J's code positions and geometry, and the W2
message reader of the W2 table `xW2J`. -/
local notation "jJW" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
  (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn
  ioOut checkOpening Rp tags h64L A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (xW2J tags L h64L rd pos depth)) rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

/-- The statement read at the bind's window of the event's chain, by the positional claims reader. -/
local notation "xJ" => (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
  (List.take (i0J pr o) (jXC)))

include hU in
/-- **The BAT round is alive on the event's chain, no named link left** (module header): on `JAccW` of the block
prover's output at `{ Jp with first := f }` with the installed first rung's ties, outside `EvFirstAH` and for a
verifier part `V` that asks the opened columns' openings, the BAT is alive on the event's chain at every log
`(A.runLog G).2 ++ Rl`. -/
theorem batChain_JW (hsw : P.G.a.width = shieldA.width)
    (f : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : A.run G = o.jo)
    (hWa : ZK60.J.Blk.JAccW P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (hP : Jp.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    -- J's `M` field and slot degrees
    (hPm : Jp.P.maskVerify = ZK60.Exec.maskField pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
    -- the installed first rung's ties
    (C : BlockCfg) (nttLog : ℕ) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (scJ : SrcC)
    (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some scJ)
    (hf : f scJ = firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) (htg : Jp.tags = tags)
    (hcf : Jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes
      = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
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
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    -- W2's `Good` (its failure is the later rungs' event) and J's code shapes
    (hW2 : W2GoodB P.key domain { Jp with first := f } A U enc eW rowOf colOf
      (Vw2J tags L h64L (ascii "b6b-bind-w2-before-old-positions") rd pos depth) G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 8 * P.G.a.lanes ≤ L) (hLh : 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k) :
    ∃ (ws : List Fp2) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (point : List Fp2) (ptarget : Fp2) (posE : List ℕ)
      (gens : List (ℕ × Fp2 × Fp2)) (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (wg : List Fp2),
      claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (∃ tb, drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
      ∧ (∃ t2, (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G
          (ctxTr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
            (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2)
        ∧ ∃ t3 c', foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
        ∧ ∃ t4, (t3.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH G) P.G.a.checks P.G.a.domain = some (posE, t4)
        ∧ oldCols (liftH G) tags P.G o.aRoot o.hRoot point posE o.rung.cols = some gens
        ∧ ∃ t5, draws (liftH G) (blockT3 (liftH G) t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z
          = some (sc, tg, ps, t5))
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg
      ∧ ∀ (Rl : List (QB L × Dig)) {β : Type} (V : ZK60.J.Blk.JOut → OC (QB L) Dig β),
        (∀ y ∈ List.zip posE o.rung.cols, ∀ hc : 8 * y.2.a.words.length ≤ L,
          ∀ v ∈ (merkleEncV (tags .a) L h64L).openQs G y.1 ⟨⟨y.2.a.words, hc⟩, y.2.a.salt, y.2.a.path⟩,
            v ∈ OC.queries G (A.bind V)) →
        (∀ y ∈ List.zip posE o.rung.cols, ∀ hc : 8 * y.2.h.words.length ≤ L,
          ∀ v ∈ (merkleEncV (tags .h) L h64L).openQs G y.1 ⟨⟨y.2.h.words, hc⟩, y.2.h.salt, y.2.h.path⟩,
            v ∈ OC.queries G (A.bind V)) →
        ¬ EvFirstAH (merkleEncV (tags .a) L h64L) (merkleEncV (tags .h) L h64L)
          (absDigC (chainEncB P.key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G →
        rdAlive W ((jJW).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) ((A.runLog G).2 ++ Rl))
          (jXC) := by
  have hlen0 : o.jo.1.1.length = hdrLen := hWa.1.1
  obtain ⟨bytes, t', hb, htv⟩ := W2HandJ.jAccW_tv P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C
    P.G P.kOpen nttLog P.z o.src scJ expand o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh hWa
  obtain ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩,
      ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, hall⟩ :=
    BatChainX.batChain_JX U hU hbij domain pr R L off W hW hW64 hs hL G P o n hn hnQ e B labA labH hdrLen tag ioIn
      ioOut checkOpening Rp tags h64L A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
      P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
      (xW2D enc eW rowOf colOf P.G.w2.width (xW2J tags L h64L rd pos depth)) rA rH Q hle k hsw f bga rs acc hWa hP
      hsrc hrA hrH hkr hnw hrows hmw hu2 h64 hfit C nttLog expand _ bytes t' hkO hGg hzB rfl hwT pk hpk hsq hpA hpC
      hpF (hdec bytes hb) hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hl htv
  refine ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩,
    ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, ?_⟩
  intro Rl β V hqA hqH hX
  -- the tower verifier's batch, identified with `batChain_JX`'s values
  obtain ⟨fp, tail, trial, parent, ws', b2, terminal, hd, hbd, hrp, -, -⟩ :=
    (towerVerify_ok_iff (liftH G) tags C _ _ o.aRoot o.hRoot o.va o.vh bytes t').mp htv
  have hfp : fp = o.rung := hdec bytes hb fp tail hd
  have hbg := W2HandJ.jAccW_w2 P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C P.G P.kOpen nttLog
    P.z o.src scJ expand o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh A U enc eW rowOf colOf
    (Vw2J tags L h64L (ascii "b6b-bind-w2-before-old-positions") rd pos depth) hA hWa hW2 bytes hb fp tail trial
    parent ws' b2 hd hbd hrp
  have hrp' : firstBlockReplay (liftH G) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH G) C.kOpen C.later parent) ws' o.aRoot o.hRoot fp = some b2 := hrp
  rw [hkO, hzB] at hbd
  obtain ⟨-, hws'⟩ := bind_blk (liftH G) domain pr P o _ rfl hwT P.kOpen P.zB trial parent ws' hbd
  have ews : ws' = ws := by
    have e0 := hws'.symm.trans hws
    simp only [Option.some.injEq, Prod.mk.injEq] at e0
    exact e0.1
  subst ews
  have hpar := bind_parent (liftH G) domain pr P o _ rfl hwT pk hpk P.zB trial parent ws' hbd hsq
  rw [hkO, hGg, hpar, context_ctx (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk), hfp] at hrp'
  obtain ⟨hb2, hkrr, hc0, hlenc⟩ := replay_vals (liftH G) tags P.G P.kOpen nttLog P.z o.src _ ws' o.aRoot o.hRoot
    o.rung b2 hrp' tgt ts hcb eps t2 heps point ptarget t3 c' hfr posE t4 hpos gens hold sc tg ps t5 hdr wg hgw
  rw [hfp] at hbg
  subst hb2
  -- the shapes
  obtain ⟨hptl, hptc⟩ := fold_point (liftH G) o.rung.fold.rounds _ t2 point ptarget t3 c' hfr
  have hposL := pos_length (liftH G) _ P.G.a.checks P.G.a.domain posE t4 hc0 hnQ hpos
  have hgl : gens.length = P.G.a.checks := by
    rw [oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point posE o.rung.cols gens hold, hlenc, min_self, ← hlenc,
      hposL]
  have hpc : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon := by
    rw [(LaterExec.draws_digs (liftH G) _ _ ptarget gens P.z sc tg ps t5 hdr).2]
    exact LaterIncl.pairsOfDs_canon _ _
  have hwl := (LaterIncl.firstW_shp U nttLog P.G.a P.G.uWords P.G.w2 ps wg hgw hpc ts sc eps point
    (by rw [hptl, hkrr]; exact hfit)).1
  -- the receiver's link
  have hrecv : dotK U (firstW P.G.a wg ts sc eps point) ((jJW).gYP ((A.runLog G).2 ++ Rl) o.rung.w2Root.toList)
      = tg.toK U := HrecvJ.hrecv_good U hbij P.G.a hn hnQ _ _ _ _ _ _ _ _ _ _ tags h64L _ _ _ _ _ _ _ _ enc eW rowOf colOf
    P.G.w2.width rd pos depth A G Rl o.rung.w2Root wg ts sc eps point tg _ rfl rfl rfl hwl hbg
  -- the column links
  have hR := xJ_roots R L off W hW hW64 domain hs hL G pr P o n hdrLen hlen0 hl
    (segOK_J R L pr off W hW hW64 P.key domain hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit) h1ok
    h1fit (clJC (L := L) pr P.key domain off hdrLen)
  rw [← hA] at hR
  have hold' : oldCols (liftH G) tags P.G (A.run G).2.aRoot (A.run G).2.hRoot point posE o.rung.cols = some gens := by
    rw [hA, hoA, hoH]
    exact hold
  have hFU := ColAuthJ.hFU_auth U hU hbij P.G hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
    (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tags h64L
    P.key domain hs hL (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (xW2D enc eW rowOf colOf P.G.w2.width (xW2J tags L h64L rd pos depth)) A V G hX hra hrh hLa hLh Rl _ hR.1 hR.2 point (by rw [hptl, hkrr]) hptc hrowsK posE
    o.rung.cols gens hold' P.G.a.checks hgl hqA hqH (bdTh U P.wT ws')
  exact hall ((A.runLog G).2 ++ Rl) hFU.1 hFU.2 hrecv

end ChainW

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): `pos_length`'s count `min n (4 · m)` (`idxOf_length`
at `m` squeezes) at `n = 3` and `m = 1` is `3`; failure fixture: at `m = 0` squeezes it is `0`, not `3`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (3 : ℕ) ≤ 1 * 4
  honestAccepts _ := min (3 : ℕ) (4 * 1) = 3 ∧ min (3 : ℕ) (4 * 0) ≠ 3

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by dsimp only [nonVacuitySpec]; decide, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatChainW
