/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L41: **the first rung's BAT round
alive at the `absAny` W2 table** (the twins of `BatChainW.batChain_JW` and `FirstVJ.batChain_JV` at
`LaterW2Any.W2GoodA`, one W2 table for the first and the later side).

The tower's first-side chain states its W2 premise as `W2GoodB .. (Vx.Vw2J ..)` (the table cut under the W2-root
label), while the later cover reads `bi.W2Good` at `Vw2A` (the label-free cut). With `bi.W2Good := W2GoodA` for both
sides, the first side needs the same chain at `Vw2A`:

* **`batChain_JWA`**: `batChain_JW` with `hW2 : W2GoodA ..` and the first rung's W2 table argument
  `xW2D .. (Vw2A ..)` (`jfJL`'s reader is unchanged: `gYlog` at `absLbl`, whose stability is uniform in the table);
  the receiver's link from `LaterRecvA.hrecv_goodA` in place of `HrecvJ.hrecv_good`; every other step is the tower's
  (`BatChainX.batChain_JX`, `ColAuthJ.hFU_auth`, `W2HandJ.jAccW_w2` are uniform in the table);
* **`batChain_JVA`**: `batChain_JV` (the verifier part fixed to `FirstVJ.firstVJ`, no named link) at `W2GoodA`.

Premises: exactly those of `batChain_JW` / `batChain_JV`, with `hW2` at `W2GoodA` (the table `Vw2A tags L h64L U ro
dep kv rw2`: role `ro`, depth `dep`, `kv` row variables, `rw2` real rows; `enc`, `eW`, `rowOf`, `colOf` at that
table's types) and the W2 table argument of `jfI` at `Vw2A`. Nothing carries the conclusion. No probability bound.

Witness (`nonVacuity`): the receiver's dot product `dotK` of the zero weights with any message is `0` (the target a
zero-target `BatchGood` batch hands on); failure fixture: at the weight `1` against the message `1` it is `1`, not `0`
(`Goldilocks`, `U = 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstVJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRecvA

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterChainA

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (merkleEncV ColV)
open ZK60.J.Blk (EvFirstAH JOut)
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP FirstBlock Batch LaterTail bindBlock firstBlockReplay_eq_some_iff
  towerVerify_ok_iff OldCol Col LaterGeo authenticate)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.BatChainW
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Circuit (GF gP)

/-! ## 1. `batChain_JW` and `batChain_JV` at `W2GoodA` -/

section ChainA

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
  {μ : Type} (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows, on the block prover's log, J's code positions and geometry, and the W2
message reader at the `absAny` table `Vw2A` (the reader `jfJL`'s; only the table argument differs from
`BatChainW`'s). -/
local notation "jJW" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
  (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn
  ioOut checkOpening Rp tags h64L A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

include hU in
/-- **The BAT round is alive on the event's chain at `W2GoodA`** (module header; twin of `BatChainW.batChain_JW`):
on `JAccW` of the block prover's output at `{ Jp with first := f }` with the installed first rung's ties and W2's
`Good` at the `absAny` table, outside `EvFirstAH` and for a verifier part `V` that asks the opened columns' openings,
the BAT is alive on the event's chain at every log `(A.runLog G).2 ++ Rl`. -/
theorem batChain_JWA (hsw : P.G.a.width = shieldA.width)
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
    (hW2 : W2GoodA tags h64L P.key domain { Jp with first := f } A U ro dep kv rw2 enc eW rowOf colOf G)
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
      (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) rA rH Q hle k hsw f bga rs acc hWa hP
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
    (Vw2A tags L h64L U ro dep kv rw2) hA hWa hW2 bytes hb fp tail trial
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
      = tg.toK U := LaterRecvA.hrecv_goodA U hbij P.G.a hn hnQ _ _ _ _ _ _ _ _ _ _ tags h64L _ _ _ _ _ _ _ _ ro dep
    kv rw2 enc eW rowOf colOf P.G.w2.width A G Rl o.rung.w2Root wg ts sc eps point tg _ rfl rfl rfl hwl hbg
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
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) A V G hX hra hrh hLa hLh Rl _ hR.1 hR.2 point (by rw [hptl, hkrr]) hptc hrowsK posE
    o.rung.cols gens hold' P.G.a.checks hgl hqA hqH (bdTh U P.wT ws')
  exact hall ((A.runLog G).2 ++ Rl) hFU.1 hFU.2 hrecv


include hU in
/-- **The BAT round is alive on the event's chain at `W2GoodA`, no named link** (module header; twin of
`FirstVJ.batChain_JV`): `batChain_JWA` at the expansion `E.expandH (liftH G)` and the verifier part `firstVJ .. C.later
E P.G.a.checks P.G.a.codeLog P.G.h.codeLog`. -/
theorem batChain_JVA (hsw : P.G.a.width = shieldA.width)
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
    (hPm : Jp.P.maskVerify = ZK60.Exec.maskField pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some scJ)
    (hf : f scJ = firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : Jp.tags = tags) (hcf : Jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hW2 : W2GoodA tags h64L P.key domain { Jp with first := f } A U ro dep kv rw2 enc eW rowOf colOf G)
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
      ∧ ∀ (Rl : List (QB L × Dig)),
        ¬ EvFirstAH (merkleEncV (tags .a) L h64L) (merkleEncV (tags .h) L h64L)
          (absDigC (chainEncB P.key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot)
          (firstVJ tags L h64L C.later E P.G.a.checks P.G.a.codeLog P.G.h.codeLog) G →
        rdAlive W ((jJW).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) ((A.runLog G).2 ++ Rl))
          (jXC) := by
  obtain ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, hws,
      ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, hall⟩ :=
    batChain_JWA U hU hbij domain pr R L off W hW hW64 hs hL G P o n hn hnQ e B hdrLen tag ioIn ioOut
      checkOpening Rp tags h64L A ro dep kv rw2 enc eW rowOf colOf rA rH Q hle k hsw f bga rs acc hA hWa hP hsrc hrA
      hrH hkr hnw hrows hmw hu2 h64 hfit hPm hd1 C nttLog (E.expandH (liftH G)) scJ hse hf htg hcf hoA hoH hva hvh
      hkO hGg hzB hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok
      h3fit hl hW2 hra hrh hLa hLh hrowsK
  refine ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, hws,
    ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, ?_⟩
  intro Rl hX
  -- the accepted wire's decode
  obtain ⟨bytes, t', hb, htv⟩ := W2HandJ.jAccW_tv P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C
    P.G P.kOpen nttLog P.z o.src scJ (E.expandH (liftH G)) o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh
    hWa
  obtain ⟨fp, tail, -, -, -, -, -, hd, -, -, -, -⟩ :=
    (towerVerify_ok_iff (liftH G) tags C _ _ o.aRoot o.hRoot o.va o.vh bytes t').mp htv
  have hfp : fp = o.rung := hdec bytes hb fp tail hd
  rw [hfp] at hd
  have hb' : (A.run G).1.2 = some bytes := by rw [hA]; exact hb
  have hd' : decodeTower C.later (E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot) bytes
      = some (o.rung, tail) := by
    rw [hA, hoA, hoH]
    exact hd
  have hq := firstVJ_q tags L h64L C.later E P.G.a.checks P.G hra hrh hLa hLh A G bytes hb' o.rung tail hd' o.aRoot
    o.hRoot point posE gens hold (ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay.jcChIdx_length _ _ _ _ _ _ hpos)
  exact hall Rl _ hq.1 hq.2 hX


end ChainA

/-! ## Fixtures -/

/-- **Witness**: the receiver's claim of the zero weights is `0` on every message (the target of a zero-target batch).
-/
theorem lca_zero (y : ℕ → GF) : dotK (1 : GF) [Fp2.zero] y = 0 := by
  simp [dotK, Fp2.toK_zero]

/-- **Failure fixture**: the weight `1` against the message `1` gives `1`, not `0`. -/
theorem lca_fail : dotK (1 : GF) [Fp2.one] (fun _ => 1) ≠ 0 := by
  simp [dotK, Fp2.toK_one]

/-- The component's non-vacuity (gate convention): `lca_zero` and `lca_fail`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ y : ℕ → GF, dotK (1 : GF) [Fp2.zero] y = 0
  honestAccepts _ := dotK (1 : GF) [Fp2.one] (fun _ => 1) ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lca_zero, lca_fail⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterChainA
