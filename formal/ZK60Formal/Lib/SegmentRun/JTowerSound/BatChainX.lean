/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (5): **the BAT round alive on the
event's chain, with the statement and the draws read off the chain**.

`HalJ.batChain_JA` (= `BatChainJ.batChain_J` on the alignment `hal`) named five links that read the statement `x`.
Here three of them are discharged at the positional claims reader `xOfJP .. (clJC ..)` on J's acceptance:

* **`batChain_JX`**: on J's acceptance `JAccW` of the block output `o.jo` (at J's installed block parameters,
  `hP : Jp.P = jPk .. k`) and an accepting tower verifier (`win_exec`'s premises), the executable's values exist and,
  for every prover log `Pl`, `hF → hUu → hrecv → rdAlive` of the BAT at `a₃ = n1J + n2J + wB` on the event's chain,
  at the statement `xJ = xOfJP .. (clJC ..) (chain.take i0J)` and the draws' vector `bdTh U wT ws`;
  `hcx` by `BindRdJ.hcx_J`, `hx` by `BindRdJ.hx_J`, `hal` by `HalJ.jPk_tower_alS` on `JAccW`'s slot loop.

Premises added beyond `batChain_JA`'s: `JAccW` (J's acceptance, whose accumulator the claims reader returns) and `hP`
(J's block parameters are the installed `jPk .. k`); `hal` and the free statement `x` are gone. No premise carries
the conclusion. Remaining named links: `hF`, `hUu` (the opened columns, `Vx.vxJ_folded_of_auth`), `hrecv` (W2's
claim, `W2GoodB`).

No probability bound. Witness `nonVacuity`: `hcx_J`'s cut arithmetic at `i0J = 10`, `wT = 3`, `n1J = 27` on a
40-entry chain: the head `take 28` cut at `i0J` is the chain's first `10`, its draw run is `[10, 11, 12]`; failure
fixture: a cut at `9` reads `[9, 10, 11]`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.HalJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindRdJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BatChainX

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP FirstBlock)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.HalJ (batChain_JA jPk_tower_alS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (ClaimAlJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF gP)

section ChainX

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
  (labA labH : List UInt8) (hdrLen : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ P.G.a.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows (`a₁ = i0J`, `a₂ = n1J + 1`, key `K_open`, `kr = G.k`, `wT`, `mw = uWords`). -/
local notation "jJI" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1) (some P.kOpen)
  (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn ioOut checkOpening
  Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

/-- The statement read at the bind's window of the event's chain, by the positional claims reader. -/
local notation "xJ" => (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
  (List.take (i0J pr o) (jXC)))

include hU in
/-- **The BAT round is alive on the event's chain with the statement and the draws read off it** (module header):
`batChain_JA` at the positional claims reader, its links `hcx` (`BindRdJ.hcx_J`) and `hx` (`BindRdJ.hx_J`) and its
alignment `hal` (`jPk_tower_alS` on `JAccW`'s slot loop) discharged; for every prover log `Pl` the named links `hF`,
`hUu`, `hrecv` at the statement `xJ` give `rdAlive` of the BAT. -/
theorem batChain_JX (hsw : P.G.a.width = shieldA.width)
    -- J's acceptance of the block output `o.jo`, at J's installed block parameters
    (f : SrcC → FirstBlock FP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hWa : ZK60.J.Blk.JAccW P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (hP : Jp.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    -- the tower verifier's acceptance (`win_exec`'s premises) and the head count
    (C : BlockCfg) (nttLog : ℕ) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr)
    (bytes : List UInt8) (t' : Tr)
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
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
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
      ∧ ∀ (Pl : List (QB L × Dig)),
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          ((jJI).childG Pl (some (xJ, bdTh U P.wT ws))).folded (fun i => (point.getD i Fp2.zero).toK U)
            ((jJI).datB Pl xJ).V j = (gens.getD q gd0).2.1.toK U) →
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          (jJI).uB Pl xJ j = (gens.getD q gd0).2.2.toK U) →
        dotK U (firstW P.G.a wg ts sc eps point) ((jJI).gYP Pl o.rung.w2Root.toList) = tg.toK U →
        rdAlive W ((jJI).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) Pl) (jXC) := by
  have hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2 := by
    obtain ⟨-, -, t4, -, -, -, hsl, -⟩ := hWa
    rw [hP] at hsl
    exact jPk_tower_alS tag ioIn ioOut checkOpening Rp (liftH G) k _ _ _ _ _ rs acc t4 hsl
  obtain ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩, hrest, hgw, hall⟩ :=
    batChain_JA U hU hbij domain pr R L off W hW hW64 hs hL G P o n hn hnQ e B
      (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn ioOut
      checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k hsw acc hal hsrc hrA hrH hkr hnw hrows hmw
      hu2 h64 hfit C nttLog expand outer bytes t' hkO hGg hzB houter hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB h1ok
      h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hl hv
  refine ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩, hrest, hgw, ?_⟩
  intro Pl hF hUu hrecv
  have hok := segOK_J R L pr off W hW hW64 P.key domain hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit
  exact hall Pl _ (ZK60.Lib.SegmentRun.JTowerSound.BindRdJ.hx_J R L off W hW hW64 domain hs hL G pr P o n k hdrLen f
    bga rs acc hWa labA labH hl hok h1ok h1fit) hF hUu hrecv
    (ZK60.Lib.SegmentRun.JTowerSound.BindRdJ.hcx_J R L off W hW hW64 domain hs hL G pr P o n U hbij hn hnQ
      P.G.uWords e P.G.k B (some P.kOpen) _ _ _ _ hl hok h1ok h1fit ws tb hws)

end ChainX

/-! ## Fixtures -/

/-- The fixture's chain: forty entries. -/
def nvX : List ℕ := List.range 40

/-- The component's non-vacuity (gate convention, module header): `hcx_J`'s cut arithmetic at `i0J = 10`, `wT = 3`,
`n1J = 27`: the head `take 28` cut at `i0J` is the chain's first `10`, its draw run is `[10, 11, 12]`; failure
fixture: a cut at `9` reads `[9, 10, 11]`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (10 : ℕ) + 3 ≤ 27 + 1
  honestAccepts _ := (nvX.take 28).take 10 = nvX.take 10 ∧ ((nvX.take 28).drop 10).take 3 = [10, 11, 12]
    ∧ ((nvX.take 28).drop 9).take 3 ≠ [10, 11, 12]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), by dsimp only [nonVacuitySpec]; decide, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatChainX
