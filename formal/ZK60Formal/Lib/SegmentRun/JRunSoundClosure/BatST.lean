/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 6:
**the first rung's BAT member on `c_T` alive at S's objects** (the twin of `BatZT.batTow_JGZ`, hence of
`BatTwG.batTow_JG`, with the bind window's heads at a whole-step parse `Z`, ruling J7-24 (a)).

`batTow_JGZ` is stated at v1's objects (`jPk`, `maskField`, `firstBlock`, the two-query extractor, `W2GoodA`, the side
event `EvFirstAH` with the verifier part `firstVJ`). Here every one is S's:

* block parameters `hP : Jp.P = jPkR lrV2 ..` (the claims' alignment from `BatSP.jPkR_tower_alS`; the source map
  `hsrc` and the claim count `hnw` at `Jp.P`'s own balance claim and claims list);
* the mask check `maskFieldR lrV2` (`hPm`), the first rung `firstBlockR lrV2` (`hf`), its replay
  `firstBlockReplayR lrV2` and column loop `oldColsR lrV2` (`BatRA.jAccWG_tvR`, `win_execFR`, `replay_valsR`,
  `oldColsR_length`, `BatSV.hgp_of_oldColsR`);
* the salted W2 goodness `SBLw.W2GoodAS` and table `CenSrcSJ.Vw2AS` (`SBBg.jAccWG_w2AS`, `BatSC.hrecv_goodAS`);
* the column extractor `BatRX.cxSR` (the first rung `BatSC.jfIG (cxSR ..)`; `BatSC.hFU_authS`, `hTt_JG`,
  `BatSB.batAlive_CtG`);
* the side event `BatRE.EvFirstAHS` with the salted verifier part `BatSV.firstVJS` (`firstVJS_q`); its bound is
  `BatRE.evFirstAHS_bound`, v1's constant.

Also here: **`TowVR`** (`BatTwJ.TowV` at `oldColsR lr`: the executable values the tower window's heads carry),
`oldColsR_length`, **`replay_valsR`** (`BatChainW.replay_vals` at `firstBlockReplayR lr`, every leaf rule).

The first rung `jfIG` reads the coefficient tables of `jPk`, which ARE those of `jPkR lrV2` (`BatSC.jfJLG_lsc`; the
claims list reads only the balance claim). No premise carries a conclusion; no probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the shared
rule and has the header's operations; failure control: the unit-step form does not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatST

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
open ZK60.Lib.SegmentRun.JTowerSound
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
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps towT_forest towT_split towCut len_s2
  len_towPre hcx_forest roots_forest)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatAlCt (batAlive_Ct)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ TowV TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatAccG (jAccWG_tv towerVerifyG_first)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (jAccWG_w2 win_execFG hx_forestG)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (roots_forestZ hx_forestGZ hcx_forestZ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR maskFieldR firstBlockR firstBlockReplayR oldColsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRA (jAccWG_tvR win_execFR firstBlockReplayR_eq_some_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBg (jAccWG_w2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS firstVJS_q hgp_of_oldColsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG hTt_JG hFU_authS hrecv_goodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSB (batAlive_CtG)

/-! ## 1. The leaf-rule replay's values and the tower window's executable values -/

section Vals

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **An accepting leaf-rule column loop has one pair per position and column** (twin of `oldCols_length`). -/
theorem oldColsR_length (Gf : ZK60.B6b.TowerExec.FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ)
    (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2)) (h : oldColsR lr H tags Gf aRoot hRoot point pos cols = some gens) :
    gens.length = min pos.length cols.length := by
  unfold oldColsR at h
  rw [mapM_some_length _ _ _ h, List.length_zip]

/-- **The accepting leaf-rule replay's batch at given accepting values** (twin of `BatChainW.replay_vals`). -/
theorem replay_valsR (Gf : ZK60.B6b.TowerExec.FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (aR hR : Dig) (p : FirstRungP) (b2 : Batch)
    (hr : firstBlockReplayR lr H tags Gf kOpen nttLog z src parent ws aR hR p = some b2)
    (tgt : Fp2) (ts : List WTerm) (hcb : claimBatch Gf.k Gf.a.width z [(0, src.a), (Gf.a.rows, src.h)] ws
      = some (tgt, ts))
    (eps : Fp2) (t2 : Tr) (heps : (firstStartT H Gf (firstT0 H kOpen Gf parent) aR hR tgt p.fold.maskSum).challengeFp2 H
      = (eps, t2))
    (point : List Fp2) (ptarget : Fp2) (t3 : Tr) (c' : List Fp2)
    (hfr : foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t2 [] = some (point, ptarget, t3, c'))
    (posE : List ℕ) (t4 : Tr)
    (hpos : (t3.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H Gf.a.checks
      Gf.a.domain = some (posE, t4))
    (gens : List (ℕ × Fp2 × Fp2)) (hold : oldColsR lr H tags Gf aR hR point posE p.cols = some gens)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr)
    (hdr : draws H (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens z = some (sc, tg, ps, t5))
    (wg : List Fp2) (hgw : generatorWeights nttLog Gf.a Gf.uWords Gf.w2 ps = some wg) :
    b2 = ⟨Gf.w2.rows, Gf.w2.width, firstW Gf.a wg ts sc eps point, tg, t5, z⟩
      ∧ p.fold.rounds.length = Gf.k ∧ 0 < Gf.a.checks ∧ posE.length = p.cols.length := by
  obtain ⟨-, tgt', ts', hcb', hkr, ⟨hc0, -, -⟩, -, eps', t2', heps', -, point', ptarget', t3', c'', hfr', pos', t4',
    hpos', hlen, gens', hold', hbat⟩ := (firstBlockReplayR_eq_some_iff lr H tags Gf kOpen nttLog z src parent ws aR hR p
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
  obtain ⟨sc', tg', ps', t5', w, hdr', hgw', hb⟩ := ZK60.Lib.SegmentRun.JTower.firstBatchW_eq H nttLog _ _ _ _ _ eps'
    ptarget' point' ts' gens' z b2 hbat
  have e6 := hdr'.symm.trans hdr
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e6
  have e7 := hgw'.symm.trans hgw
  simp only [Option.some.injEq] at e7
  subst e7
  exact ⟨hb, hkr, hc0, hlen⟩

end Vals

section Hd

variable (lr : LeafRule) (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp) (tags : Role → MTag) (P : JSegP) (o : JHd) (pk : Dig)

/-- **The executable values the tower window's heads carry, at a leaf rule** (twin of `BatTwJ.TowV` at
`oldColsR lr`). -/
def TowVR (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Prop :=
  ∃ (ws : List Fp2) (tb : Tr) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2) (t3 : Tr) (c' : List Fp2)
    (pos : List ℕ) (t4 : Tr),
    drawFields H (runOps H (Tr.newKeyed H domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)
    ∧ claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
    ∧ (firstStartT H P.G (firstT0 H P.kOpen P.G (cxJ H domain pr P o pk)) o.aRoot o.hRoot tgt
        o.rung.fold.maskSum).challengeFp2 H = (eps, t2)
    ∧ foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some (point, pt, t3, c')
    ∧ (t3.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
        H P.G.a.checks P.G.a.domain = some (pos, t4)
    ∧ oldColsR lr H tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens

end Hd

/-! ## 2. The BAT member on `c_T` alive at S's objects -/

section Chain

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC : Type} {Jp : ZK60.J.Blk.JParams SrcC FirstRungP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig) (P : JSegP) (o : JHd)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ) (hdrLen : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) (A : OC (QB L) Dig ZK60.J.Blk.JOut)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ) (a₂ : ℕ)
variable (cB cT : ι) (hB hT : List (ItF R Ks L))

/-- J's first-rung instance at the bind window `a₁ = i0J` (any `a₂`; the `c_T` member reads only `aT`, `a₃`). -/
local notation "jJW" => jfIG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂
  (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn
  ioOut checkOpening Rp A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) rA rH Q hle k

/-- The bind window's forest reading. -/
local notation "τB" => (((forestJ R Ks L st hinj hst).toEnc cB).chainFrom G [] (hB.flatMap (stepsF R Ks L off W hW
  hW64).items)).map (toTE (toTFK R Ks L off))

/-- The `c_T` window's forest reading. -/
local notation "τT" => (((forestJ R Ks L st hinj hst).toEnc cT).chainFrom G [] (hT.flatMap (stepsF R Ks L off W hW
  hW64).items)).map (toTE (toTFK R Ks L off))

include hU in
/-- **THE FIRST RUNG'S BAT MEMBER ON `c_T` IS ALIVE ON A GENERIC ACCEPTANCE** (module header; the twin of
`BatTwJ.batTow_J` at every `LC`; the bind window's heads at any whole-step parse `Z`). -/
theorem batTow_JGS (LC : (HIn → Dig) → LaterCh) (hsw : P.G.a.width = shieldA.width)
    (f : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : A.run G = o.jo)
    (hWa : JAccWG LC P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (hP : Jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h Jp.P.logupSumClaim = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims Jp.P acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    (hPm : Jp.P.maskVerify = maskFieldR lrV2 pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some scJ)
    (hf : f scJ = firstBlockR lrV2 (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : Jp.tags = tags) (hcf : Jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (hW2 : W2GoodAS tags h64L P.key domain { Jp with first := f } A U ro dep kv rw2 nw hrw enc eW rowOf colOf G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k)
    -- the bind window's heads at the block root
    (hrootB : st cB = (P.key, ⟨startMsg domain, hL⟩)) (rB : List (NItB R L)) (Z : List Link.Stp) (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (hFvB : hB.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    -- the `c_T` window's heads at the tower root
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hrootT : st cT = (some P.kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hTow : ∀ tgt pt gens, TowVR lrV2 (liftH G) domain pr tags P o pk tgt pt gens →
      TowHd (liftH G) domain pr P o pk R Ks off W hT tgt pt gens)
    -- the `c_T` member's window and log
    {δ : Type} (Ac : OC (QB L) Dig δ) (iP iA f' : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (haT : aT = 10)
    (ha₃ : a₃ = 9 + n2J P o + P.wB) :
    ∀ (Rl : List (QB L × Dig)),
      ¬ EvFirstAHS tags L h64L (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes hLa hLh A
        (fun o => o.2.aRoot) (fun o => o.2.hRoot)
        (firstVJS tags L h64L C.later E P.G.a.checks P.G.a.lanes P.G.h.lanes hLa hLh P.G.a.codeLog P.G.h.codeLog) G →
      ∀ m, ctMsg lbl ((τT).take aT) = some m →
      stM (jJW) R Ks off st hinj hst Ac iP iA f' lbl ((A.runLog G).2 ++ Rl) m = (jJW).childX (τB) →
      (jJW).datB (cutL Ac lbl ((A.runLog G).2 ++ Rl) m) ((jJW).xOf₁ ((τB).take (jJW).a₁))
        = (jJW).datB ((A.runLog G).2 ++ Rl) ((jJW).xOf₁ ((τB).take (jJW).a₁)) →
      (jJW).uB (cutL Ac lbl ((A.runLog G).2 ++ Rl) m) ((jJW).xOf₁ ((τB).take (jJW).a₁))
        = (jJW).uB ((A.runLog G).2 ++ Rl) ((jJW).xOf₁ ((τB).take (jJW).a₁)) →
      rdAlive W (batCt (jJW) R Ks off st hinj hst Ac iP iA f' lbl aT a₃ (jfBatLab (some P.kOpen))
        ((A.runLog G).2 ++ Rl)) (τT) := by
  subst haT ha₃
  intro Rl hX m hm hrun hdc huc
  have hlen0 : o.jo.1.1.length = hdrLen := hWa.1.1
  have hlsc := BatSP.jPkR_lsc tag ioIn ioOut checkOpening Rp lrV2 k
  have htc := BatSP.towerClaims_lsc _ _ hlsc acc
  have hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc,
      ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.ClaimAlJ 14 y.2 := by
    obtain ⟨-, -, t4, -, -, -, hsl, -⟩ := hWa
    rw [hP] at hsl
    rw [← htc]
    exact BatSP.jPkR_tower_alS lrV2 tag ioIn ioOut checkOpening Rp (liftH G) k _ _ _ _ _ rs acc t4 hsl
  have hsrc' : mapShieldClaims acc.claims.a acc.claims.h
      (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim = some o.src := by
    rw [← hlsc, ← hP]
    exact hsrc
  have hnw' : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT := by
    rw [← htc, ← hP]
    exact hnw
  obtain ⟨bytes, t', hb, htv⟩ := jAccWG_tvR lrV2 LC P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C
    P.G P.kOpen nttLog P.z o.src scJ (E.expandH (liftH G)) o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh hWa
  obtain ⟨ws, tb, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, hkrr, hch, hm0, hlenc0, hgw⟩ := win_execFR lrV2 (liftH G) domain pr (LC (liftH G)) tags P o C nttLog
      (E.expandH (liftH G)) _ bytes t' hkO hGg hzB rfl hwT pk hpk hsq (hdec bytes hb) htv
  -- the tower chain's heads at the executable's values
  obtain ⟨rT, hFvT, hokT, hfitT⟩ := hTow tgt ptarget gens
    ⟨ws, tb, ts, eps, t2, point, t3, c', pos, t4, hws, hcb, heps, hfr, hpos, hold⟩
  -- the tower verifier's batch (W2's receiver)
  obtain ⟨fp, tail, trial, parent, ws', b2, hdT, hbd, hrp⟩ :=
    towerVerifyG_first (liftH G) (LC (liftH G)) tags C _ _ o.aRoot o.hRoot o.va o.vh bytes t' htv
  have hfp : fp = o.rung := hdec bytes hb fp tail hdT
  have hbg := jAccWG_w2AS lrV2 LC P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C P.G P.kOpen nttLog
    P.z o.src scJ (E.expandH (liftH G)) o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh A U tags h64L ro dep
    kv rw2 nw hrw enc eW rowOf colOf hA hWa hW2 bytes hb fp tail trial parent ws' b2 hdT hbd hrp
  have hrp' : firstBlockReplayR lrV2 (liftH G) tags P.G P.kOpen nttLog P.z o.src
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
  obtain ⟨hb2, hkrr', hc0, hlenc⟩ := replay_valsR lrV2 (liftH G) tags P.G P.kOpen nttLog P.z o.src _ ws' o.aRoot o.hRoot
    o.rung b2 hrp' tgt ts hcb eps t2 heps point ptarget t3 c' hfr pos t4 hpos gens hold sc tg ps t5 hbt wg hgw
  rw [hfp] at hbg
  subst hb2
  -- the shapes
  obtain ⟨hptl, hptc⟩ := fold_point (liftH G) o.rung.fold.rounds _ t2 point ptarget t3 c' hfr
  have hposL := pos_length (liftH G) _ P.G.a.checks P.G.a.domain pos t4 hc0 hnQ hpos
  have hgl : gens.length = P.G.a.checks := by
    rw [oldColsR_length lrV2 (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, hlenc, min_self, ← hlenc,
      hposL]
  have hwB' : P.wB = 1 + 2 * P.G.a.checks := by rw [hwB, ← hlenc0, hposL]
  have hpc : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon := by
    rw [(LaterExec.draws_digs (liftH G) _ _ ptarget gens P.z sc tg ps t5 hbt).2]
    exact LaterIncl.pairsOfDs_canon _ _
  have hwl := (LaterIncl.firstW_shp U nttLog P.G.a P.G.uWords P.G.w2 ps wg hgw hpc ts sc eps point
    (by rw [hptl, hkrr']; exact hfit)).1
  -- the receiver's link
  have hrecv : dotK U (firstW P.G.a wg ts sc eps point) ((jJW).gYP ((A.runLog G).2 ++ Rl) o.rung.w2Root.toList)
      = tg.toK U := hrecv_goodAS U hbij _ P.G.a hn hnQ _ _ _ _ _ _ _ _ _ _ tags h64L _ _ _ _ _ _ _ _ _ ro dep
    kv rw2 nw hrw enc eW rowOf colOf P.G.w2.width A G Rl o.rung.w2Root wg ts sc eps point tg _ rfl rfl rfl hwl hbg
  -- the opened columns' queries (`firstVJ`)
  rw [hfp] at hdT
  have hb' : (A.run G).1.2 = some bytes := by rw [hA]; exact hb
  have hd' : decodeTower C.later (E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot) bytes
      = some (o.rung, tail) := by
    rw [hA, hoA, hoH]
    exact hdT
  have hq := firstVJS_q tags L h64L lrV2 C.later E P.G.a.checks P.G hLa hLh A G bytes hb' o.rung tail hd' o.aRoot
    o.hRoot point pos gens hold (ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay.jcChIdx_length _ _ _ _ _ _ hpos)
  -- the statement on the bind window's forest reading
  have hR := roots_forestZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o hdrLen hlen0 cB hrootB hB rB Z hFvB hZ
    h1ok h1fit (clJC (L := L) pr P.key domain off hdrLen)
  rw [← hA] at hR
  have hold' : oldColsR lrV2 (liftH G) tags P.G (A.run G).2.aRoot (A.run G).2.hRoot point pos o.rung.cols = some gens := by
    rw [hA, hoA, hoH]
    exact hold
  have hFU := hFU_authS U hU hbij P.G hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂
    (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tags h64L
    P.key domain hs hL (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) A
    (firstVJS tags L h64L C.later E P.G.a.checks P.G.a.lanes P.G.h.lanes hLa hLh P.G.a.codeLog P.G.h.codeLog) G hLa hLh
    hX hra hrh Rl _ hR.1 hR.2
    point (by rw [hptl, hkrr']) hptc hrowsK pos o.rung.cols gens hold' P.G.a.checks hgl hq.1 hq.2 (bdTh U P.wT ws')
  have hx := hx_forestGZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o LC k hdrLen f bga rs acc hWa labA labH cB
    hrootB hB rB Z hFvB hZ h1ok h1fit
  have hcx : (jJW).childX (τB) = some ((jJW).xOf₁ ((τB).take (jJW).a₁), bdTh U P.wT ws') :=
    hcx_forestZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o U hbij hn hnQ P.G.uWords e P.G.k B
      (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) a₂ cB
      hrootB hB rB Z hFvB hZ h1ok h1fit (jJW).datB (jJW).uB (jJW).gYP ws' tb hws
  -- the tower chain on `c_T`
  have h4 := exec_seg2 (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) tgt eps t2 heps (point, ptarget, t3, c') hfr pos
    t4 hpos hm2
  obtain ⟨Zr, hτT⟩ := towT_forest R Ks L off st hinj hst W hW hW64 (ascii firstOpeningProfile)
    ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT.towerDom_hs hLT (some P.kOpen) cT hrootT G hT _ rT hFvT hokT hfitT
  rw [towT_split] at hτT
  obtain ⟨hhd, ht, ht₃, hins⟩ := towCut (liftH G) W (some P.kOpen) off P o
    (cxJ (liftH G) domain pr P o pk) tgt ptarget gens (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some P.kOpen))
    hokT
  have hpre : runOps (liftH G) (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some P.kOpen))
      (Link.stpsOps (towPre P o (cxJ (liftH G) domain pr P o pk)))
      = seg1Tr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
        (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
        (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen) :=
    BatTwA.pre_seg1 (liftH G) domain pr P o _ _ _
  rw [hpre] at hτT ht ht₃ hins hhd
  rw [← h4] at hτT ht₃ hins
  -- the steps' widths in `batAlive_Ct`'s forms
  have hokS : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt) := by
    have h := stpOK_right _ 0 _ _ hokT
    rw [stpsSq_ab _ (BatTwA.abOnly_towPre P o _), Link.u64_add_ofNat_zero] at h
    exact stpOK_left _ _ _ _ h
  have hc4 : t4.counter = 0 + UInt64.ofNat (Link.stpsSq (s2 P o tgt)) := by
    rw [h4, runOps_counter, Link.opsCtr_stpsOps, seg1Tr_counter domain pr (liftH G) P o _ _ _ rfl]
  have hok3 : Link.StpOK (fun c => W (c + off (some P.kOpen))) (0 + UInt64.ofNat (Link.stpsSq (s2 P o tgt)))
      (t3Stps ptarget gens ++ batStps (1 + 2 * P.G.a.checks)) := by
    have h := stpOK_right _ 0 _ _ hokT
    rw [stpsSq_ab _ (BatTwA.abOnly_towPre P o _), Link.u64_add_ofNat_zero] at h
    have h' := stpOK_right _ 0 _ _ h
    rw [← hwB']
    exact h'
  rw [hwB'] at hτT ht₃ hins
  rw [hgl] at ht₃ hins
  -- the executable's values in `batAlive_Ct`'s forms
  rw [firstStart_seg (liftH G) domain pr P o _ _ tgt] at heps
  have ht2 : t2 = ((Tr.absorb (liftH G) (Tr.absorb (liftH G) (seg1Tr domain pr (liftH G) P o
      (anchorPre (liftH G) P.kOpen pk) (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (ascii "b6b-source-fold-target") (fpB [tgt]))
      (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze (liftH G)).2 :=
    (congrArg Prod.snd heps).symm
  subst ht2
  have hft := foldRounds_tr (liftH G) _ _ _ _ _ _ hfr
  dsimp only at hft
  rw [hft] at hpos
  rw [blockT3_ops] at hbt
  have hcb' : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (36, o.src.h)] ws' = some (tgt, ts) := by
    rw [← hrows]
    exact hcb
  have hTt := hTt_JG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂ (some P.kOpen)
    (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn ioOut checkOpening
    Rp A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
    (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) rA rH Q hle k hU
    acc hsrc' hnw' (bdTh U P.wT ws') hcb' (fun q => rfl) ((A.runLog G).2 ++ Rl) _ hx
  -- the cut of the `c_T` reading
  set K1 := (opTrace (liftH G) (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some P.kOpen))
    (Link.stpsOps (towPre P o (cxJ (liftH G) domain pr P o pk)))).map (keyE (some P.kOpen) off) with hK1
  set K2 := (opTrace (liftH G) (seg1Tr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
      (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (Link.stpsOps (s2 P o tgt))).map
    (keyE (some P.kOpen) off) with hK2
  set K3 := (opTrace (liftH G) t4 (Link.stpsOps (t3Stps ptarget gens ++ batStps (1 + 2 * P.G.a.checks)))).map
    (keyE (some P.kOpen) off) with hK3
  have hK1l : K1.length = 9 := by rw [hK1, List.length_map, Block.opTrace_length, len_towPre]
  have hK2l : K2.length = n2J P o := by rw [hK2, List.length_map, Block.opTrace_length, len_s2]
  have hcut : τT = (K1 ++ K2.take 1) ++ K2.drop 1 ++ K3.take (1 + 2 * P.G.a.checks)
      ++ (K3.drop (1 + 2 * P.G.a.checks) ++ Zr) := by
    rw [hτT]
    simp only [List.append_assoc]
    rw [← List.append_assoc (K2.take 1), List.take_append_drop, ← List.append_assoc (K3.take _),
      List.take_append_drop]
  have hE : ((K1 ++ K2.take 1) ++ K2.drop 1).drop (10 - 1) = K2 := by
    rw [List.append_assoc, List.take_append_drop, List.drop_left' hK1l]
  have hF3 : K3.take (1 + 2 * P.G.a.checks) ++ K3.drop (1 + 2 * P.G.a.checks) = K3 := List.take_append_drop _ _
  have hm' : ctMsg lbl (K1 ++ K2.take 1) = some m := by
    rw [hcut, List.append_assoc, List.append_assoc, List.take_left' hhd] at hm
    exact hm
  have hal := batAlive_CtG U hU hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂ (some P.kOpen)
    (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn ioOut
    checkOpening Rp (cxSR tags L h64L) A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes
    P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))
    rA rH Q hle k R Ks off st hinj hst Ac iP iA f' lbl hsw (liftH G) acc hal hsrc' hrA hrH hkr hnw' (bdTh U P.wT ws') hcb' (fun q => rfl) hmw hu2 h64 ((A.runLog G).2 ++ Rl) _ hx P o hm2
    hkrr' (K1 ++ K2.take 1) (K2.drop 1) (K3.take (1 + 2 * P.G.a.checks)) (K3.drop (1 + 2 * P.G.a.checks)) Zr 10 hhd
    (by omega) ht ht₃ _ (seg1Tr_counter domain pr (liftH G) P o _ _ _ rfl) tgt hE hokS t4 _ hc4 ptarget gens hF3 hok3
    hins hm0 eps heps point ptarget _ c' hfr pos t4 hpos hch P.z sc tg ps t5 hbt hgl nttLog P.G.w2 wg hgw hfit
    (hgp_of_oldColsR lrV2 (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold P.G.a.checks hgl) hTt hFU.1
    hFU.2 hrecv m hm' (τB) hrun hcx hdc huc
  have hl3 : (K1 ++ K2.take 1 ++ K2.drop 1 ++ K3.take (1 + 2 * P.G.a.checks)).length = 9 + n2J P o + P.wB := by
    rw [List.append_assoc K1, List.take_append_drop, List.length_append, List.length_append, hK1l, hK2l, hins, hwB']
  rw [hl3, ← hcut] at hal
  exact hal

end Chain

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the
shared rule and has the header's operations; failure control: the unit-step form does not parse). No probability
bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatST
