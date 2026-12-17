/-
Profile J v2 (D109), the J7 bundle at S (the ruling on the block towers' later rungs, option (a); the coordinator's
J7 / J7b split): **`BatchGood` of the batch the rule-`lr` first rung's replay computes, from the block's W2 goodness**.

The first rung's receiver link (`LaterRecvA.hrecv_goodA`, used by the `hcFirst` chain) reads block `k`'s `W2Good` only
through `BatchGood` of the batch the first rung's replay computes, at the extracted W2 table. v1 states that step as
`BatW2G.jAccWG_w2` at `maskField` / `firstBlock` / `firstBlockReplay`; S's blocks carry `maskFieldR lrV2 tag 23`,
`firstBlockR lrV2` (`SBHBr.fHS`) and the salted W2 goodness `SBLw.W2GoodAS` (`SBLs.w2S`). Here:

* **`jAccWG_w2R`**: the twin of `BatW2G.jAccWG_w2` at every leaf rule `lr` and every W2 table reader `Vw2`: on
  `JAccWG LC` at first rung `firstBlockR lr`, `W2GoodB` gives `BatchGood` of every batch `firstBlockReplayR lr`
  computes after the decode and the bind, at the W2 root of the decoded first-rung proof;
* **`jAccWG_w2AS`**: the same at the salted W2 goodness `SBLw.W2GoodAS` and the salted table `CenSrcSJ.Vw2AS`;
* **`batchGood_b4SSw`**: at S's actual objects: block `k` of `SBLs.b4SSw`, its own `W2Good` (`w2S`), the later
  chains `laterChainR lrV2`, the first rung `fHS` (so the replay is `firstBlockR lrV2`'s at `cfg.pubAt sJ`'s tags,
  `blockFirstGeometry`, block key and NTT size, `allowZero = true`), the mask check `jPkR_hPm` (`maskFieldR lrV2`),
  W2's shape `laterV2.w2`, the radius `e2`, block `k`'s own prover's log.

The remaining premises of `batchGood_b4SSw` are the acceptance itself, the profile's `M` tag and size (`stageTag`,
`23`), the core's slot count (at most the geometry's, an instance fact of the run) and the executable's own values
(decode, bind, replay); none carries the conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the conclusion's predicate is real at the salted table: on the empty log
`Vw2AS` is the zero table, the zero batch is `BatchGood` of it, and (failure control) the zero-weight batch with
target `fp2U` is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBBg

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP Shp ptsK BlockCfg FirstGeo Batch LaterTail bindBlock
  context decodeTower Role)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (w2Hand_tv)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstBlockR firstBlockReplayR maskFieldR laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstDecodeR)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (towerStepG_w2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRA (t5_vSJR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS vw2AS_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)

/-! ## 1. The twin of `jAccWG_w2` at a leaf rule -/

section Gen

variable {L : ℕ} (lr : LeafRule) (LC : (HIn → Dig) → LaterCh) {SrcC : Type} (key : Option Dig)
  (domain : List UInt8) (Jp : JParams SrcC FirstRungP) (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ)
  (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp)
  (hPm : Jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
  (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlockR lr (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags)
  (hcf : Jp.cfg = C) (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR)
  (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι] (A : OC (QB L) Dig JOut) (U : K)
  (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
  (Vw2 : List (QB L × Dig) → Dig → R → ι → K)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **`W2GoodB` gives `BatchGood` of the rule-`lr` first rung's batch at its rung's W2 root, at every `LC`** (the twin
of `BatW2G.jAccWG_w2` at `maskFieldR lr`, `firstBlockR lr`, `firstBlockReplayR lr`). -/
theorem jAccWG_w2R (hA : A.run G = out) (hWa : JAccWG LC key domain { Jp with first := f } k hdrLen G out bga rs acc)
    (hW2 : W2GoodB key domain { Jp with first := f } A U enc e rowOf colOf Vw2 G)
    (bytes : List UInt8) (hb : out.1.2 = some bytes) (fp : FirstRungP) (tail : LaterTail) (trial : Tr) (parent : Dig)
    (ws : List Fp2) (b2 : Batch)
    (hd : decodeTower C.later (expand aR hR) bytes = some (fp, tail))
    (hbd : bindBlock (liftH G) C.kOpen (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Link.stpsOps (vSJ pr out))) aR hR va vh C.allowZero = some (trial, parent, ws))
    (hr : firstBlockReplayR lr (liftH G) tags Gf kOpen nttLog z src (context (liftH G) C.kOpen C.later parent) ws aR hR
      fp = some b2) :
    BatchGood U enc e rowOf colOf b2 (Vw2 (A.runLog G).2 fp.w2Root) := by
  obtain ⟨-, hbga, t4, t5, bytes', t', hWl, -, hmv, hb', hts⟩ := hWa
  have h5 := t5_vSJR lr pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
  rw [hb] at hb'
  cases hb'
  obtain ⟨b2', w2Root, tail', hw⟩ := towerStepG_w2 (liftH G) (LC (liftH G)) { Jp with first := f } _ _ _ _ bytes t5 t'
    hts
  have hgood := hW2 rs acc t4 t5 bytes b2' w2Root tail' (by subst hA hbga; exact hWl) (by subst hA; exact hmv)
    (by subst hA; exact hb) (by subst hA; exact hw)
  obtain ⟨sc', hsc', fp', hd', trial', parent', ws', hbd', hr', hw2⟩ :=
    w2Hand_tv (liftH G) { Jp with first := f } _ _ _ _ _ bytes t5 b2' w2Root tail' hw
  have e1 : sc' = sc := Option.some.inj (hsc'.symm.trans hse)
  subst e1
  have hfs : ({ Jp with first := f } : JParams SrcC FirstRungP).first sc' = firstBlockR lr (liftH G) tags Gf kOpen
      nttLog z src expand := hf
  rw [hfs] at hd' hr' hw2
  have hcf' : ({ Jp with first := f } : JParams SrcC FirstRungP).cfg = C := hcf
  rw [hcf', h5, hrA, hrH, hva, hvh] at hbd'
  rw [hcf'] at hd' hr'
  rw [hrA, hrH] at hd' hr'
  have e2 := hd'.symm.trans hd
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := hbd'.symm.trans hbd
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl⟩ := e3
  have e4 : b2' = b2 := Option.some.inj (hr'.symm.trans hr)
  subst e4
  rw [hw2] at hgood
  exact hgood

end Gen

/-! ## 2. At the salted W2 goodness and the salted W2 table -/

section Salted

variable {L : ℕ} (lr : LeafRule) (LC : (HIn → Dig) → LaterCh) {SrcC : Type} (key : Option Dig)
  (domain : List UInt8) (Jp : JParams SrcC FirstRungP) (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ)
  (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp)
  (hPm : Jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
  (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlockR lr (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags)
  (hcf : Jp.cfg = C) (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR)
  (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} (A : OC (QB L) Dig JOut) (U : K)
  (tw : Role → MTag) (h64 : 64 ≤ L) (ro : Role) (depth kv rows nw : ℕ) (hrw : 32 + 8 * nw ≤ L)
  (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ) (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **The salted W2 goodness gives `BatchGood` of the rule-`lr` first rung's batch at the salted W2 table** (the
twin of `BatW2G.jAccWG_w2` at `SBLw.W2GoodAS` / `CenSrcSJ.Vw2AS`). -/
theorem jAccWG_w2AS (hA : A.run G = out)
    (hWa : JAccWG LC key domain { Jp with first := f } k hdrLen G out bga rs acc)
    (hW2 : W2GoodAS tw h64 key domain { Jp with first := f } A U ro depth kv rows nw hrw enc e rowOf colOf G)
    (bytes : List UInt8) (hb : out.1.2 = some bytes) (fp : FirstRungP) (tail : LaterTail) (trial : Tr) (parent : Dig)
    (ws : List Fp2) (b2 : Batch)
    (hd : decodeTower C.later (expand aR hR) bytes = some (fp, tail))
    (hbd : bindBlock (liftH G) C.kOpen (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Link.stpsOps (vSJ pr out))) aR hR va vh C.allowZero = some (trial, parent, ws))
    (hr : firstBlockReplayR lr (liftH G) tags Gf kOpen nttLog z src (context (liftH G) C.kOpen C.later parent) ws aR hR
      fp = some b2) :
    BatchGood U enc e rowOf colOf b2 (Vw2AS tw L h64 U ro depth kv rows nw hrw (A.runLog G).2 fp.w2Root) :=
  jAccWG_w2R lr LC key domain Jp f k hdrLen G out bga rs acc pr hPm hd1 tags C Gf kOpen nttLog z src sc expand aR hR
    va vh hse hf htg hcf hrA hrH hva hvh A U enc e rowOf colOf (Vw2AS tw L h64 U ro depth kv rows nw hrw) hA hWa hW2
    bytes hb fp tail trial parent ws b2 hd hbd hr

end Salted

/-! ## 3. At S's actual objects: block `k` of `b4SSw` -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw hn2V)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **`BatchGood` of block `k`'s first-rung batch at S, from block `k`'s own `W2Good`** (for the `hcFirst` chain's
receiver link at S): on block `k`'s acceptance at `laterChainR lrV2` with first rung `fHS` (the run's), after the
decode, the bind and `firstBlockReplayR lrV2` at `cfg.pubAt sJ`'s tags, first geometry, block key and NTT size
(`allowZero = true`), the batch is `BatchGood` of the salted W2 table extracted from block `k`'s prover's log at the
decoded rung's W2 root, at W2's shape `laterV2.w2` and radius `e2`. -/
theorem batchGood_b4SSw (k hdrLen : ℕ) (G : QB Lq → Dig) (out : JOut)
    (hA : (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.run G = out)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hWa : JAccWG (laterChainR lrV2) cfg.key cfg.domain
      { (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp with
        first := fHS cfg sJ (liftH G) } k hdrLen G out bga rs acc)
    (hW2 : (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).W2Good G)
    (pr : JMProf (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp)
    (hpt : pr.tag = cfg.P₀.stageTag) (hpS : pr.S = 23)
    (hsl : out.2.slots.length
      ≤ (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P.geom.slots.length)
    (sc : BlockSrc)
    (hse : (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.srcEval
      acc.claims.a acc.claims.h
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P.logupSumClaim
      = some sc)
    (bytes : List UInt8) (hb : out.1.2 = some bytes) (fp : FirstRungP) (tail : LaterTail) (trial : Tr) (parent : Dig)
    (ws : List Fp2) (b2 : Batch)
    (hd : decodeTower laterV2 (firstDecodeR lrV2 (liftH G) (cfg.pubAt sJ).tags
      (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) out.2.aRoot out.2.hRoot) bytes
      = some (fp, tail))
    (hbd : bindBlock (liftH G) (cfg.pubAt sJ).blockKey (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (Link.stpsOps (vSJ pr out))) out.2.aRoot out.2.hRoot (acc.claims.a.map Block.ZClaim.value)
      (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) true = some (trial, parent, ws))
    (hr : firstBlockReplayR lrV2 (liftH G) (cfg.pubAt sJ).tags
      (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (cfg.pubAt sJ).blockKey
      (cfg.pubAt sJ).nttLog true sc (context (liftH G) (cfg.pubAt sJ).blockKey laterV2 parent) ws out.2.aRoot
      out.2.hRoot fp = some b2) :
    BatchGood U (encLin (ptsK laterV2.w2.codeLog) (coefForm hn2V)) e2 (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads hn2V) b2
      (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
        laterV2.w2.lanes hL2
        ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.runLog G).2
        fp.w2Root) := by
  have hPm : (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P.maskVerify
      = maskFieldR lrV2 pr.tag pr.S := by
    rw [hpt, hpS]
    exact SBPar.jPkR_hPm lrV2 _ _ _ _ _ k
  have hd1 : ∀ i, i < out.2.slots.length →
      1 ≤ (slotShape (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P i).2.2 :=
    fun i hi => SBPar.jpS_hgeom cfg sJ k i (lt_of_lt_of_le hi hsl)
  exact jAccWG_w2AS lrV2 (laterChainR lrV2) cfg.key cfg.domain _ (fHS cfg sJ (liftH G)) k hdrLen G out bga rs acc pr
    hPm hd1 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog
    true sc sc (firstDecodeR lrV2 (liftH G) (cfg.pubAt sJ).tags
      (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)) out.2.aRoot out.2.hRoot _ _ hse rfl rfl rfl
    rfl rfl rfl rfl _ U (cfg.pubAt sJ).tags h64 laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
    laterV2.w2.lanes hL2 _ e2 _ _ hA hWa hW2 bytes hb fp tail trial parent ws b2 hd hbd hr

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at the salted W2 table on the empty log (the zero table, `vw2AS_nil`) the zero batch
is `BatchGood`; failure control: the zero-weight batch with target `fp2U` is not (`W2Good.batchGood_fail_ne`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (tr : Tr) (tags : Role → MTag) (ro : Role) (r : Dig),
    BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0
      (fun _ _ => false) (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 Fp2.zero tr)
      (Vw2AS tags 64 le_rfl (1 : GF) ro 0 1 1 4 (by norm_num) [] r)
  honestAccepts _ := ∀ (tr : Tr) (tags : Role → MTag) (ro : Role) (r : Dig),
    ¬ BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0
      (fun _ _ => false) (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 fp2U tr)
      (Vw2AS tags 64 le_rfl (1 : GF) ro 0 1 1 4 (by norm_num) [] r)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun tr tags ro r => by
    rw [vw2AS_nil tags 64 le_rfl (1 : GF) ro 0 1 1 4 (by norm_num) r]
    exact batchGood_zero (1 : GF) _ 0 _ _ 1 1 tr,
   fun tr tags ro r => batchGood_fail_ne (1 : GF) one_ne_zero _ 0 _ _ 1 1 tr _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBBg
