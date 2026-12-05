/-
D102 step 7, lane J7 closure: **the run–block bridge `hBr` at the deployed verifier** (`FinJH.jrun_JH`'s `hBr`, at
`iEH (entryAt …)`, the installed records `iR V Ic`, `iB V`, `iI V`, `iBT V`, `iJT V`), steps 2-4 of the hBr plan; the
twin of `Hdr4.jcBr4H` / `RunBrM4H.jcBr4HJ` with the installed frame decoder read at the trace's own oracle.

* `jDecRef_iR`: the installed record's frame decoder (at `iR V Ic`, the same field as `runStepsPub`'s) meets
  `RepInstG.JDecRef` at `jPk`'s geometry under `RepInstP.JGeomJ`;
* **`jcBlkRep_iR`**: `JcBlkRepH` at `iR V Ic` for `VInJ.blkOCJ` (the twin source part `SrcSkip.jcSrcOCs`), from
  `RepInstG.jcInst_blkRepHG` and `SrcSkip.jcSrcOCs_run_eq` (no block-run transfer is needed: the lemma is generic in the
  run record);
* **`jcInst_hfitBG`**: `RunBrM4H.jcInst_hfitBH` under `JDecRef` (the accepted decode is read at the trace's oracle);
* **`jcBrV`**: `hBr` of `FinJH.jrun_JH`, by `BridgeH.Br.jBr_of_hdrH`, `JRunHdr.jhdrOK_of_replays` at the schedule
  `WireVerifyH.jRtI`, the projection `VInJ.vOCJ_proj` and `RepOC.jcRepOC_runH` (components `VInJ.iR_*`);
* `shieldPublic_jInstJ`: the premise `hJ` HOLDS at the installed public instance `shieldPublic P R` (by definition).

Named premises of `jcBrV` (none carries a conclusion; each is a public fact about `V` or the definition of the block
family `bi`): `hhf`, `hL20` (as `jRtI`); `hJ` (the public instance's block parameters are `jInstJ` at its own tags,
key and NTT size; it holds at `shieldPublic`); `hjp`, `hbiA`, `hhl` (block `k`'s parameters, prover and header length:
the prover is the adversary followed by block `k`'s projection of the single pass `FinJ.vOCJs`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `hJ` holds at `shieldPublic P R` for every shield instance and run data
(`shieldPublic_jInstJ`); failure fixture `fxInstV_fail`: `RepInstP.fxBump V` violates `hJ` at every argument (its
block `0` geometry carries a legacy A group, `jPk`'s does not), so `hJ` is a real condition on the public instance.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepInstP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ExpandJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BrVJ

open ZK60
open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br (jBr_of_hdrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src jcBlkRepH_of_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcRepOC jcRepOC_runH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (projOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (blkOCJ decInJ vOCJ_proj iR_pos iR_decodeIn iR_decodeFrame)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ (jcFirstOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt jRtI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_absorbStage)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData shieldPublic Layout)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt clsHdrOf)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.Circuit (gP GF)

/-! ## 1. The installed record's decoder and block computation at `iR V Ic` -/

section Rep

variable {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- **The installed record's frame decoder at `iR V Ic` refines `jDecFrame`** at `jPk`'s geometry (the decoder field
is `runStepsPub`'s). -/
theorem jDecRef_iR (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (tag : MTag)
    (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (hV : JGeomJ V tag ioIn ioOut checkOpening Rp) :
    JDecRef (iR V Ic) (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom)
      (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
      (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
      (fun G k => RetainedFrontier.expand (liftH G) V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap :=
  fun G j raw b q r h => jDecRef_pubJ (L := L) V tag ioIn ioOut checkOpening Rp hV G j raw b q r h

/-- **`JcBlkRepH` at `iR V Ic` for J's installed block computation with the twin source part** (`VInJ.blkOCJ`),
under `JGeomJ` alone. -/
theorem jcBlkRep_iR (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (tag : MTag)
    (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) {FP : Type} (first0 : BlockSrc → FirstBlock FP)
    (hV : JGeomJ V tag ioIn ioOut checkOpening Rp) (F : FirstOC L BlockSrc FP)
    (d0 : BlockSrc × List Fp2 × List Fp2) :
    JcBlkRepH (iR V Ic) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
      (jCfgV2 kOpen nttLog) F.fH (fun _ => 23) V.blockDigest
      (blkOCJ (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) V.blockDigest
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0 tags (jCfgV2 kOpen nttLog) F) :=
  jcBlkRepH_of_run _ _ _ _ _ _ _ _ _
    (fun G j fr t => jcBlkOC_run_src G _ _ _ _ _ _ _
      (fun j' fr' t' => (jcSrcOCs_run_eq G _ _ d0 j' fr' t').symm) j fr t)
    (jcInst_blkRepHG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F _ _ _ blockTowerCap
      (iR V Ic) (jDecRef_iR V Ic tag ioIn ioOut checkOpening Rp hV) V.blockDigest
      (fun G => runStepsPub_absorbStage (liftH G) V) d0)

end Rep

/-! ## 2. `hfitB` under the refinement premise -/

section Fit

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- **`hfitB` at J's installed instance under `JDecRef`** (`RunBrM4H.jcInst_hfitBH` with the accepted decode read at
the trace's oracle and expansion). -/
theorem jcInst_hfitBG (hL : 2 ^ 20 ≤ L) (first1 : SrcC → FirstBlock FP) {InSeg OutSeg Blk WideClaims JointProof : Type}
    (lim mLim : ℕ → Except String ℕ) (ex : (QB L → Dig) → ℕ → Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : JDecRef R (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim ex maxTower)
    (G : QB L → Dig) {segs : List (List UInt8)} {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first1) segs binding k tr c tr' c')
    (mS : ℕ → ℕ) :
    ∀ op ∈ jBlkOps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
      (jCfgV2 kOpen nttLog) first1 mS Bk, op.len ≤ L := by
  have hdec := hRd G _ _ _ _ _ Bk.hdec
  have hsh := jDecFrame_core (jPk tag ioIn ioOut checkOpening Rp) lim mLim (ex G k) maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _ hdec
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slots (liftH G) _ tags (jCfgV2 kOpen nttLog) first1 (R G) segs binding k
    tr c tr' c' Bk
  have hca := slotsLoop_claims (liftH G) (jPk tag ioIn ioOut checkOpening Rp k) _ _ _ .a (jCntA k)
    (fun s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h) Bk.fr.1.slots [] 0 {} Bk.tH rs
    accW Bk.tS hW
  have hch := slotsLoop_claims (liftH G) (jPk tag ioIn ioOut checkOpening Rp k) _ _ _ .h (jCntH k)
    (fun s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h) Bk.fr.1.slots [] 0 {} Bk.tH rs
    accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hsl : Bk.fr.1.slots.length = 23 := by
    rw [hsh.1, jPk_slots]
    rfl
  have hsA : sumFrom (jCntA k) 0 23 = 111 := ZK60.Exec.Link.cnt_sums_w16_shield.1
  have hsH : sumFrom (jCntH k) 0 23 + 1 = 45 := ZK60.Exec.Link.cnt_sums_w16_shield.2
  rw [hsl, hsA] at hca
  rw [hsl] at hch
  refine jBlkOps_fit (liftH G) _ tags (jCfgV2 kOpen nttLog) first1 mS Bk L hL hsh
    (jPk_hgt tag ioIn ioOut checkOpening Rp k) (jPk_geomL tag ioIn ioOut checkOpening Rp L hL k)
    (jPk_maskVec tag ioIn ioOut checkOpening Rp k) ?_ ?_
  · rw [ha, hca]
    simp
  · rw [hh, hch]
    simp
    omega

end Fit

/-! ## 3. `hBr` at the deployed verifier -/

section Br

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {PB : Type} {p : RtPart}

/-- **THE RUN–BLOCK BRIDGE AT THE DEPLOYED VERIFIER** (`FinJH.jrun_JH`'s `hBr`): on every accepted run of the
installed records with the entry computed at the oracle, block `k`'s prover (the adversary, then block `k`'s projection
of the single pass `vOCJs`) passes J's block verifier with the installed first rung, and its records are the run's. -/
theorem jcBrV {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => V.input) (fun _ => gIn V) p)
    (cx0 : IncCtx) (base : Entry (Layout PB))
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
    (first0 : BlockSrc → FirstBlock FirstRungP)
    (hJ : V.blocksAt = jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (bi : (k : ℕ) → BlkInst K L BlockSrc FirstRungP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = V.blocksAt k)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (fun segs =>
      (vOCJs domain key (clsHdrOf hw s) V.input p cx0 V
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0)
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0) d0 V.tags
        (jCfgV2 V.blockKey V.nttLog)
        (jcFirstOCJ V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true) o0 segs).bind
        fun o => .ret (projOut o0 k o)))
    (hhl : ∀ k, (bi k).hdrLen = (jRtI key domain hw s hhf hL20 V Ic cx0 base).hdrLen
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0) k) :
    JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) bi
      (jcFirstOCJ (L := L) V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true).fH := by
  have hB : iB (L := L) (Vi := V.input) (p := p) V
      = fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog
          first0) := by
    funext G
    show jBlockSteps (liftH G) V.blocksAt = _
    rw [hJ]
  have hBT : iBT (L := L) (Vi := V.input) (p := p) V
      = fun G => jBlockTower (liftH G) V.tags (jCfgV2 V.blockKey V.nttLog)
          ((jcFirstOCJ (L := L) V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true).fH
            (liftH G)) := rfl
  have hV : JGeomJ V tag ioIn ioOut checkOpening Rp := fun k => by rw [hJ]; rfl
  rw [hB, hBT]
  refine jBr_of_hdrH key domain _ _ _ _ _ V.tags (jCfgV2 V.blockKey V.nttLog) _ (fun _ => ⟨rfl, rfl⟩) blocks
    (fun G => Adv.run G) bi (fun k => (hjp k).trans (congrFun hJ k)) ?_
  intro G T k hk
  rw [hhl k]
  refine jhdrOK_of_replays (JT := iJT V)
    (J := jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0) (tags := V.tags)
    (cfg := jCfgV2 V.blockKey V.nttLog)
    (first := (jcFirstOCJ (L := L) V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true).fH
      (liftH G)) (l := blocks) (segs := fun G => Adv.run G)
    (jRtI key domain hw s hhf hL20 V Ic cx0 base) (fun _ => tag) (fun _ => 23) jCntA jCntH
    (fun k => jcInst_hPm tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0 k)
    (fun k i hi => jPk_hgeom tag ioIn ioOut checkOpening Rp k i hi)
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun G k raw b q fr fin h => jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) _ _ _ blockTowerCap
      (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _
      (jDecRef_iR V Ic tag ioIn ioOut checkOpening Rp hV G k raw b q _ h))
    (Nat.le_trans (by norm_num) hL20) G T
    (fun j hj => jcInst_hfitBG tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0 hL20 _ _ _ _
      blockTowerCap (iR V Ic) (jDecRef_iR V Ic tag ioIn ioOut checkOpening Rp hV) G (T.blk j hj) (fun _ => 23))
    (bi k).A k hk ?_
  show (bi k).A.run G = _
  rw [hbiA k, jcProver_run, OC.run_bind]
  show projOut o0 k _ = _
  rw [FinJ.vOCJs, vOCJ_proj G domain key (clsHdrOf hw s) V.input p cx0 V _ o0 (Adv.run G) k hk]
  exact jcRepOC_runH (JT := iJT V) (l := blocks) (segs := fun G => Adv.run G)
    (jRtI key domain hw s hhf hL20 V Ic cx0 base) (fun _ => 23) G V.stmtDigest rfl V.blockDigest rfl
    Tr.state rfl posOC (iR_pos V Ic G) (decInJ V.input p V) (iR_decodeIn V Ic G) (fun j r b q => decFrameOC V j r b q)
    (iR_decodeFrame V Ic G) _
    (jcBlkRep_iR V Ic tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0 hV
      (jcFirstOCJ V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true) d0)
    o0 T k hk

end Br

/-! ## 4. The premise `hJ` at the installed public instance -/

section Shield

variable {PB : Type}

/-- **`hJ` HOLDS at the installed public instance** `shieldPublic P R` (by definition: `blocksAt k` is the tower
backend's block verifier at `jPk … k`, i.e. `jInstJ` at the instance's tags, key and NTT size, the source-claim reader
`mapShieldClaims` and the configuration's own first rung). -/
theorem shieldPublic_jInstJ (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) :
    ∃ (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
      (first0 : BlockSrc → FirstBlock FirstRungP),
      (shieldPublic P R).blocksAt = jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval
        (shieldPublic P R).tags (shieldPublic P R).blockKey (shieldPublic P R).nttLog first0 :=
  ⟨_, _, rfl⟩

/-- **Failure fixture**: `RepInstP.fxBump V` violates `hJ` for every argument (its block `0` geometry carries a legacy
A group; `jInstJ`'s is `jPk`'s, which has none). -/
theorem fxInstV_fail (V : PublicInstance PB) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
    (first0 : BlockSrc → FirstBlock FirstRungP) :
    (fxBump V).blocksAt ≠ jInstJ tag ioIn ioOut checkOpening Rp srcEval (fxBump V).tags (fxBump V).blockKey
      (fxBump V).nttLog first0 := by
  intro h
  exact fxBump_fail V tag ioIn ioOut checkOpening Rp (fun k => by rw [h]; rfl)

end Shield

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `hJ` HOLDS at `shieldPublic P R` for every shield instance and run
data, and (failure fixture) fails at `fxBump V` for every public instance and arguments. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (P : NativeWiring.ShieldInstance) (R : PublicRunData Unit),
      ∃ (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
        (first0 : BlockSrc → FirstBlock FirstRungP),
        (shieldPublic P R).blocksAt = jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval
          (shieldPublic P R).tags (shieldPublic P R).blockKey (shieldPublic P R).nttLog first0)
    ∧ ∀ (V : PublicInstance Unit) (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
      (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
      (first0 : BlockSrc → FirstBlock FirstRungP),
      (fxBump V).blocksAt ≠ jInstJ tag ioIn ioOut checkOpening Rp srcEval (fxBump V).tags (fxBump V).blockKey
        (fxBump V).nttLog first0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun P R => shieldPublic_jInstJ P R, fun V tag ioIn ioOut checkOpening Rp srcEval first0 =>
    fxInstV_fail V tag ioIn ioOut checkOpening Rp srcEval first0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BrVJ
