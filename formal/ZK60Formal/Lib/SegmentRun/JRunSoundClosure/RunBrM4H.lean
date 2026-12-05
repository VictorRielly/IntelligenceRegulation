/-
D102 step 7, lane J7 closure, session 11, item 1: **the installed four-cut endpoint at the oracle-indexed first rung with
`hBr` and `hM` DISCHARGED** (`RunBlk4NH.jrun_knowledge_4bNH`'s additive restatement; `RunBlk4NH.lean` untouched).

* `jcBlkOCS_count`: `HdrSq.jcBlkD_count` for ANY terminal part (the count proof reads the source part and the frame,
  never the terminal part); `jcInst_blkCountH`: J's installed computation at a `FirstOC` (`RunBlk4NH.jcBlkJH`) emits
  `jcBlkSq` squeezes and `jcBlkLenD` operations on every frame the installed decoder accepts, at every oracle.
* **`jcInst_hsqH`**: `hsq` of `BlkM.jM_boundH` for block `k`'s prover `jcProver Adv (jcRep … (jcBlkJH …) o0 k)`
  (`HdrRep.jcInst_hsq`'s twin): `sqN hdr + inSq + 1091·k` squeezes in the header at every accepting oracle.
* **`jcInst_hfitBH`**: `hfitB` of `Hdr4.jcBr4H` (`JRunInst.jinst_hfitB` with J's rung `first0` and the tower's rung
  `first1` independent; the proof reads neither).
* `jcPrJ`: `M`'s profile (`JMProf`) at any parameters whose block parameters are `jPk … k` (`InstGeo.jcInst_pr`'s
  twin without the rewrite of `J`).
* **`jcHM4H`**: the endpoint's `hM` at block `k`, a theorem: `≤ jMEps 34 23 q_k` with `q_k` block `k`'s prover budget
  (`BlkM.jM_boundH` at `jcPrJ`; `hdec` by `ReplayDec.jcDec_inst` at the oracle's rung, `hsq` by `jcInst_hsqH`).
* **`jcBr4HJ`**: the endpoint's `hBr` at J's installed instance (`Hdr4.jcBr4H` with `hJt`, `hPm`, `hgeom`, `hdefA`,
  `hdefH`, `hdecS`, `hfitB`, `hdf`, `hblk` all DISCHARGED).
* **`jrun_knowledge_4bNHM`**: `jrun_knowledge_4bNH` at `bl := jcNBJ …` with `hBr` and `hM` DISCHARGED and
  `εM k := jMEps 34 23 q_k`.

Added premises (named, adversary-free, none carries a conclusion): `hL20 : 2^20 ≤ L` (J's parameter size; implies the
old `hL81`, `h99`, which are dropped), `inSq`, `hin` (the IN-C decoder's counts; `InCnt.jcInst_hin` at the installed
run), `hd0` (the default source value's lengths `111`/`45`), `hms` (block `k`'s `msX` is `M`'s table read
`Link.msOfTab U 23 (Link.colsC tag L _ …)`: the instance's definition), `hRtL`, `hRtS` (numeric bounds on the run
header's length and squeeze count: `M`'s profile fits `2^20` / `2^64`). Removed: `hBr`, `hM`, `εM`, `bl`, `hL81`,
`h99`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the numeric premises `hRtL`, `hRtS` hold at an empty run header with
`inLen = inSq = 0`; failure fixture `jcRtL_fix`: a header of `2^20` operations violates `hRtL` (it is not vacuous).
`jcHM4H`'s profile and `hsq` are instantiated at every installed block by `jcPrJ` and `jcInst_hsqH` (no field of
`JMProf` is assumed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.Exec.Link (sqN sqN_append sqN_replicate fullSq shapeSq full_shape fullOps_sq sqN_stpsOps stpsSq_mStps
  fullLen shapeLen)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The block computation's counts for any terminal part -/

section Count

variable {L : ℕ} {SrcC FP : Type}

/-- **`jcBlkD_count` for any terminal part**: `jcBlkOC` with the source part `jcSrcOC` emits `jcBlkSq` squeezes and
`jcBlkLenD` operations at every oracle, on every frame of the decoder's shape. -/
theorem jcBlkOCS_count (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : SrcC × List Fp2 × List Fp2)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J k).P.define s hist dr = .ok df →
      cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (J k).P.define s hist dr = .ok df →
      cmCount .h df.tabs = cntH k s)
    (j : ℕ) (hd0 : d0.2.1.length = sumFrom (cntA j) 0 (J j).P.geom.slots.length
      ∧ d0.2.2.length = sumFrom (cntH j) 0 (J j).P.geom.slots.length + 1)
    (fr : Core × Option (List UInt8)) (hsl : fr.1.slots.length = (J j).P.geom.slots.length)
    (hrd : ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J j).P i).1 + (slotShape (J j).P i).2.1)
    (t : Tr) (G : QB L → Dig) :
    sqN ((jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) termOC j fr t).run G).1 = jcBlkSq J mS cntA cntH j
      ∧ ((jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) termOC j fr t).run G).1.length = jcBlkLenD J mS cntA cntH j := by
  obtain ⟨t0, term, hops⟩ := jcBlkOC_ops J mS bdig0 nB (jcSrcOC J nB d0) termOC j fr t G
  have hl := jcSrcOC_len J nB d0 j fr t0 G (cntA j) (cntH j) (hdefA j) (hdefH j) (by rw [hsl]; exact hd0)
  rw [hsl] at hl
  have hsh := full_shape (J j).P 0 fr.1.slots (J j).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  rw [hops]
  refine ⟨?_, ?_⟩
  · rw [sqN_append, sqN_append, jcSq_stage, jcSq_pre, jcSq_tower, hl.1, hl.2, hsh.2, jcBlkSq]
    omega
  · rw [List.length_append, List.length_append, jcLen_pre, jTowerOps_length, hl.1, hl.2, hsh.1, jcBlkLenD]
    simp only [jStageOps, List.length_cons, List.length_nil]

end Count

/-! ## 2. At J's installed instance: counts, `hsq`, the operations' fit -/

section Inst

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- **J's installed computation at a `FirstOC` has fixed counts** on every frame the installed decoder accepts. -/
theorem jcInst_blkCountH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ) (bdig0 : ℕ → Dig)
    (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (hd0 : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)
    (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower j raw b p
      = some (fr, fin))
    (t : Tr) (G : QB L → Dig) :
    sqN ((jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j fr t).run G).1
        = jcBlkSq (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) jCntA jCntH j
      ∧ ((jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j fr t).run G).1.length
        = jcBlkLenD (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) jCntA jCntH
          j := by
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact jcBlkOCS_count (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) bdig0
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0
    (jcTermOCH tags (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
    jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    j hd0 fr hsl hrd t G

/-- **`hsq` of `jM_boundH` at J's installed instance, at a `FirstOC`** (`HdrRep.jcInst_hsq`'s twin for `jcBlkJH`). -/
theorem jcInst_hsqH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) {InSeg : Type} (key : Option Dig) (domain : List UInt8) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen inSq : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hin : ∀ (raw : List UInt8) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (inOps d.1).length = inLen ∧ sqN (inOps d.1) = inSq)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = []) (Adv : OC (QB L) Dig (List (List UInt8))) (k : ℕ) (J' : JParams SrcC FP)
    (G : QB L → Dig)
    (hacc : JBlockAcc key domain J' k (hdr.length + 2 + inLen + jBlksLen (fun _ => 1551) k + 2) G
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k)).run G)) :
    sqN ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k)).run G).1.1
      = sqN hdr + inSq + k * 1091 := by
  have hlen := hacc.1
  rw [jcProver_run] at hlen ⊢
  rw [jBlksLen_const] at hlen
  refine jcRep_hsq domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 _ _ o0 k inSq 1091 1553 hin
    (fun j raw b p dd hdd t G' => ?_) (by norm_num) ho0 (Adv.run G) G (by rw [hlen])
  have hn : (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length = 23 := by
    rw [jPk_slots]
    exact w16shield_len
  have hd0' : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1 := by
    rw [hn, (jcCnt_sums j).1, (jcCnt_sums j).2]
    exact hd0
  have h := jcInst_blkCountH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand
    maxTower bdig0 d0 j hd0' raw b p dd.1 dd.2 hdd t G'
  rw [(jcInst_blkSq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).1,
    (jcInst_blkSq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).2] at h
  exact h

/-- **`hfitB` at J's installed instance with the two rungs independent** (`jinst_hfitB` with J's rung `first0`, the
tower's rung `first1`). -/
theorem jcInst_hfitBH (hL : 2 ^ 20 ≤ L) (first1 : SrcC → FirstBlock FP) {InSeg OutSeg Blk WideClaims JointProof : Type}
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (G : QB L → Dig) {segs : List (List UInt8)} {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first1) segs binding k tr c tr' c')
    (mS : ℕ → ℕ) :
    ∀ op ∈ jBlkOps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
      (jCfgV2 kOpen nttLog) first1 mS Bk, op.len ≤ L := by
  have hdec := Bk.hdec
  rw [hRd G] at hdec
  have hsh := jDecFrame_core (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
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

/-- **J's installed per-block cap is the constant `1551`.** -/
theorem jcNBJ_fun : jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 = fun _ => 1551 :=
  funext (jcNBJ_eq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)

/-- **`M`'s profile at any parameters with J's installed block parameters** (`jcInst_pr`'s twin). -/
def jcPrJ (k : ℕ) (J : JParams SrcC FP) (hP : J.P = jPk tag ioIn ioOut checkOpening Rp k) (hdrLen hdrSq : ℕ)
    (h1 : hdrLen + 1389 ≤ 2 ^ 20) (h2 : hdrSq + 935 < 2 ^ 64) : JMProf J where
  tag := tag
  S := 23
  hdrLen := hdrLen
  hdrSq := hdrSq
  hS := by norm_num
  hlen := by
    rw [hP, (jPk_shape tag ioIn ioOut checkOpening Rp k).1]
    have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  hsq := by
    rw [hP, (jPk_shape tag ioIn ioOut checkOpening Rp k).2]
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    omega

end Inst

/-! ## 3. `hM` and `hBr` at J's installed instance -/

section Disch

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- The run header's length at J's installed cap. -/
theorem jcHdrLenJ_eq (key : Option Dig) (domain : List UInt8)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L E R I) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (k : ℕ) :
    Rt.hdrLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k
      = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (fun _ => 1551) k + 2 := by
  rw [jcNBJ_fun]
  rfl

/-- **The endpoint's `hM` at block `k`, a theorem**: J's block verifier at the oracle-indexed first rung accepts while
`M` is false of `msX`'s table with probability at most `jMEps 34 23 q_k` (`q_k`: block `k`'s prover budget). -/
theorem jcHM4H (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = [])
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k))
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k)
    (hms : ∀ k cu rt ts, (bi k).msX cu rt ts
      = Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
    (hRtL : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20) (hRtS : sqN Rt.hdr + inSq + 28210 < 2 ^ 64)
    (k : ℕ) (hk : k < blocks) :
    prH (fun G => evM U key domain hs hL k (jcAt4H (bi k) F.fH G).base G)
      ≤ jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
          + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) := by
  have hk25 : k ≤ 25 := by
    have : blocks = 26 := rfl
    omega
  have hP : (bi k).jp.P = jPk tag ioIn ioOut checkOpening Rp k := by rw [hjp k]; rfl
  have hHL : (bi k).hdrLen = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (fun _ => 1551) k + 2 := by
    rw [hhl k, jcHdrLenJ_eq]
  have hHL' : (bi k).hdrLen = Rt.hdr.length + 2 + Rt.inLen + k * 1553 + 2 := by
    rw [hHL, jBlksLen_const]
  have h1 : (bi k).hdrLen + 1389 ≤ 2 ^ 20 := by
    rw [hHL']
    have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [e] at hRtL ⊢
    have : k * 1553 ≤ 25 * 1553 := Nat.mul_le_mul_right _ hk25
    omega
  have h2 : sqN Rt.hdr + inSq + k * 1091 + 935 < 2 ^ 64 := by
    have : k * 1091 ≤ 25 * 1091 := Nat.mul_le_mul_right _ hk25
    omega
  have hAq : (bi k).A.Bounded (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
      + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) := by
    rw [hbiA k]
    exact jcProver_bounded hAdv (fun s => jcRep_bounded domain key _ _ _ stmtD0 bdig0 st0 pos0 decIn0 _ _ o0 _
      (fun j fr t => jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j fr t)
      k s)
  have hn : (bi k).jp.P.nFunctionals = 34 := by
    rw [hP]
    exact jPk_nFun tag ioIn ioOut checkOpening Rp k
  have h := jM_boundH U hU hK2
    (jcPrJ tag ioIn ioOut checkOpening Rp k (bi k).jp hP (bi k).hdrLen (sqN Rt.hdr + inSq + k * 1091) h1 h2)
    L hL20 hL64 key domain hs hL k
    (by rw [hP]; exact jPk_hPm tag ioIn ioOut checkOpening Rp k)
    (by rw [hP]; exact jPk_hgt tag ioIn ioOut checkOpening Rp k)
    (fun j hj => by
      rw [hjp k] at hj ⊢
      have hg := jcInst_hgeom tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 L hL20 k j hj
      exact ⟨hg.1, hg.2.2⟩)
    (jcInst_hrowsM L hL20)
    (by rw [hn]; decide)
    (bi k).msX (hms k) _ (bi k).A hAq F.fH
    (fun G₀ G hacc => jcDec_inst key domain Rt (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
      tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog (F.fH (liftH G₀)) k (jcAtH (bi k).base F.fH G₀) Adv
      Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 lim mLim expand maxTower _ o0 (hbiA k)
      (by show jcJpH (bi k).jp F.fH G₀ = _; rw [hjp k]; rfl) (hhl k) ho0 G hacc)
    (fun G₀ G hacc => by
      have hacc' : JBlockAcc key domain (jcJpH (bi k).jp F.fH G₀) k (bi k).hdrLen G ((bi k).A.run G) := hacc
      rw [hHL, hbiA k] at hacc'
      show sqN ((bi k).A.run G).1.1 = sqN Rt.hdr + inSq + k * 1091
      rw [hbiA k]
      exact jcInst_hsqH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower key
        domain Rt.hdr Rt.inOps Rt.inLen inSq stmtD0 bdig0 st0 pos0 decIn0 hin d0 hd0 o0 ho0 Adv k _ G hacc')
  rw [hn] at h
  exact h

/-- **The endpoint's `hBr` at J's installed instance** (`Hdr4.jcBr4H` with every parameter premise discharged). -/
theorem jcBr4HJ (key : Option Dig) (domain : List UInt8) (hL20 : 2 ^ 20 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k))
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k) :
    JcBrH key domain E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (fun k => (bi k).base) F.fH :=
  jcBr4H key domain E R I JT (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
    (jCfgV2 kOpen nttLog) F.fH (fun _ => ⟨rfl, rfl⟩) l Rt (fun _ => tag) (fun _ => 23) jCntA jCntH
    (Nat.le_trans (by norm_num) hL20)
    (fun k => jcInst_hPm tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (fun k i hi => jPk_hgeom tag ioIn ioOut checkOpening Rp k i hi)
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun G k raw b p fr fin h => by
      rw [hRd G] at h
      exact jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
        (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _ h)
    Adv
    (fun G T j hj => jcInst_hfitBH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 hL20
      (F.fH (liftH G)) lim mLim expand maxTower R hRd G (T.blk j hj) (fun _ => 23))
    stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    o0 bi hjp hbiA hhl

end Disch

/-! ## 4. The endpoint with `hBr` and `hM` discharged -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, FOUR-CUT BLOCKS AT THE ORACLE-INDEXED FIRST RUNG, WITH `hBr` AND
`hM` DISCHARGED** (`jrun_knowledge_4bNH` at `bl := jcNBJ …`, `hBr := jcBr4HJ …`, `hM := jcHM4H …`,
`εM k := jMEps 34 23 q_k`; the module header lists the added and removed premises). -/
theorem jrun_knowledge_4bNHM (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    -- the run's schedule and the replay's components
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = [])
    (hRtL : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20) (hRtS : sqN Rt.hdr + inSq + 28210 < 2 ^ 64)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true)
    -- the 26 blocks
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k))
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k)
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (hms : ∀ k cu rt ts, (bi k).msX cu rt ts
      = Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) F.fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) F.fH G).base G) ≤ εlater k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (f : ∀ k, k < blocks → JcBlk4NH U key domain hs hL fams π ix ιL πL κL xJ k (bi k) F.fH) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k
          + jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))))
          + (if h : k < blocks then (f k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0)
          + (if h : k < blocks then (f k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0)
          + (if h : k < blocks then (f k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (f k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k,
              jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0) :=
  jrun_knowledge_4bNH U hU hK2 key domain hs hL hL64 (Nat.le_trans (by norm_num) hL20)
    (Nat.le_trans (by norm_num) hL20) E R I JT l tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F
    Rt stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi lim mLim expand maxTower hRd hRs d0 o0 ho0 Adv qa hAdv ev xJ
    fams hF hW h24 bi hbiA (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) hjp hhl hjpos csAH4
    hcs
    (jcBr4HJ key domain hL20 E R I JT l tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F Rt stmtD0
      hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi lim mLim expand maxTower hRd hRs d0 o0 Adv bi hbiA hjp hhl)
    InSat OutSat εJ εIn εOut εfirst εlater
    (fun k => jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
      + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))))
    hJ hIn hOut hFirst hLater
    (fun k hk => jcHM4H U hU hK2 hL20 hL64 key domain hs hL tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
      first0 F Rt stmtD0 bdig0 st0 pos0 decIn0 inSq hin lim mLim expand maxTower d0 hd0 o0 ho0 Adv qa hAdv bi hbiA hjp
      hhl hms hRtL hRtS k hk)
    π ix f

end End

/-! ## 5. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at `L = 2^20`, a run header of `2^20` operations violates `hRtL` (the bound is not vacuous). -/
theorem jcRtL_fix : ¬ ((2 ^ 20 : ℕ) + 0 + 40218 ≤ 2 ^ 20) := by norm_num

/-- The component's non-vacuity (gate convention): the numeric premises hold at an empty header (`hRtL`, `hRtS` with
`inLen = inSq = 0`), and a header of `2^20` operations violates `hRtL`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x.1 = 0 ∧ x.2 = 0
  honestAccepts x := (x.1 + x.2 + 40218 ≤ 2 ^ 20 ∧ x.1 + x.2 + 28210 < 2 ^ 64)
    ∧ ¬ ((2 ^ 20 : ℕ) + x.2 + 40218 ≤ 2 ^ 20)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 0), ⟨rfl, rfl⟩, ⟨by norm_num, by norm_num⟩, jcRtL_fix⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
