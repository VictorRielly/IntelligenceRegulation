/-
Profile J v2 (D109), the census replay's query count at S (the reduction lane's item 1 of its census plan): **S's
recording pass and every replay sharing its prefix ask at most `1,353,577` queries, and OUT-C's opening replay offset
at S is `1,241,905`**.

* generic, at any leaf computation `lo` (`QLTree.LeafOC`): `prj_termTowerA` (the recording terminal tower at
  `auLeaf lo.oc` projects to the oracle-indexed terminal with the privacy lane's later chain `QLAuth.laterChainOC lo`),
  `termTowerA_bounded`, **`termOCHTA_bounded`** (`termBA lo.bd …`: the first rung's decode and replay, `12`, the cap,
  the later chain `chainB lo.bd`), **`blkOCJTA_bounded`** (block `j`'s recording computation, projected: `qbA lo.bd …`),
  **`vOCJsTGA_bounded`** (the recording single pass at `auLeaf lo.oc` with any decoders of the stated budgets);
* `inPreD_bounded` (any replay sharing the pass's prefix: the fresh transcript, the header, IN-C's position tag, decoder
  and `2 + inLen` operations, then the continuation);
* at S: `nBS_eq` (the cap `1551`), `slotsS_eq` (`jcSlotsB … 0 1551 = 7370`), `qdS_eq` (`12,100`), `qrS_eq` (`13,506`),
  `chainS_eq` (`10,083`), **`qbS_eq`** (each block's replay `47,742`), `frameS_eq` (`13·256 = 3,328`), `outNdS_eq`
  (OUT-C's decoder at a one-query leaf: `11,008`), `preS_eq` (the prefix `14,695`);
* **`vOCS_bounded`**: S's recording pass `SBHBr.vOCS` asks at most `qPreS = 1,353,577` queries once OUT-C's decoder
  asks at most `11,008` (the decoder is still a parameter of `vOCS`); **`PreOCS_bounded`**: the census replay
  `SBX.PreOCS kc` asks at most `14,695 + kB` for a continuation of budget `kB`; **`PreOCS_bounded_pass`**: at the
  pass's continuation budget `kBS = 1,338,882` it is `qPreS`;
* **`qPreS_le`**: `qPreS ≤ 2^25` (`FirstJointJT`'s replay budget, `CenOpAS.J7CenOpS.hqPre`);
* **`oOS_eq`**: OUT-C's opening replay offset `613 + Σ_{j<26} qb j` at S's block budget is `1,241,905`;
  **`oOS_fit`**: `oOS + 1 ≤ 44,781,429` (the own-query route's fit, `OpenCSJ.ocs_fix_own`); **`oOS_fix`**: there the
  fixed part is `7,196,669,830 ≤ 2^33` units; `qPreS_fit`: even the whole pass count fits (`qPreS + 1 ≤ 44,781,429`).

No premise carries a conclusion (`hO`, `hk` are the decoders' / continuation's budgets, facts of the computations
passed in). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot-budget split on a concrete schedule (`jcSlotsB` at a two-slot
fixture is its head sum plus `4` per empty slot, `fxSlots`), and the failure control `fxSlots_fail` (with one more
nonempty slot the count differs).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InNdSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpenCSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (Role BlockCfg BlockSrc FirstRungP LaterGeo SiteJ LaterP)
open ZK60.J.Blk (shpAV2 shpHV2 laterV2)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (laterChainOC laterChainOC_bounded chainB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstWB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_wBind prj_wLift prj_wOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermTowerOCHT jcTermOCHT blkOCJT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC jcDecTowerOC jcDecTowerOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcBindBlockOC_bounded jcContextOC
  jcContextOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOBind_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotB jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcBlkOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (prj_laterChainA firstOCTA decFrameOCA decFrameOCA_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (vSingOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (bounded_of_bindRet vSingOCF_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_bounded jcOpsN_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS nBS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS decOS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-! ## 1. The recording block computation at a leaf computation, projected, and its budget -/

section Blk

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {SrcC FP : Type}

/-- **The terminal part's budget at a leaf of `bd` queries**: the first rung's decode `qd`, `12`, the cap, the first
rung's replay `qr`, the privacy lane's later chain `chainB bd`. -/
def termBA (bd : ℕ) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ) : ℕ :=
  F.qd + 12 + nB j + F.qr + chainB bd cfg.later

/-- **The recording terminal tower at `auLeaf lo.oc`, projected**: the oracle-indexed terminal with the privacy lane's
later chain. -/
theorem prj_termTowerA (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    prj (jcTermTowerOCHT (auLeaf lo.oc) tags cfg F sc outer aRoot hRoot va vh bytes)
      = jcOBind (jcDecTowerOC cfg.later (F.dec sc aRoot hRoot) bytes) fun d =>
          jcOBind (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero) fun r =>
            (jcContextOC cfg.kOpen cfg.later r.2.1).bind fun cx =>
              jcOBind (F.rep sc cx r.2.2 aRoot hRoot d.1) fun b2 =>
                laterChainOC lo tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2 := by
  simp only [jcTermTowerOCHT, prj_wOBind, prj_wBind, prj_wLift, F.repT_prj, prj_laterChainA]

theorem termTowerA_bounded (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (prj (jcTermTowerOCHT (auLeaf lo.oc) tags cfg F sc outer aRoot hRoot va vh bytes)).Bounded
      (F.qd + ((8 + (va.length + vh.length)) + (4 + (F.qr + chainB lo.bd cfg.later)))) := by
  rw [prj_termTowerA]
  exact jcOBind_bounded (jcDecTowerOC_bounded cfg.later _ F.qd (F.dec_bd sc aRoot hRoot) bytes) fun d =>
    jcOBind_bounded (jcBindBlockOC_bounded (L := L) _ _ _ _ _ _ _) fun r =>
      OC.Bounded.bind (jcContextOC_bounded (L := L) _ _ _) fun cx =>
        jcOBind_bounded (F.rep_bd sc cx r.2.2 aRoot hRoot d.1) fun _ =>
          laterChainOC_bounded lo _ _ _ _ _ _

/-- **The recording terminal part at `auLeaf lo.oc`, projected, asks at most `termBA lo.bd …`.** -/
theorem termOCHTA_bounded (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    (prj (jcTermOCHT (auLeaf lo.oc) tags cfg F nB j fr sc tM)).Bounded (termBA lo.bd cfg F.toFirstOC nB j) := by
  unfold jcTermOCHT termBA
  split_ifs with hv
  · rw [prj_wBind]
    refine OC.Bounded.mono (OC.Bounded.bind (q := 0) (termTowerA_bounded lo tags cfg F sc.1 tM fr.1.aRoot
      fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])) fun o => trivial) ?_
    omega
  · trivial

/-- **S's per-block replay budget** at a leaf of `bd` queries: the two absorbs, the source part, the cap, the terminal
part `termBA bd`, the cap. -/
def qbA (bd : ℕ) (J : ℕ → JParams BlockSrc FP) (nB : ℕ → ℕ) (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (j : ℕ) :
    ℕ :=
  2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + (termBA bd cfg F nB j + (nB j + 0))))

/-- **Block `j`'s recording computation at `auLeaf lo.oc`, projected, asks at most `qbA lo.bd …`.** -/
theorem blkOCJTA_bounded (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t : Tr) :
    (prj (blkOCJT (auLeaf lo.oc) J bdig0 nB d0 tags cfg F j fr t)).Bounded (qbA lo.bd J nB cfg F.toFirstOC j) := by
  unfold blkOCJT
  rw [prj_jcBlkOCT J _ bdig0 nB _ _ (fun j fr sc t => prj (jcTermOCHT (auLeaf lo.oc) tags cfg F nB j fr sc t))
    (fun _ _ _ _ => rfl)]
  exact jcBlkOC_bounded J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) _ (fun j => 16 + jcSlotsB (J j).P 0 (nB j))
    (termBA lo.bd cfg F.toFirstOC nB) (fun j fr t => jcSrcOCs_bounded J nB d0 j fr t)
    (fun j fr sc t => termOCHTA_bounded lo tags cfg F nB j fr sc t) j fr t

/-- **The recording single pass at `auLeaf lo.oc`** asks at most the fresh transcript, the header, IN-C's position
tag, decoder (`bI`) and operations, every block's position tag, frame decoder (`bF j`) and replay (`qbA lo.bd …`),
OUT-C's position tag and decoder (`bO`). -/
theorem vOCJsTGA_bounded {PB : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (o0 : JOut) (segs : List (List UInt8))
    (bI bO : ℕ) (bF : ℕ → ℕ) (hI : ∀ r b s, (decIn r b s).Bounded bI)
    (hF : ∀ j r b q, (decF j r b q).Bounded (bF j)) (hO : ∀ r b q, (decOut r b q).Bounded bO) :
    (vOCJsTG (auLeaf lo.oc) domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).Bounded
      (1 + (hdr.length + (2 + (bI + ((2 + (jIncPart p).len)
        + (∑ j ∈ Finset.range blocks, (2 + (bF j + qbA lo.bd J nB cfg F.toFirstOC j)) + (2 + (bO + 0)))))))) := by
  refine bounded_of_bindRet _ (fun r => r.1) _ ?_
  unfold vOCJsTG
  rw [vSingOCT_proj decF posOC (blkOCJT (auLeaf lo.oc) J V.blockDigest nB d0 tags cfg F)
    (fun j fr t => prj (blkOCJT (auLeaf lo.oc) J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl)]
  refine bounded_of_bindRet _ (fun r => r.1) _ ?_
  rw [vSingOCF_proj]
  exact vSingOC_bounded domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
    decIn decF _ o0 blocks decOut 2 bI bO bF (qbA lo.bd J nB cfg F.toFirstOC) (fun t => posOC_bounded t) hI hF
    (fun j fr t => blkOCJTA_bounded lo J V.blockDigest nB d0 tags cfg F j fr t) hO segs

end Blk

/-! ## 2. A replay sharing the pass's prefix -/

section Pre

variable {L : ℕ} {Bytes InSeg : Type}

/-- **Any `inPreD` replay** asks at most the fresh transcript, the header, IN-C's position tag and decoder, IN-C's
`2 + inLen` operations and its continuation's budget. -/
theorem inPreD_bounded {β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β) (bP bI kB : ℕ)
    (hP : ∀ t, (posC t).Bounded bP) (hI : ∀ r b s, (decInC r b s).Bounded bI)
    (hk : ∀ t0 d x, (cont t0 d x).Bounded kB) :
    (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).Bounded
      (1 + (hdr.length + (bP + (bI + ((2 + inLen) + kB))))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  rcases segs[0]? with _ | raw0
  · trivial
  · refine OC.Bounded.bind (hP t0) fun p0 => OC.Bounded.bind (hI raw0 (st0 t0) p0) fun od => ?_
    rcases od with _ | d
    · trivial
    · exact OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => hk t0 d _

end Pre

/-! ## 3. S's numbers -/

section SlotSplit

/-- `jcSlotsB` over `n + m` slots splits at `n`. -/
theorem jcSlotsB_add (P : BlockParams) : ∀ (s n m : ℕ), jcSlotsB P s (n + m) = jcSlotsB P s n + jcSlotsB P (s + n) m
  | s, 0, m => by simp [jcSlotsB]
  | s, n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega, jcSlotsB, jcSlotsB, jcSlotsB_add P (s + 1) n m,
      show s + 1 + n = s + (n + 1) by omega]
    omega

/-- Past the schedule every slot costs the same `c`. -/
theorem jcSlotsB_const (P : BlockParams) (c : ℕ) : ∀ (s m : ℕ), (∀ i, s ≤ i → jcSlotB P i = c) →
    jcSlotsB P s m = c * m
  | s, 0, _ => by simp [jcSlotsB]
  | s, m + 1, h => by
    rw [jcSlotsB, h s le_rfl, jcSlotsB_const P c (s + 1) m (fun i hi => h i (by omega))]
    ring

/-- `jcSlotsB` is determined by the per-slot budgets. -/
theorem jcSlotsB_congr (P Q : BlockParams) (h : ∀ i, jcSlotB P i = jcSlotB Q i) :
    ∀ (s n : ℕ), jcSlotsB P s n = jcSlotsB Q s n
  | _, 0 => rfl
  | s, n + 1 => by rw [jcSlotsB, jcSlotsB, h s, jcSlotsB_congr P Q h (s + 1) n]

end SlotSplit

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The draws of S's block parameters are W16R2's. -/
theorem jpS_draws (s : ClsStmt Hdr) (k : ℕ) : (jpS cfg s k).P.draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  rw [SBPar.jpS_P]
  obtain ⟨Ly, Pb, e, _⟩ := SBPar.jPkR_cov2 lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening
    cfg.P₀.statement lrV2 k
  rw [e]
  rfl

theorem jpS_slots (s : ClsStmt Hdr) (k : ℕ) : (jpS cfg s k).P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := by
  rw [SBPar.jpS_P]
  exact SBPar.jPkR_slots lrV2 _ _ _ _ _ k

/-- **S's per-block cap is `1551`** (v1's: `16 + 1258 + (2·23 + 69) + (111 + (44 + 1)) + 6`). -/
theorem nBS_eq (sJ : ClsStmt Hdr) (k : ℕ) : nBS cfg sJ k = 1551 := by
  show 16 + defOff (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots.length
      + (2 * 23 + 69) + (sumFrom (jCntA k) 0 (jpS cfg sJ k).P.geom.slots.length
      + (sumFrom (jCntH k) 0 (jpS cfg sJ k).P.geom.slots.length + 1) + 6) = 1551
  rw [defOff_eq, jpS_draws, jpS_slots, InstGeo.w16shield_len, InstGeo.w16shield_defOff,
    (InstGeo.jcCnt_sums k).1, (InstGeo.jcCnt_sums k).2]

/-- W16R2's per-slot budget. -/
def slotBW (i : ℕ) : ℕ :=
  ZK60.Exec.Block.W16R2.shieldDraws i + 4
    + 2 * ((ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)).1
      + (ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)).2.1)

/-- W16R2's slot budgets as a recursion (`jcSlotsB`'s shape). -/
def slotsBW : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n + 1 => slotBW s + slotsBW (s + 1) n

theorem slotsBW_23 : slotsBW 0 23 = 1258 := by decide

theorem slotBW_tail (i : ℕ) (hi : 23 ≤ i) : slotBW i = 4 := by
  have h1 : ZK60.Exec.Block.W16R2.shieldDraws i = 0 := by
    unfold ZK60.Exec.Block.W16R2.shieldDraws
    rw [List.getD_eq_default _ _ (by simp [ZK60.Exec.Block.W16R2.shieldDrawList]; omega)]
  have h2 : ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) = (0, 0, 0) :=
    List.getD_eq_default _ _ (by rw [InstGeo.w16shield_len]; omega)
  simp only [slotBW, h1, h2]

theorem jpS_slotB (s : ClsStmt Hdr) (k i : ℕ) : jcSlotB (jpS cfg s k).P i = slotBW i := by
  unfold jcSlotB slotBW slotShape
  rw [jpS_draws, jpS_slots]

theorem slotsBW_eq (sJ : ClsStmt Hdr) (k : ℕ) : ∀ (s n : ℕ), slotsBW s n = jcSlotsB (jpS cfg sJ k).P s n := by
  intro s n
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [slotsBW, jcSlotsB, ih, jpS_slotB]

/-- **S's slot budget at the cap: `7,370`** (`1,258` over the 23 slots, `4` over each of the `1,528` empty ones). -/
theorem slotsS_eq (sJ : ClsStmt Hdr) (k : ℕ) : jcSlotsB (jpS cfg sJ k).P 0 1551 = 7370 := by
  have hc : ∀ i, 23 ≤ i → jcSlotB (jpS cfg sJ k).P i = 4 := fun i hi => by rw [jpS_slotB, slotBW_tail i hi]
  have h23 : jcSlotsB (jpS cfg sJ k).P 0 23 = 1258 := by
    rw [← slotsBW_eq cfg sJ k, slotsBW_23]
  rw [show (1551 : ℕ) = 23 + 1528 from rfl, jcSlotsB_add, h23, jcSlotsB_const _ 4 (0 + 23) 1528 hc]

/-- S's first rung decodes with at most `12,100` queries. -/
theorem qdS_eq {L : ℕ} (V : PublicInstance PB) : (firstOCTA (lrV2OC (L := L)) V).qd = 12100 := by
  show firstWB 1 (blockFirstGeometry V.blockKey V.nttLog) = 12100
  rfl

/-- The first-rung replay budget at the installed /2 geometry (closed). -/
theorem qrW : firstRepB 1 (⟨shpAV2, shpHV2, laterV2.w2⟩ : ZK60.B6b.TowerExec.FirstGeo) = 13506 := by decide +kernel

/-- The later chain's budget at the installed /2 geometry (closed). -/
theorem chainW : chainB 1 laterV2 = 10083 := by decide +kernel

/-- S's first rung replays with at most `13,506` queries. -/
theorem qrS_eq {L : ℕ} (V : PublicInstance PB) : (firstOCTA (lrV2OC (L := L)) V).qr = 13506 := qrW

/-- S's later chain asks at most `10,083` queries. -/
theorem chainS_eq (kOpen : Dig) (nttLog : ℕ) : chainB 1 (jCfgV2 kOpen nttLog).later = 10083 := chainW

/-- **S's per-block replay: `47,742` queries** (`2 + (16 + 7,370) + 1,551 + (12,100 + 12 + 1,551 + 13,506 + 10,083) +
1,551`). -/
theorem qbS_eq (sJ : ClsStmt Hdr) {L : ℕ} (V : PublicInstance PB) (kOpen : Dig) (nttLog j : ℕ) :
    qbA 1 (jpS cfg sJ) (nBS cfg sJ) (jCfgV2 kOpen nttLog) (firstOCTA (lrV2OC (L := L)) V).toFirstOC j = 47742 := by
  unfold qbA termBA
  rw [nBS_eq, slotsS_eq, qdS_eq, qrS_eq, chainS_eq]

/-- **S's block-frame decoder: `13·256 = 3,328` queries** (one leaf query per mask column). -/
theorem frameS_eq (s : ClsStmt Hdr) {L : ℕ} (k : ℕ) :
    ((lrV2OC (L := L)).bd + (BlockWire.maskColumns ((cfg.pubAt s).blocksAt k).P.geom).depth)
      * (BlockWire.maskColumns ((cfg.pubAt s).blocksAt k).P.geom).count = 3328 := by
  have hP : ((cfg.pubAt s).blocksAt k).P = (jpS cfg s k).P := rfl
  rw [hP, SBPar.jpS_P, SBPar.jPkR_geomV1]
  obtain ⟨Ly, Pb, e⟩ := jPk_cov cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k
  rw [e]
  rfl

/-- OUT-C's retained group `i` at a leaf of `bd` queries (`DecIO.outB`'s twin; `outB = outBR 2`). -/
def outBR (bd : ℕ) (g : StageGeom) (i : ℕ) : ℕ :=
  match RetainedFrontier.outColumns g i with
  | some d => (bd + d.depth) * d.count
  | none => 0

theorem outBR_two (g : StageGeom) (i : ℕ) : outBR 2 g i = DecIO.outB g i := rfl

/-- S's OUT-C geometry: the stage `Dim` and the mask columns. -/
theorem gOutS (s : ClsStmt Hdr) : (gOut (cfg.pubAt s)).g.blk = shdP_stgDim
    ∧ (gOut (cfg.pubAt s)).g.maskChecks = 256 ∧ (gOut (cfg.pubAt s)).g.maskPath = 12 := ⟨rfl, rfl, rfl⟩

/-- **OUT-C's decoder at S at a one-query leaf: `11,008` queries** (`M`: `13·256`; `A`, `H`: `15·256` each). -/
theorem outNdS_eq (s : ClsStmt Hdr) : ∑ j ∈ Finset.range 3, outBR 1 (gOut (cfg.pubAt s)) j = 11008 := by
  obtain ⟨h1, h2, h3⟩ := gOutS cfg s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, outBR, RetainedFrontier.outColumns, h1, h2, h3,
    shdP_stgDim]

/-- At v1's two-query leaf the same groups cost `11,776` (failure control: the count depends on the leaf). -/
theorem outNdS_two (s : ClsStmt Hdr) : ∑ j ∈ Finset.range 3, outBR 2 (gOut (cfg.pubAt s)) j = 11776 := by
  obtain ⟨h1, h2, h3⟩ := gOutS cfg s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, outBR, RetainedFrontier.outColumns, h1, h2, h3,
    shdP_stgDim]

/-- The header and IN-C's operations at S: `1 + (8 + (2 + 602))`. -/
theorem preLenS (s : ClsStmt Hdr) :
    (clsHdrOf cfg.hw s).length = 8 ∧ (jIncPart (pDS cfg)).len = 602 := by
  have h := InNdSJ.jIncLen_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow
  exact ⟨by rw [clsHdrOf, clsHdrOps_length], h⟩

/-- **THE REPLAY COUNT AT S**: `1 + (8 + (2 + (14,080 + (604 + (26·(2 + 3,328 + 47,742) + (2 + 11,008)))))) =
1,353,577`. -/
def qPreS : ℕ := 1353577

/-- The continuation's budget of S's pass after the prefix: the 26 blocks and OUT-C. -/
def kBS : ℕ := 26 * (2 + (3328 + 47742)) + (2 + (11008 + 0))

theorem kBS_eq : kBS = 1338882 := rfl

theorem preS_eq : 1 + (8 + (2 + (14080 + ((2 + 602) + kBS)))) = qPreS := rfl

/-- **`qPre ≤ 2^25`** (`FirstJointJT`'s replay budget, `J7CenOpS.hqPre`). -/
theorem qPreS_le : qPreS ≤ 2 ^ 25 := by unfold qPreS; norm_num

/-- **S's recording pass asks at most `qPreS = 1,353,577` queries**, once OUT-C's decoder (a parameter of `vOCS`) asks
at most `11,008` (`outNdS_eq`: the one-query leaf's count at S's OUT-C geometry). -/
theorem vOCS_bounded (Lq : ℕ) (sJ : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (b : ClsStmt Hdr × JFrames)
    (hO : ∀ r x y, (decOut b.1 r x y).Bounded 11008) :
    (vOCS Lq cfg sJ decOut d0 o0 b).Bounded qPreS := by
  unfold vOCS
  refine (vOCJsTGA_bounded lrV2OC _ _ _ _ _ _ _ (decOS Lq cfg b.1) _ (decOut b.1) _ _ _ _ _
    (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2 14080 11008 (fun _ => 3328)
    (fun r x y => decOS_bounded Lq cfg b.1 r x y)
    (fun j r x y => (decFrameOCA_bounded lrV2OC (cfg.pubAt b.1) j r x y).mono (le_of_eq (frameS_eq cfg b.1 j)))
    hO).mono (le_of_eq ?_)
  rw [(preLenS cfg b.1).1, (preLenS cfg b.1).2, ← preS_eq]
  have hq : ∀ j ∈ Finset.range blocks, (2 + (3328 + qbA 1 (jpS cfg sJ) (nBS cfg sJ)
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt b.1)).toFirstOC j))
      = 2 + (3328 + 47742) := fun j _ => by rw [qbS_eq]
  have hbd : (lrV2OC (L := Lq)).bd = 1 := rfl
  rw [hbd, Finset.sum_congr rfl hq, Finset.sum_const, Finset.card_range, smul_eq_mul,
    show blocks = 26 from rfl]
  unfold kBS
  rfl

/-- **THE CENSUS REPLAY `SBX.PreOCS kc` AT S**: for a continuation of budget `kB`, at most `14,695 + kB` queries. -/
theorem PreOCS_bounded (Lq : ℕ)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP))
    (kB : ℕ) (hk : ∀ b t0 d x, (kc b t0 d x).Bounded kB) (b : ClsStmt Hdr × JFrames) :
    (PreOCS Lq cfg kc b).Bounded (14695 + kB) := by
  unfold PreOCS
  refine (inPreD_bounded _ _ _ _ _ _ _ posOC (decOS Lq cfg b.1) b.2 none _ 2 14080 kB (fun t => posOC_bounded t)
    (fun r x y => decOS_bounded Lq cfg b.1 r x y)
    (fun t0 d x => by
      refine OC.Bounded.mono (OC.Bounded.bind (q := 0) (hk b t0 d x) fun _ => ?_) (by omega)
      exact trivial)).mono (le_of_eq ?_)
  rw [(preLenS cfg b.1).1, (preLenS cfg b.1).2]
  omega

/-- **At the pass's continuation budget (`kBS`: the 26 blocks and OUT-C) the census replay asks at most `qPreS`
queries, and `qPreS ≤ 2^25`.** -/
theorem PreOCS_bounded_pass (Lq : ℕ)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP))
    (hk : ∀ b t0 d x, (kc b t0 d x).Bounded kBS) (b : ClsStmt Hdr × JFrames) :
    (PreOCS Lq cfg kc b).Bounded qPreS ∧ qPreS ≤ 2 ^ 25 :=
  ⟨by rw [← preS_eq]; exact (PreOCS_bounded cfg Lq kc kBS hk b).mono (le_of_eq (by rfl)), qPreS_le⟩

/-- **OUT-C's opening replay offset at S**: `613 + Σ_{j<26} qb j` at S's block replay is `1,241,905`. -/
theorem oOS_eq (sJ : ClsStmt Hdr) {L : ℕ} (V : PublicInstance PB) (kOpen : Dig) (nttLog : ℕ) :
    613 + ∑ j ∈ Finset.range blocks,
      qbA 1 (jpS cfg sJ) (nBS cfg sJ) (jCfgV2 kOpen nttLog) (firstOCTA (lrV2OC (L := L)) V).toFirstOC j = 1241905 := by
  rw [Finset.sum_congr rfl (fun j _ => qbS_eq cfg sJ V kOpen nttLog j), Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  rfl

end AtS

/-! ## 4. The fits -/

section Fit

open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocsBase ocs_fix_own)

/-- **`oO + 1 ≤ 44,781,429`** at S's offset. -/
theorem oOS_fit : 1241905 + 1 ≤ 44781429 := by norm_num

/-- Even the whole pass count fits. -/
theorem qPreS_fit : qPreS + 1 ≤ 44781429 := by unfold qPreS; norm_num

/-- **The own-query route's fixed part at S's offset: `7,196,669,830 ≤ 2^33` units** (about `2^-95.25`). -/
theorem oOS_fix : ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) = 7196669830
    ∧ ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) ≤ 2 ^ 33 :=
  ⟨by unfold ocsBase; rfl, (ocs_fix_own 1241905).mpr oOS_fit⟩

end Fit

/-! ## Non-vacuity -/

section NonVac

/-- The W16R2 slot budgets over the first 25 slots: the 23 scheduled ones and two empty ones at `4` each. -/
theorem fxSlots : slotsBW 0 25 = 1258 + 4 * 2 := by decide

/-- Failure control: at the 23 scheduled slots alone the count is not the 25-slot count. -/
theorem fxSlots_fail : slotsBW 0 23 ≠ slotsBW 0 25 := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := slotsBW 0 25 = 1258 + 4 * 2 ∧ qPreS ≤ 2 ^ 25
  honestAccepts _ := slotsBW 0 23 ≠ slotsBW 0 25 ∧ ¬ (qPreS ≤ 2 ^ 20)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxSlots, qPreS_le⟩, fxSlots_fail, by unfold qPreS; norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS
