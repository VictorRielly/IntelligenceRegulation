/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 2 (profile J, `w16b6j-dev-v1`): **the stage bounds
at J's installed stage verifiers, with the stage numbers DISCHARGED**.

J's run object (`JRunInst.jRtInst`) takes its IN-C and OUT-C verifiers `Vi`, `Vo` as parameters. The installed ones
are W16R2's (U1's run of record, `RunStgShieldU1Run.lean`'s `ViU`, `FoU`): IN-C `shdP_incV tag Rp embDigest
(embFoldL Rp.inp) bInRow` (`jcsViJ`) with the concrete embedding fold, OUT-C `shdU1_outcV tag Rp wDigest bOutRow b`
(`jcsVoJ`) at verdict `b`. J's blocks are the closure endpoint's (`RunBrM4H.jrun_knowledge_4bNHM`): `jInstJ …`,
`jCfgV2 kOpen nttLog`, the oracle-indexed first rung `F.fH`, `M`'s size `23`, the replay's block computation
`jcBlkJH …` with budget `jcQbJH …` (`jcBlkJH_bounded`, `jcInst_blkRepH`).

* **`jcsj_hIn`**: the endpoint's `hIn` (`RunAcc ∧ CensusOK (ev := jcsEv, X := jcX4) ∧ ¬ jcsInRel …`) at J's
  installed IN-C, `≤ εInOpen + slot + define-draw + LogUp` (`ComposeI.jcsci_inc_bound` lifted by
  `EndH.jcsst_hIn_of`). DISCHARGED here (W16R2's instance lemmas, `RunShieldInstP`, `RunStgShieldIncNum`,
  `RunStgShieldIncLay`, `RunStgShieldEmbFold`, `RunStgShieldLuRd`): `hm`, `hPin`, `hgt`, `hgeom`, `hgeomLI`
  (from the registered contract `shdP_Iin`), `h3`, `hd0`-`hd2`, `hN`, `hN64`, `hdeg` (`dmax = 4`), `hti`, `hvoc`,
  `htB`, `hbIn`, `hGb`, `hlt`, `hlt12`, `hlc`, `hbos`, `hkap`, `hns`, `hEmb` (`embFoldL_hEmb`), `hvP`, `hV`, `htok`,
  `hcq`, `hbosP`, `hTP`, `hkP`, `hep`, `hpow`, `hlw8`, `he` (`emax = 2`), `Epad`/`hE` (`shdEpad`), `hrA` (`rA = 41`),
  the block facts (`hblkB`, `hblk`) and `hcanT` (from J's IN-C decoder `jDecIn`, `RunRd.jcsr_canon_in`).
  NAMED: `hopen` (`JcsOpenBndIn`, the opening lane's), `hcl` (`CloseIn`, ruling (c)), `hPV : Rp.inp.Valid`,
  `hVV : Rp.inp.V = 131072` (W16R2's interim L63-7), the run's decoder equations `hRi` / `hRd` / `hRs` (the instance's
  definition, as at the endpoint), `hhdr`, `hin` (`rfl` at `jRtInst`), `hn0`, the budget `hq`, `hℓ`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.EndH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
import ZK60Formal.RunStgShieldEmbFold
import ZK60Formal.RunStgShieldIncNum
import ZK60Formal.RunStgShieldIncLay
import ZK60Formal.RunStgShieldLuRd
import ZK60Formal.RunStgShieldOutDoomC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH (jcBlkJH jcQbJH jcBlkJH_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH (jcInst_blkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jcInst_hfitBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcInst_hPm)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO jcspo_canon_out)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO (jcsc_outc_bound)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_canon_in)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI (jcsci_inc_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.EndH (jcsst_hIn_of jcsst_hOut_of)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open scoped ENNReal

/-! ## 1. J's installed stage verifiers -/

/-- **J's installed IN-C verifier**: W16R2's registered IN-C (`shdP_incV`) with the concrete embedding fold. -/
abbrev jcsViJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) : IncV :=
  shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow

/-- **J's installed OUT-C verifier at verdict `b`**: W16R2's (U1's) registered OUT-C (`shdU1_outcV`). -/
abbrev jcsVoJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow b : ℕ) : OutcV :=
  shdU1_outcV tag Rp wDigest bOutRow b

/-! ## 2. IN-C's numbers at the installed verifier -/

section NumI

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)

/-- IN-C's slot degrees are at most `4` (the reference slots `(8,1,3), (12,1,4), (17,1,4), (12,1,2)`). -/
theorem jcsj_inc_deg : ∀ k, k < (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow).geom.slots.length →
    (slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 < gP
      ∧ (slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 ≤ 4 := by
  have hsl := shdP_P0in_slots tag Rp embDigest (embFoldL Rp.inp) bInRow
  have h4 : ∀ k, k < (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow).geom.slots.length →
      (slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 ≤ 4 := by
    intro k hk
    rw [hsl] at hk
    simp only [slotShape, hsl]
    revert k hk
    decide
  intro k hk
  exact ⟨lt_of_le_of_lt (h4 k hk) (by norm_num [gP]), h4 k hk⟩

/-- IN-C's input endpoint has `256 = 2^8` words. -/
theorem jcsj_inc_ep : clog2 (jcsViJ tag Rp embDigest bInRow).pub.inEpWords = 8 := by
  show clog2 (shdP_incPub Rp embDigest (embFoldL Rp.inp)).inEpWords = 8
  rw [(shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.1, shdP_clog2_256]

end NumI

/-! ## 3. `hIn` at J's installed IN-C -/

section HIn

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJp" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **`hIn` AT J'S INSTALLED IN-C** (the closure endpoint's exact premise, `InSat` IN-C's relation at `jcX4`,
`ev := jcsEv`): every stage number of `jcsci_inc_bound` discharged at `jcsViJ`; the module header lists what stays
named. -/
theorem jcsj_hIn (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (hVV : Rp.inp.V = 131072)
    (embDigest : Dig) (bInRow : ℕ) (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => jcsViJ tag Rp embDigest bInRow) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (n0 rH S : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) p) StageSeg Blk
      WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) p) StageSeg Blk
      WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg (jcsViJ tag Rp embDigest bInRow) p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData (jcsViJ tag Rp embDigest bInRow) cx0 seg.1)))
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20)
    -- the run's components (the endpoint's)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0)
    (hRi : ∀ G, (R G).decodeIn
      = jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (q ℓ : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q)
    (hℓ : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓ)
    -- IN-C's opening facts (the opening lane's `jso_bndI`) and the input commitment's closeness (ruling (c)): NAMED
    (εInOpen : ℝ≥0∞)
    (hopen : JcsOpenBndIn U tag h64 key domain hs hL s (jcsViJ tag Rp embDigest bInRow) (Rt.hdr.length + 4)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
        (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming)
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 0))
      (fun o : JOut => o.1.1) εInOpen)
    (hcl : ∀ G : QB L → Dig,
      let C := shdP_cin Hdr tag
      let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0
          (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv G) s
      CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops)) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
          (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
          (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot Vo)
          (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) U jcsEv
          (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0
            (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv E R) G
      ∧ ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJp tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0
              (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv G)
              j.val) 768).1
          ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0
          (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv E R) G)
      ≤ (εInOpen
          + ((((q + ℓ + 1) * 4 : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
        + (((((q * 2
              + sqND (stgDefsV (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) 15 (Rt.hdr.length + 4)
                  (Block.absOfC (chainEncB key domain hs L hL))
                (sshΦIC U hbij tag h64 (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow)
                  (jcsViJ tag Rp embDigest bInRow) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e
                  41 rH (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI)) : ℕ)
                : ℝ≥0∞)
              / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
          + ((((q * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K
              * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)) := by
  have hlogs := shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)
  have hlay := shdP_incPub_lay Rp embDigest (embFoldL Rp.inp)
  have hep8 := jcsj_inc_ep tag Rp embDigest bInRow
  have hb := jcsci_inc_bound (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims)
    (JointProof := JointProof) (E := E) (R := R) (JT := JT)
    (J := jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (tags := tags)
    (cfg := jCfgV2 kOpen nttLog) (fH := F.fH) (l := l)
    U hU hK2 hbij key domain hs hL hL20 hL64 tag h64 Rp hPV
    (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) (jcsViJ tag Rp embDigest bInRow) p cx0 epRoot Vo
    (shdEpad Rp.inp) (shdEpad_hE Rp.inp) n0 41 rH S rfl xJ (fun _ _ => 0) Rt hw s hhdr hin
    hlogs.2.2.2.2
    (fun cx => shdP_hPin (Hdr := Unit) tag Rp embDigest (embFoldL Rp.inp) bInRow () cx)
    (fun _ => (shdP_Iin (Hdr := Unit) L hL20 tag Rp embDigest (embFoldL Rp.inp) bInRow).hgt ())
    (fun _ k hk => ((shdP_Iin (Hdr := Unit) L hL20 tag Rp embDigest (embFoldL Rp.inp) bInRow).hgeomL () _ k hk).1)
    (fun _ k hk => ((shdP_Iin (Hdr := Unit) L hL20 tag Rp embDigest (embFoldL Rp.inp) bInRow).hgeomL () _ k hk).2)
    (by rw [shdP_P0in_slots tag Rp embDigest (embFoldL Rp.inp) bInRow]; decide)
    (by show 0 < clog2 (jcsViJ tag Rp embDigest bInRow).pub.inEpWords; rw [hep8]; norm_num)
    (shdN_d1 tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdN_d2 tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdP_hNin tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdP_hN64I tag Rp embDigest (embFoldL Rp.inp) bInRow)
    4 (jcsj_inc_deg tag Rp embDigest bInRow)
    (shdN_ti tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdN_voc tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_tB tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdN_bIn tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_Gb tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdN_lt tag Rp embDigest (embFoldL Rp.inp) bInRow) rfl
    (shdN_lc tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_bos tag Rp embDigest (embFoldL Rp.inp) bInRow hPV) (shdN_kap tag Rp embDigest (embFoldL Rp.inp) bInRow hPV)
    rfl hVV (embFoldL_hEmb U hU Rp.inp hPV)
    (shdN_v tag Rp embDigest (embFoldL Rp.inp) bInRow hVV) (by rw [hVV]; norm_num) rfl
    (shdN_cq tag Rp embDigest (embFoldL Rp.inp) bInRow) rfl hlay.2.2.2.1 hlay.2.2.2.2.1 rfl
    (by rw [hep8]; show 2 ^ 8 = (shdP_incPub Rp embDigest (embFoldL Rp.inp)).inEpWords; rw [hlogs.2.2.1]; norm_num)
    hep8
    hn0 2 (fun k _ => by rcases k with _ | _ | _ | k <;> simp [sshDgI, sshDegI])
    (fun _ => 23) stmtD0 hsd bdig0 hbd st0 pos0 hst hpos
    (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) hRi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    o0 Adv qa hAdv
    (fun G T => jcsr_canon_in (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming
      (hRi G) T)
    q ℓ hq hℓ εInOpen hopen
  exact jcsst_hIn_of U hU key domain hs hL tag h64 Rp (jcsViJ tag Rp embDigest bInRow) p epRoot Vo xJ (fun _ _ => 0)
    Rt s stmtD0 st0 pos0
    (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv _ hcl hb

end HIn

/-! ## 4. OUT-C's numbers at the installed verifier -/

section NumO

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ)

/-- OUT-C's slot degrees are at most `5` (the reference slots of `shdU1_P0out_slots`). -/
theorem jcsj_outc_deg : ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
    (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 < gP
      ∧ (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 ≤ 5 := by
  have hsl := shdU1_P0out_slots tag Rp wDigest bOutRow
  have h5 : ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
      (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 ≤ 5 := by
    intro k hk
    rw [hsl] at hk
    simp only [slotShape, hsl]
    revert k hk
    decide
  intro k hk
  exact ⟨lt_of_le_of_lt (h5 k hk) (by norm_num [gP]), h5 k hk⟩

/-- J's installed OUT-C decoder geometry (`OutWire.jOutStageGeom` at the registered public data, `bLogN = 14`, the
stage `Dim`) is the installed OUT-C verifier's at every verdict. -/
theorem jcsj_outGeom (b : ℕ) :
    (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim).g = (jcsVoJ tag Rp wDigest bOutRow b).bp.geom := rfl

end NumO

/-! ## 5. `hOut` at J's installed OUT-C -/

section HOut

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP InSegT Blk WideClaims : Type}

/-- **`hOut` AT J'S INSTALLED OUT-C** (the closure endpoint's exact premise, `OutSat` OUT-C's relation at `jcX4`,
verdict `b`, `ev := jcsEv`): every stage number of `jcsc_outc_bound` discharged at `jcsVoJ … b`; `hcanT`/`hshT` from
J's OUT-C decoder (`decodeJointOutBytes`, `RunPvO.jcspo_canon_out`), `hfitT` (`jcInst_hfitBH`), `hPm`, `hgeom`,
`hdecS`, `hdefA`, `hdefH` (the closure lane's block lemmas). NAMED: `hopen` (`JcsOpenBndOut`), premise (d) `hb`,
`hPvO : Rp.out.Valid`, the decoder equations, `hn0`, the budget. -/
theorem jcsj_hOut (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPvO : Rp.out.Valid)
    (wDigest : Dig) (bOutRow b : ℕ) (hb : b ≤ 1) (Vi : IncV) (p : RtPart) (epRoot : Dig)
    (n0 rH S : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims (List UInt8))}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims (List UInt8))}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b)))
    (hn0 : n0 ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
      kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + 8)
    -- the run's components (the endpoint's)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2)
    (Jg : JointGeo) (expandO : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (hRo : ∀ G, (R G).decodeOut
      = decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (q ℓ : ℕ) (hq : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))) ≤ q)
    (hℓ : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen (jcsVoJ tag Rp wDigest bOutRow b).bp 0 (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.slots ≤ ℓ)
    -- OUT-C's opening facts: NAMED (ruling 2026-12-05T04:26:30Z; the opening lane's OUT-C discharge)
    (εOutOpen : ℝ≥0∞)
    (hopen : JcsOpenBndOut U tag h64 key domain hs hL (jcsVoJ tag Rp wDigest bOutRow b)
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
        (decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
        (jcsVoJ tag Rp wDigest bOutRow b) ZK60.J.blocks)) (fun o : List Op => o) εOutOpen) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
          (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
          (fun G => jStageStepsS (liftH G) Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
          (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) U jcsEv
          (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
      ∧ ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G)
      ≤ (εOutOpen
          + ((((q + ℓ + 1) * 5 : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
        + (((((q * 12
              + sqND (stgDefsV (shdU1_P0out tag Rp wDigest bOutRow) 2
                  (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
                    kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2)
                  (Block.absOfC (chainEncB key domain hs L hL))
                (sshΦO U hbij tag h64 (shdU1_P0out tag Rp wDigest bOutRow) (fun _ => jcsVoJ tag Rp wDigest bOutRow b) n0
                  (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
                    kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2) ogStage.lc
                  ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO)) : ℕ) : ℝ≥0∞)
              / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
          + ((((q * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K
              * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)) := by
  have hlogs := shdP_outcPub_logs Rp wDigest
  have hOo := shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow
  have hgtO : (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim).g.slots.length
      = (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim).g.terms.length := by
    rw [jcsj_outGeom tag Rp wDigest bOutRow b]
    exact hOo.hgt () b
  have hbd' := jcsc_outc_bound (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims)
    (JointProof := List UInt8) (E := E) (R := R) (JT := JT)
    (J := jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (tags := tags)
    (cfg := jCfgV2 kOpen nttLog) (fH := F.fH) (l := l)
    U hU hK2 hbij key domain hs hL hL20 hL64 tag h64 (shdP_outcPub Rp wDigest)
    (shdU1_P0out tag Rp wDigest bOutRow) Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b) b n0 76 rH S
    xJ (fun _ _ => 0) rfl
    (shdU1_hPout (Hdr := Unit) tag Rp wDigest bOutRow () b) (hOo.hgt () b)
    (fun k hk => (hOo.hgeomL () b k hk).1) (fun k hk => (hOo.hgeomL () b k hk).2)
    (by rw [shdU1_P0out_slots tag Rp wDigest bOutRow]; decide)
    (shdU1_hNout tag Rp wDigest bOutRow) (shdU1_hN64O tag Rp wDigest bOutRow)
    5 (jcsj_outc_deg tag Rp wDigest bOutRow) rfl rfl
    hlogs.1 hlogs.2.1 hlogs.2.2.1 hlogs.2.2.2
    (shdP_outc_lift tag Rp wDigest bOutRow b) (shdP_outc_tB tag Rp wDigest bOutRow b)
    (shdP_outc_bo tag Rp wDigest bOutRow b) rfl
    (shdN_lt tag Rp wDigest (embFoldL Rp.inp) 0) rfl (by show 0 < 12; omega)
    hlogs.1 hlogs.2.1 hlogs.2.2.1 rfl
    Rp hPvO hb rfl rfl rfl rfl rfl
    (by show shieldS0.d ≤ (shdP_wDelta Rp.out.wΔ).length; rw [shdP_wDelta_length]; rfl)
    (fun i => shdP_wDelta_getD Rp.out.wΔ i.val i.isLt) rfl rfl rfl rfl
    Rt (fun _ => tag) (fun _ => 23)
    (fun k => jcInst_hPm tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (fun k i hi => jPk_hgeom tag ioIn ioOut checkOpening Rp k i hi)
    (fun G k raw b p fr fin h => by
      rw [hRd G] at h
      exact jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
        (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _ h)
    jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    hn0 12 (fun k _ => by rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [sshDgO, sshDegO])
    stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    (decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO) hRo
    Adv qa hAdv
    (fun G T j hj => jcInst_hfitBH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 hL20
      (F.fH (liftH G)) lim mLim expand maxTower R hRd G (T.blk j hj) (fun _ => 23))
    (fun G T => (jcspo_canon_out _ Jg expandO hgtO (hRo G) T).1)
    (fun G T => by
      have h := (jcspo_canon_out _ Jg expandO hgtO (hRo G) T).2
      rw [jcsj_outGeom tag Rp wDigest bOutRow b] at h
      exact h)
    q ℓ hq hℓ εOutOpen hopen
  exact jcsst_hOut_of U hU key domain hs hL Rp b Vi p epRoot (jcsVoJ tag Rp wDigest bOutRow b) xJ (fun _ _ => 0)
    Rt stmtD0 st0 pos0 decIn0 Adv _ hbd'

end HOut

/-! ## 6. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- **Fixture**: at `q + ℓ + 1 = 2^64` the three leading terms of `jcsj_hIn`'s bound at the installed numbers
(`dmax = 4`, `emax = 2`, LogUp `2^64·2^19 + 15·2^19`) and of `jcsj_hOut`'s (`dmax = 5`, `emax = 12`, LogUp
`2^64·2^16 + 2·2^16`) sum below `1`. -/
theorem jcsj_lead_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * 4 + 2 ^ 64 * 2 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K < 1)
      ∧ (((2 ^ 64 * 5 + 2 ^ 64 * 12 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K < 1) := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · have hK : 2 ^ 64 * 4 + 2 ^ 64 * 2 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) < Fintype.card K := by
      rw [hcard, hgP]
      unfold gP shdP_eI
      norm_num
    rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hK
  · have hK : 2 ^ 64 * 5 + 2 ^ 64 * 12 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) < Fintype.card K := by
      rw [hcard, hgP]
      unfold gP shdP_eO
      norm_num
    rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hK

/-- **Failure fixture of premise (d)**: verdict `2` violates `hb` (it is not vacuous); verdict `0` meets it. -/
theorem jcsj_hb_fix : (0 : ℕ) ≤ 1 ∧ ¬ (2 : ℕ) ≤ 1 := by decide

/-- The component's non-vacuity (gate convention): the doom conjuncts of `jcsj_hIn`'s slot and LogUp events have
members at concrete instances (`RunSl.jcsf_sl_doom_fix`, `RunFS.jcsf_lk_doom_fix`), the leading terms of both
installed bounds evaluate below `1` (`jcsj_lead_lt_one`), and premise (d) holds at `b = 0` and fails at `b = 2`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 15 0 (2 ^ 19) (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.1 x.2 []
    ∧ ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x.2 []
  honestAccepts _ := (∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
      (((2 ^ 64 * 4 + 2 ^ 64 * 2 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K < 1)
        ∧ (((2 ^ 64 * 5 + 2 ^ 64 * 12 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K < 1))
    ∧ ((0 : ℕ) ≤ 1 ∧ ¬ (2 : ℕ) ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), ⟨jcsf_lk_doom_fix 15 0 (2 ^ 19) [] [], jcsf_sl_doom_fix []⟩,
    fun K _ _ _ hK2 => jcsj_lead_lt_one (K := K) hK2, jcsj_hb_fix⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ
