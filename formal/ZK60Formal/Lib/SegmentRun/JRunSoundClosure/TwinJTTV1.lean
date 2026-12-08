/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108): **the generic bundle at J v1 reproduces `TwinJTB`**.

* `cenJ_le`: J v1's census data `CenDataJT.J7CensusT` bounds the census term by `RunG.εCenJ qa`
  (`KnowJT.jcs_census_bound_J7_tight` with the later rungs' units `ConstJT.laterJ_units`, side event `0`);
* **`ofTB`**: a `TwinJTB.J7FixedStmtVerifyDataTB` IS a `TwinJTT.J7FixedStmtVerifyDataTT` at J v1's installed records
  (`iEH (entryAt …)`, `iR (cfg.pubAt s) d.Ic`, `iB`, `iI`, `iBT`, `iJT`) and the pass `vOCJsF`, with `bV := bVJ …`,
  `hposN`/`hrep` ported through `VLogF.vOCJsF_log` (no field restated, no whole-run `rfl`);
* **`jDeployed_verifyH_closed_TTv1_le`**: `TwinJTB.jDeployed_verifyH_closed_JTB_le`'s statement, proved through the
  generic chain (`TwinJTT.jrunTT_le_εJB`, acceptance link `WireVerifyH.verifyReceiptH_adapt`, census `cenJ_le`): the
  same constant `ConstJB.εJB 3909225842 qa`.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RunG`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTV1

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
  (JDeployedConfig jDeployedShieldProtocol)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH verifyReceiptH_adapt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (posN_port hrep_port)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (vOCJsF_log vOCJsF_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ laterJ_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.CenDataJT (J7CensusT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT (jcs_census_bound_J7_tight)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTB (J7FixedStmtVerifyDataTB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTT (J7FixedStmtVerifyDataTT jrunTT_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Circuit (GF gP)

/-! ## 1. J v1's census term -/

section Cen

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ}

open Classical in
/-- **J v1's census term is at most `εCenJ qa`** (`jcs_census_bound_J7_tight` at the census data, later rungs'
units `laterJ_units`, side event `0`). -/
theorem cenJ_le {K' : Type} [Field K'] [Fintype K'] [Algebra GF K'] (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (hcardK : Fintype.card K' = gP ^ 2) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii ZK60.B6b.TowerExec.jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p) (hEv : ∀ G, (iR V Ic G).evalClaims = jEvalClaims)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
    (c : J7CensusT L U hbij h64 hLJ key domain hL V base hw s Ic Adv qa ev X) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCenJ qa := by
  rw [c.hev, c.hX]
  have hCen := jcs_census_bound_J7_tight hcardK U hU hbij h64 hL384 hLJ key domain hL V base hw s Ic hEv Adv qa hA
    hqa c.PreOC c.qPre c.hPre c.hqPre
    c.hPre_no_trace c.hPre_match c.hPre_w2 c.Jc c.a₃F c.labF c.mw c.tsOf c.e2J c.e3J c.B2J c.B3J c.WfCen c.a2 c.b2a
    c.a3 c.b3a c.kk c.eBJ c.AJ c.eAJ c.aB c.aP c.hasMsgB c.labB c.relB c.hmP c.labP c.dVr c.dur c.dVn c.dun c.dDn
    c.dMn c.Rcen c.KsCen c.offCen c.stCen c.hinjCen c.hstCen c.hWCen c.hW64Cen c.kB c.εmax c.sHd c.nH c.ArCen
    c.chsCen c.fkCen c.hAdvA c.WdCen c.hdCen c.hntt c.hp c.heF c.hm2 c.ht0 c.ho0 c.ho1 c.ho2 c.ho3 c.ho4 c.hcap
    c.ha2 c.hM0 c.hl0 c.hmP0 c.hlP c.hs0 c.hshCen c.hhbCen c.henc2 c.hd2 c.h22 c.hmca2 c.henc3 c.hd3 c.h23 c.hmca3
    c.hAJ c.hcaB c.hencB c.hdB c.h2B c.heBA c.hL2 c.hL3 c.hLB c.hLm c.hwinCen c.hchsCen c.ℓCen c.hℓCen c.nVCen
    c.hnVCen c.BCen c.hBCen c.qaLater c.hArCen c.Vx c.rW c.r3f c.rBf c.rMf c.TV c.hCmV c.XoCen 0 c.hXoB c.hFCen
  have hlat := laterJ_units c.qaLater c.nVCen c.TV c.hqL64 c.hTV c.εmax c.BCen 0 c.hεmax c.hBle
  refine hCen.trans (add_le_add le_rfl (hlat.trans ?_))
  rw [add_zero]
  exact add_le_add (mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr c.hqL) _) _) le_rfl

end Cen

/-! ## 2. The v1 bundle is a generic bundle -/

/-- **J v1's bundle at the generic type**: the installed records and the pass `vOCJsF`; `hposN`, `hrep` ported through
the pass's log equality. -/
noncomputable def ofTB {Hdr PB Θ : Type} {R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0} {Lq : ℕ}
    {cfg : JDeployedConfig Hdr PB Θ R} {s : ClsStmt Hdr} {d : JDeployedStmtRelParams Lq cfg s}
    {Adv : OC (QB Lq) Dig JFrames} {qa : ℕ} (vd : J7FixedStmtVerifyDataTB Lq cfg d Adv qa) :
    J7FixedStmtVerifyDataTT (Sg := SigJ PB d.Vi d.prt) d.U cfg.key cfg.domain d.hs d.hL
      (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
      (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π d.ix Adv qa
      (vOCJsF cfg.domain cfg.key vd.hdr d.Vi d.prt vd.cx0 (cfg.pubAt s) vd.J vd.nB vd.d0 vd.tags vd.cfgB vd.F vd.o0)
    where
  hU := d.hU
  bV := bVJ vd.hdr d.prt (cfg.pubAt s) vd.J vd.nB vd.cfgB vd.F
  hv := vOCJsF_bounded cfg.domain cfg.key vd.hdr d.Vi d.prt vd.cx0 (cfg.pubAt s) vd.J vd.nB vd.d0 vd.tags vd.cfgB vd.F vd.o0
  Rm := vd.Rm
  Ks := vd.Ks
  decKs := vd.decKs
  off := vd.off
  Wf := vd.Wf
  hWf := vd.hWf
  hW64 := vd.hW64
  ι := vd.ι
  decι := vd.decι
  st := vd.st
  hinj := vd.hinj
  hst := vd.hst
  Wd := vd.Wd
  cR := vd.cR
  cT := vd.cT
  cA := vd.cA
  cP := vd.cP
  hRT := vd.hRT
  hAR := vd.hAR
  hAT := vd.hAT
  hPR := vd.hPR
  hPT := vd.hPT
  hroot := vd.hroot
  he := vd.he
  hdis := vd.hdis
  iP := vd.iP
  iA := vd.iA
  f := vd.f
  lbl := vd.lbl
  lo := vd.lo
  hi := vd.hi
  hrg := vd.hrg
  hround := vd.hround
  hstab := vd.hstab
  chs := vd.chs
  hwin := vd.hwin
  ℓ := vd.ℓ
  hℓ := vd.hℓ
  nV := vd.nV
  hnV := vd.hnV
  hA := vd.hA
  hq64 := vd.hq64
  hR_hd := vd.hR_hd
  hT_hd := vd.hT_hd
  hA_hd := vd.hA_hd
  hP_hd := vd.hP_hd
  hpfx := vd.hpfx
  hℓr := vd.hℓr
  eFst := vd.eFst
  eLat := vd.eLat
  heFst := vd.heFst
  heLat := vd.heLat
  bR := vd.bR
  hRw := vd.hRw
  hRbud := vd.hRbud
  hTwF := vd.hTwF
  hTwL := vd.hTwL
  hcovL := vd.hcovL
  fams := vd.fams
  hFm := vd.hFm
  hW := vd.hW
  h24 := vd.h24
  fH := vd.fH
  hlp := vd.hlp
  lkIn := vd.lkIn
  lkOut := vd.lkOut
  hBr := vd.hBr
  hcsIO := vd.hcsIO
  Xw := vd.Xw
  hSide := vd.hSide
  hcInLk := vd.hcInLk
  hcInSd := vd.hcInSd
  hcOutLk := vd.hcOutLk
  hcOutSd := vd.hcOutSd
  hcFirst := vd.hcFirst
  hcLater := vd.hcLater
  hcM := vd.hcM
  hcSc := vd.hcSc
  hcRel := vd.hcRel
  hcLk := vd.hcLk
  hcIO := vd.hcIO
  hposN := posN_port _ _ _ 56 Adv _ _
    (fun G segs => vOCJsF_log cfg.domain cfg.key vd.hdr d.Vi d.prt vd.cx0 (cfg.pubAt s) vd.J vd.nB vd.d0 vd.tags vd.cfgB
      vd.F vd.o0 G segs) vd.hposN
  hrep := hrep_port _ _ _ Adv _ _
    (fun G segs => vOCJsF_log cfg.domain cfg.key vd.hdr d.Vi d.prt vd.cx0 (cfg.pubAt s) vd.J vd.nB vd.d0 vd.tags vd.cfgB
      vd.F vd.o0 G segs) vd.hrep

/-! ## 3. TwinJTB's statement through the generic chain -/

section Bridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **`TwinJTB.jDeployed_verifyH_closed_JTB_le` through the generic chain**: the same event and the same constant
`ConstJB.εJB 3909225842 qa`, from `ofTB vd` (`TwinJTT.jrunTT_le_εJB`), the acceptance link `verifyReceiptH_adapt`,
and the census term `cenJ_le`. -/
theorem jDeployed_verifyH_closed_TTv1_le {s : ClsStmt Hdr} (d : JDeployedStmtRelParams Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) (vd : J7FixedStmtVerifyDataTB Lq cfg d Adv qa) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
        blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G)
      ≤ εJB 3909225842 qa := by
  have hcen := cenJ_le d.U d.hU vd.hcardK vd.hbij vd.h64 vd.hL384 vd.hLJ cfg.key cfg.domain d.hL (cfg.pubAt s)
    cfg.baseEntry cfg.hw s d.Ic vd.hEv Adv qa vd.hA (by have := vd.hq64; omega) d.ev d.X vd.cen
  refine le_trans (prH_mono ?_) (jrunTT_le_εJB d.U cfg.key cfg.domain d.hs d.hL
    (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)) (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s))
    (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) d.ev d.X d.b4 d.InSat d.OutSat d.π d.ix Adv qa _
    (ofTB vd) (fun G => verifyReceiptH (liftH G) (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s)
      (Adv.run G) = some ())
    (fun G hv => verifyReceiptH_adapt (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) d.Ic
      (fun G => Adv.run G) G hv) hcen)
  intro G ⟨hv, hn⟩
  refine ⟨?_, hn⟩
  obtain ⟨s', fs', hs', hfs', hver⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G ()
      (some s) (.ok (Adv.run G))).mp hv
  cases hs'
  cases hfs'
  exact hver

end Bridge

/-! ## 4. Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RunG.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RunG.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTV1
