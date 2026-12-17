/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 9: **`hsrc` / `hva` / `hvh` /
`haR` / `hhR` of `BatTwW.towHd_termSW` at S on every trace**.

At S's block instance `b4SSw .. k` (prover `Pr`), an acceptance `JAccWG` at the instance's parameters with ANY first
rung `fR` (the form `evFirstG` gives, `RDRc.runC_S`'s `hw`) at the block's output `(b4SSw .. k).A.run G`, and the
source `sc` with `srcEval … = some sc` (`runC_S`'s second conjunct): for every trace `T : TrGS .. Pr G`, the trace's
block run `Bk := T.blk k` (whose frame, source claims and transcript `BatPr.recT_SE2` puts into `hrec0`) has

* `Bk.sc.1 = o.src`, `Bk.sc.2.1 = o.va`, `Bk.sc.2.2 = o.vh`, `Bk.fr.1.aRoot = o.aRoot`, `Bk.fr.1.hRoot = o.hRoot`

at the run header `o := RDRc.oRC ((b4SSw .. k).A.run G) acc pv sc ex d` (any `pv`, `ex`, `d`): **`hdrT_S`**. Route:
the block's output is the recording pass's block `k` output (`SBLs.b4SSw_run`), which is `((preOpsG k ++ jStageOps k,
Bk.fr.2), Bk.fr.1)` (`BatGtS.passRep_S`, first clause); then `BatSrcT.hdr_passG` with S's trace facts
(`SBPar.jpS_hM`, `jpS_hgeom`, `sRS_hdecS`) and the value equations `RDJp.hP_SSwF` .. `hsE_SSwF` (`rfl`).

Premises: `hhf` (the header words fit; met at S's pinned header by `FarDepSJ.hhf_of_pinS`), the acceptance `hw` and
the source value `hsc` (both from the run: `evFirstG`, `runC_S`); none carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGtS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSrcT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDRc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDJp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSrcS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JTower (JHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS passRep_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

include hhf in
/-- **The block's output is the recording pass's block-`k` output on the trace** (`b4SSw_run`, `passRep_S`). -/
theorem out_S (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks) :
    (BW k).A.run G = ((preOpsG (rtSJ Lq hL20 cfg hhf (Pr.run G).1) (fun _ => 23) T k
      ++ jStageOps k ((rtSJ Lq hL20 cfg hhf (Pr.run G).1).bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  rw [SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G]
  exact (passRep_S Lq hL20 cfg hhf sJ decOut d0 o0 G Pr T k hk).1

include hhf in
/-- **`hsrc` / `hva` / `hvh` / `haR` / `hhR` AT S ON EVERY TRACE** (module header). -/
theorem hdrT_S (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (LC : (HIn → Dig) → LaterCh) (fR : BlockSrc → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain { (BW k).jp with first := fR } k (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs
      acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    (T.blk k hk).sc.1 = (oRC ((BW k).A.run G) acc pv sc ex d).src
      ∧ (T.blk k hk).sc.2.1 = (oRC ((BW k).A.run G) acc pv sc ex d).va
      ∧ (T.blk k hk).sc.2.2 = (oRC ((BW k).A.run G) acc pv sc ex d).vh
      ∧ (T.blk k hk).fr.1.aRoot = (oRC ((BW k).A.run G) acc pv sc ex d).aRoot
      ∧ (T.blk k hk).fr.1.hRoot = (oRC ((BW k).A.run G) acc pv sc ex d).hRoot :=
  BatSrcT.hdr_passG (rtSJ Lq hL20 cfg hhf (Pr.run G).1) (fun _ => 23) (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (Pr.run G).1 G' k raw b p fr fin h) T k hk LC
    { (BW k).jp with first := fR } (hdrLenS cfg sJ k) ((BW k).A.run G) bga rs acc hw
    (RDJp.hP_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (RDJp.hsA_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (RDJp.hsH_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (RDJp.hsE_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (out_S Lq hL20 cfg hhf sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 G T k hk) sc hsc

end AtS

/-! ## Non-vacuity -/

/-- `BatGtS`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGtS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGtS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSrcS
