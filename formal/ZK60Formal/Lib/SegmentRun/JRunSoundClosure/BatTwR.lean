/-
D108 / D109, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 1: **`BatRecR.towHd_termR`
at S's recording objects**: the leaf computation `lrV2OC` (rule `lrV2`), the terminal twin's authenticator `auLeaf
lrV2OC.oc` (the one S's recording pass `vOCJsTG` runs, `BatOp`, `BatHd`), the recording first rung `SBAuS.firstOCTA
lrV2OC (cfg.pubAt sJ)`, the block configuration `jCfgV2 kO n` and the first-rung parameters `P := BatSI.jSegS cfg.key
kO n cnt m2 wB` at `kO := (cfg.pubAt sJ).blockKey`, `n := (cfg.pubAt sJ).nttLog`, the tags `(cfg.pubAt sJ).tags`.

* **`hF_S`**: S's recording first rung's replay IS `jcFirstReplayOCT (auLeaf lrV2OC.oc)` at `P`'s geometry, `K_open`
  and zero policy (`rfl`: the instance's own geometry `blockFirstGeometry kO n`);
* **`towHd_termS`**: `towHd_termR` at these objects with `hF`, `hkO`, `hGg`, `hzB` (`hF_S`, `BatSG.jSegS_cfg`) and
  `hfit` (`WinSWf.hfit_S`, at `Rm := fun _ => false`, from the standing facts `2^20 ≤ Lq < 2^64`) discharged.

Remaining premises: the gate and head equations of block `k` (`hgate`, `hg`), the step widths and head count `hok`,
`hm` (`WinSWf.hok_S`, `hm_S` at S's widths, next piece), the record identification `hrec0` (`RunPassJ.pass_blk`) and
the header identification of the twin pass at block `k` (`hcap` … `hacc`). None carries a conclusion; no probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatRecR`'s (= `BatRecT`'s: the record prefix has `17` operations at
`SegJ`'s fixture; failure control: an over-cap terminal twin records nothing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatKP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwR

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (Core)
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecR (towHd_termR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (hfit_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 firstBlockReplayR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0)
  (sJ : ClsStmt Hdr) {Lq : ℕ} (cnt m2 wB : ℕ)

/-- S's first-rung segment parameters at the public instance's block key and NTT log. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

/-- S's block configuration. -/
local notation "CS" => ZK60.J.Blk.jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog

/-- **S's recording first rung's replay at `P`'s fields** (module header; `rfl`). -/
theorem hF_S : ∀ sc cx ws a h fp, (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).repT sc cx ws a h fp
    = jcFirstReplayOCT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog
      (PS).z sc cx ws a h fp :=
  fun _ _ _ _ _ _ => rfl

variable (Gr : QB Lq → Dig) (Ks : Option Dig → Prop) [DecidablePred Ks]
  {Jp : ZK60.J.Blk.JParams BlockSrc FirstRungP} (pr : ZK60.J.Blk.JMProf Jp) {Oo : Type}

/-- **`TowHd` AT S'S GATED `.first` HEADS FOR EVERY `TowVR lrV2` TRIPLE** (module header). -/
theorem towHd_termS (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (o : JHd) (pk : Dig) (off : Option Dig → UInt64)
    (W : UInt64 → ℕ) (S : Steps (ItF (fun _ => false) Ks Lq)) (hk : Ks (some (PS).kOpen)) (sHd sEnt nH mH : ℕ)
    (key : Option Dig) (Jb : ℕ → ZK60.J.Blk.JParams BlockSrc FirstRungP) (nB : ℕ → ℕ) (lo' hi : ℕ → ℕ)
    (o0 : ZK60.J.Blk.JOut) (k : ℕ)
    (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (hgate : GateR (L := Lq) (fun _ => false) key Jb nB lo' hi o0 k out)
    (hg : gHdG S sHd sEnt nH mH (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk
        (fun c => W (c + off (some (PS).kOpen))) (out.2.getD k []))
      = (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk (fun c => W (c + off (some (PS).kOpen)))
        (out.2.getD k [])).take mH)
    (hok : ∀ tgt pt gens, TowVR lrV2 (liftH Gr) cfg.domain pr (cfg.pubAt sJ).tags PS o pk tgt pt gens →
      Link.StpOK (fun c => W (c + off (some (PS).kOpen))) 0
        (towStps PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens))
    (hm : ∀ tgt pt gens, TowVR lrV2 (liftH Gr) cfg.domain pr (cfg.pubAt sJ).tags PS o pk tgt pt gens →
      (nHeads (fun _ => false) Lq (some (PS).kOpen) 0
        (towStps PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens)).length ≤ mH)
    (nBT : ℕ → ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hrec0 : out.2.getD k [] = ((jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags CS
      (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)) nBT k fr sc tM).run Gr).2)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nBT k) (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC (CS).later ((firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).dec sc.1 fr.1.aRoot fr.1.hRoot)
      (fr.2.getD [])).run Gr = some d)
    (hd1 : d.1 = o.rung) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC (CS).kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 (CS).allowZero).run Gr = some r)
    (haR : fr.1.aRoot = o.aRoot) (hhR : fr.1.hRoot = o.hRoot) (hsrc : sc.1 = o.src) (hva : sc.2.1 = o.va)
    (hvh : sc.2.2 = o.vh)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) cfg.domain (PS).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : (PS).wT = o.va.length + o.vh.length) (hpk : (PS).key = some pk)
    (hsq : (blkTr cfg.domain pr (liftH Gr) PS o).counter = UInt64.ofNat (PS).cnt)
    (hm2 : (PS).m2 = idxCnt (PS).G.a.checks (PS).G.a.checks) (hwB : (PS).wB = 1 + 2 * o.rung.cols.length)
    (b2 : Batch)
    (hacc : firstBlockReplayR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z
      o.src (cxJ (liftH Gr) cfg.domain pr PS o pk) r.2.2 o.aRoot o.hRoot o.rung = some b2) :
    ∀ tgt pt gens, TowVR lrV2 (liftH Gr) cfg.domain pr (cfg.pubAt sJ).tags PS o pk tgt pt gens →
      TowHd (liftH Gr) cfg.domain pr PS o pk (fun _ => false) Ks off W
        (rungHdG (fun _ => false) Ks S (PS).kOpen hk (fun c => W (c + off (some (PS).kOpen))) sHd sEnt nH mH key
          Jb nB lo' hi o0 k out)
        tgt pt gens := by
  obtain ⟨hkO, hGg, hzB, -⟩ :=
    BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB
  exact towHd_termR Gr (fun _ => false) Ks cfg.domain pr (lrV2OC (L := Lq)) (auLeaf (lrV2OC (L := Lq)).oc)
    (cfg.pubAt sJ).tags PS o pk off W S hk sHd sEnt nH mH key Jb nB lo' hi o0 k out hgate hg hok
    (fun tgt pt gens _ => hfit_S Lq hL20 hL64 (some (PS).kOpen) PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt
      gens)
    hm CS (cfg.pubAt sJ).nttLog (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)) (hF_S cfg sJ cnt m2 wB) nBT fr sc tM
    hrec0 hcap d hd hd1 r hr haR hhR hsrc hva hvh htM hkO hGg hzB hwT hpk hsq hm2 hwB b2 hacc

end AtS

/-! ## Non-vacuity -/

/-- `BatRecR`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatRecR.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatRecR.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwR
