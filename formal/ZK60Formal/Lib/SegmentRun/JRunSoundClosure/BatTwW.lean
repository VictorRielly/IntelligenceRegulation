/-
D108 / D109, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 2: **`BatTwR.towHd_termS`
at S's step rule, offsets and head count**, with the tower widths `hok`, the head count `hm` and the first rung's
replay acceptance `hacc` discharged.

* S's rule (`WinSWf`): `Wf := WfS cIn gO kr m2 wB lat` with `kr := (PS).G.k` (the first geometry's fold rounds),
  `m2`, `wB` the first-rung parameters of `PS := BatSI.jSegS cfg.key kO n cnt m2 wB`; `off := offS kO cIn gO`; the
  head count `mH := BatHdS.mHS PS = 16 + 2·G.k + wB`.
* **`idxCnt_pos`**: `0 < idxCnt n n` for `0 < n` (so `0 < m2` from `hm2`, as `G.a.checks = 275`).
* **`hacc_S`**: the first rung's leaf-rule replay at `cxJ` accepts on the bind's draws `r.2.2`, from the block's
  generic tower verifier acceptance `hv` at `firstBlockR lrV2` (`BatRA.acc_of_tvR`) and the recorded bind `hr`
  (`TermPrim.jcBindBlockOC_run`; the two binds agree, so `r` IS the verifier's bind);
* **`hkr_S`**: an accepting replay has `G.k` fold rounds (`BatRA.firstBlockReplayR_eq_some_iff`);
* **`towHd_termSW`**: `towHd_termS` at S's rule, with `hok` (`WinSWf.hok_S`), `hm` (`WinSWf.hm_S`, the pair count
  from `BatST.oldColsR_length`) and `hacc` (`hacc_S`) discharged.

Remaining premises (all run facts of block `k` or S's rule constants, none a conclusion): `h64` (S's rule constants
fit `UInt64`), `hgate`, `hg`, `hrec0`, `hcap`, `hd`, `hd1`, `hr`, `haR`, `hhR`, `hsrc`, `hva`, `hvh`, `htM`, `hwT`,
`hpk`, `hsq`, `hm2`, `hwB`, and the block's tower verifier acceptance `hdec`, `hv` (from `JAccWG` by
`BatRA.jAccWG_tvR`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's check count `275` the position count `idxCnt 275 275` is positive
(`fx_pos`); failure control `fx_zero`: at check count `0` it is `0`, so `0 < G.a.checks` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwW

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS hok_S hm_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 firstBlockR firstBlockReplayR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-- **`0 < idxCnt n n` at a positive count** (one squeeze at least). -/
theorem idxCnt_pos : ∀ n : ℕ, 0 < n → 0 < idxCnt n n
  | 0, h => absurd h (lt_irrefl 0)
  | n + 1, _ => by
    show 0 < (if n + 1 = 0 then 0 else if n + 1 ≤ 4 then 1 else idxCnt n (n + 1 - 4) + 1)
    split
    · exact absurd ‹n + 1 = 0› (Nat.succ_ne_zero n)
    · split
      · exact Nat.one_pos
      · exact Nat.succ_pos _

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0)
  (sJ : ClsStmt Hdr) {Lq : ℕ} (cnt m2 wB : ℕ)

/-- S's first-rung segment parameters at the public instance's block key and NTT log. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

/-- S's block configuration. -/
local notation "CS" => ZK60.J.Blk.jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog

variable (Gr : QB Lq → Dig) (Ks : Option Dig → Prop) [DecidablePred Ks]
  {Jp : ZK60.J.Blk.JParams BlockSrc FirstRungP} (pr : ZK60.J.Blk.JMProf Jp) {Oo : Type}

/-- **`hacc` at S**: the leaf-rule replay at `cxJ` accepts on the RECORDED bind's draws `r.2.2`, from the block's
generic tower verifier acceptance at `firstBlockR lrV2` (module header). -/
theorem hacc_S (o : JHd) (pk : Dig) (lc : LaterCh) (expand : Dig → Dig → List UInt8 → Option FirstRungP)
    (bytes : List UInt8) (t' : Tr) (tM : Tr)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) cfg.domain (PS).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : (PS).wT = o.va.length + o.vh.length) (hpk : (PS).key = some pk)
    (hsq : (blkTr cfg.domain pr (liftH Gr) PS o).counter = UInt64.ofNat (PS).cnt)
    (hdec : ∀ fp tail, decodeTower (CS).later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG (liftH Gr) lc (cfg.pubAt sJ).tags CS
      (firstBlockR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z o.src expand)
      tM o.aRoot o.hRoot o.va o.vh bytes = some t')
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC (CS).kOpen tM o.aRoot o.hRoot o.va o.vh (CS).allowZero).run Gr = some r) :
    ∃ b2, firstBlockReplayR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z
      o.src (cxJ (liftH Gr) cfg.domain pr PS o pk) r.2.2 o.aRoot o.hRoot o.rung = some b2 := by
  obtain ⟨hkO, hGg, hzB, -⟩ :=
    BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB
  obtain ⟨t, parent, ws, b2, hb, hf⟩ := BatRA.acc_of_tvR lrV2 Gr cfg.domain pr lc (cfg.pubAt sJ).tags PS o CS
    (cfg.pubAt sJ).nttLog expand tM bytes t' hkO hGg hzB htM hwT pk hpk hsq hdec hv
  rw [jcBindBlockOC_run] at hr
  have hrr : r = (t, parent, ws) := Option.some.inj (hr.symm.trans hb)
  subst hrr
  exact ⟨b2, hf⟩

/-- **An accepting replay has `G.k` fold rounds** (module header). -/
theorem hkr_S (o : JHd) (cx : Dig) (ws : List Fp2) (b2 : Batch)
    (hacc : firstBlockReplayR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z
      o.src cx ws o.aRoot o.hRoot o.rung = some b2) :
    o.rung.fold.rounds.length = (PS).G.k := by
  obtain ⟨-, tgt, ts, -, hkr, -⟩ := (BatRA.firstBlockReplayR_eq_some_iff lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G
    (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z o.src cx ws o.aRoot o.hRoot o.rung b2).mp hacc
  exact hkr

/-- **`TowHd` AT S'S GATED `.first` HEADS UNDER S'S RULE, OFFSETS AND HEAD COUNT** (module header): `towHd_termS`
with `hok`, `hm`, `hacc` discharged. -/
theorem towHd_termSW (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (cIn gO : ℕ) (lat : List ℕ)
    (h64 : cIn + 28366 + gO + ((PS).G.k + 1 + m2) < 2 ^ 64) (o : JHd) (pk : Dig)
    (S : Steps (ItF (fun _ => false) Ks Lq)) (hk : Ks (some (PS).kOpen)) (sHd sEnt nH : ℕ)
    (key : Option Dig) (Jb : ℕ → ZK60.J.Blk.JParams BlockSrc FirstRungP) (nB : ℕ → ℕ) (lo' hi : ℕ → ℕ)
    (o0 : ZK60.J.Blk.JOut) (k : ℕ)
    (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (hgate : GateR (L := Lq) (fun _ => false) key Jb nB lo' hi o0 k out)
    (hg : gHdG S sHd sEnt nH (mHS PS) (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk
        (fun c => WfS cIn gO (PS).G.k m2 wB lat (c + offS (PS).kOpen cIn gO (some (PS).kOpen))) (out.2.getD k []))
      = (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk
        (fun c => WfS cIn gO (PS).G.k m2 wB lat (c + offS (PS).kOpen cIn gO (some (PS).kOpen)))
        (out.2.getD k [])).take (mHS PS))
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
    (lc : LaterCh) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (bytes : List UInt8) (t' : Tr)
    (hdec : ∀ fp tail, decodeTower (CS).later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG (liftH Gr) lc (cfg.pubAt sJ).tags CS
      (firstBlockR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z o.src expand)
      tM o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∀ tgt pt gens, TowVR lrV2 (liftH Gr) cfg.domain pr (cfg.pubAt sJ).tags PS o pk tgt pt gens →
      TowHd (liftH Gr) cfg.domain pr PS o pk (fun _ => false) Ks (offS (PS).kOpen cIn gO)
        (WfS cIn gO (PS).G.k m2 wB lat)
        (rungHdG (fun _ => false) Ks S (PS).kOpen hk
          (fun c => WfS cIn gO (PS).G.k m2 wB lat (c + offS (PS).kOpen cIn gO (some (PS).kOpen))) sHd sEnt nH
          (mHS PS) key Jb nB lo' hi o0 k out)
        tgt pt gens := by
  have hr' : (jcBindBlockOC (CS).kOpen tM o.aRoot o.hRoot o.va o.vh (CS).allowZero).run Gr = some r := by
    rw [← haR, ← hhR, ← hva, ← hvh]
    exact hr
  obtain ⟨b2, hacc⟩ := hacc_S cfg sJ cnt m2 wB Gr pr o pk lc expand bytes t' tM htM hwT hpk hsq hdec hv r hr'
  have hkr := hkr_S cfg sJ cnt m2 wB Gr o _ _ b2 hacc
  have hchk : (PS).G.a.checks = 275 := (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  have hm2p : 0 < m2 := by
    show 0 < (PS).m2
    rw [hm2, hchk]
    exact idxCnt_pos 275 (by norm_num)
  have hwBp : 0 < wB := by
    show 0 < (PS).wB
    rw [hwB]
    omega
  refine BatTwR.towHd_termS cfg sJ cnt m2 wB Gr Ks pr hL20 hL64 o pk (offS (PS).kOpen cIn gO)
    (WfS cIn gO (PS).G.k m2 wB lat) S hk sHd sEnt nH (mHS PS) key Jb nB lo' hi o0 k out hgate hg ?_ ?_ nBT fr sc tM
    hrec0 hcap d hd hd1 r hr haR hhR hsrc hva hvh htM hwT hpk hsq hm2 hwB b2 hacc
  · intro tgt pt gens _
    exact hok_S cIn gO (PS).G.k m2 wB lat (PS).kOpen PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens rfl rfl
      rfl hkr hm2p hwBp h64
  · intro tgt pt gens hT
    obtain ⟨-, -, -, -, -, point, -, -, pos, -, -, -, -, -, -, hold⟩ := hT
    have hg' : gens.length ≤ o.rung.cols.length := by
      rw [BatST.oldColsR_length lrV2 (liftH Gr) (cfg.pubAt sJ).tags _ _ _ _ _ _ _ hold]
      exact min_le_right _ _
    exact hm_S (kr := (PS).G.k) (wB := wB) (kO := (PS).kOpen) (fun _ => false) Lq PS o
      (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens hkr hg' rfl hwB

end AtS

/-! ## Non-vacuity -/

/-- **Witness**: at S's check count `275` the position count is positive. -/
theorem fx_pos : 0 < idxCnt 275 275 := idxCnt_pos 275 (by norm_num)

/-- **Failure control**: at check count `0` the position count is `0` (so `0 < G.a.checks` is load-bearing). -/
theorem fx_zero : idxCnt 0 0 = 0 := rfl

/-- The component's non-vacuity (gate convention): `fx_pos`; failure control `fx_zero`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 275 ∧ 0 < n
  honestAccepts n := 0 < idxCnt n n

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(275 : ℕ), ⟨rfl, by norm_num⟩, fx_pos⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwW
