/-
D108 / D109, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at a leaf rule: **the
leaf-rule twins of `BatRecJ.frT_recV`, `BatRecT.termT_tow` and `BatRecT.towHd_term`**, at the recording first rung
`jcFirstReplayOCT (auLeaf lo.oc)` of a leaf computation `lo : QLTree.LeafOC lr L` (at S: `lrV2OC`, rule `lrV2`; the
recording first rung of `SBAuS.firstOCTA lo V`) and the value triples `BatST.TowVR lr` (old columns `oldColsR lr`).

* **`frT_recR`**: for every `tgt`, `pt`, `gens` meeting the executable's equations at the replay's inputs with
  `oldColsR lr`, an accepting recording twin's record is `stpsOps (towStps P o parent tgt pt gens)` (`frT_rec` at
  `auLeaf lo.oc`; its old-column run is `oldColsR lr` by `SBAuS.auLeaf_authOC`, `SBAuS.oldColsA_eq`,
  `QLFirst.oldColsOC_run`);
* **`termT_towR`**: for every `TowVR lr` triple the tower chain's operations at `cxJ` are a prefix of the terminal
  twin's record at block `j` (any authenticator `au` of the terminal twin; its first rung's recording replay at
  `auLeaf lo.oc`), given the header identification and the first rung's acceptance `firstBlockReplayR lr .. = some
  b2` at the bind's draws;
* **`towHd_termR`**: `TowHd` at the bundle's gated rung heads `rungHdG … k out` for every `TowVR lr` triple, when
  block `k`'s record in `out` is that terminal twin's record.

Every object is the leaf rule's (no v1 `oldCols`, `jcAuthOC` or `firstBlockReplay` appears in a premise or a
conclusion). The header identification premises are facts of the twin pass at the block; `hok`/`hfit`/`hm` are the
profile's step widths, fits and head count. No premise carries a conclusion; no probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatRecT`'s (the record prefix has `17` operations at `SegJ`'s fixture;
failure control: an over-cap terminal twin records nothing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatST
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecR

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT jcTermTowerOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (frT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecT (termT_pfx ctx_cxJ bind_ws)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (auLeaf_authOC oldColsA_eq prj_firstReplayA)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule oldColsR firstBlockReplayR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (oldColsOC_run firstBlockReplayOC_run)

/-! ## 1. The record of an accepting recording first rung at a leaf rule -/

section Rec

variable {L : ℕ} (Gr : QB L → Dig) {lr : LeafRule} (lo : LeafOC lr L)

/-- **AT A LEAF RULE, EVERY EXECUTABLE VALUE TRIPLE GIVES THE RECORD** (module header). -/
theorem frT_recR (tags : Role → MTag) (P : JSegP) (o : JHd) (nttLog : ℕ) (z : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b : Batch)
    (h : ((jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run
      Gr).1 = some b)
    (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2) (pt : Fp2) (t3 : Tr) (c' : List Fp2)
    (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
    (hcb : claimBatch P.G.k P.G.a.width z [(0, src.a), (P.G.a.rows, src.h)] ws = some (tgt, ts))
    (hst : (firstStartT (liftH Gr) P.G (firstT0 (liftH Gr) P.kOpen P.G parent) o.aRoot o.hRoot tgt
      o.rung.fold.maskSum).challengeFp2 (liftH Gr) = (eps, t2))
    (hfr : foldRounds (liftH Gr) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
      = some (point, pt, t3, c'))
    (hpos : (t3.absorb (liftH Gr) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
      (liftH Gr) P.G.a.checks P.G.a.domain = some (pos, t4))
    (hold : oldColsR lr (liftH Gr) tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens) :
    ((jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run Gr).2
      = Link.stpsOps (towStps P o parent tgt pt gens) := by
  obtain ⟨tgt', ts', eps', t2', point', pt', t3', c'', pos', t4', gens', hcb', hst', hfr', hpos', hold', hrec⟩ :=
    frT_rec Gr (auLeaf lo.oc) tags P o nttLog z src parent ws hm2 hwB b h
  have e1 := Option.some.inj (hcb.symm.trans hcb')
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := hst.symm.trans hst'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := Option.some.inj (hfr.symm.trans hfr')
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
  have e4 := Option.some.inj (hpos.symm.trans hpos')
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  rw [auLeaf_authOC lo, oldColsA_eq lo, oldColsOC_run lo] at hold'
  obtain rfl := Option.some.inj (hold.symm.trans hold')
  exact hrec

end Rec

/-! ## 2. The record prefix at every `TowVR` triple -/

section Tow

variable {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp) {lr : LeafRule} (lo : LeafOC lr L)

/-- **THE RECORD PREFIX AT BLOCK `j` AT A LEAF RULE** (module header). -/
theorem termT_towR (au : AuOC L) (tags : Role → MTag) (P : JSegP) (o : JHd) (cfg : BlockCfg) (nttLog : ℕ)
    (F : FirstOCT L BlockSrc FirstRungP)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp
      = jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z sc cx ws a h fp)
    (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (hd1 : d.1 = o.rung) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r)
    (haR : fr.1.aRoot = o.aRoot) (hhR : fr.1.hRoot = o.hRoot) (hsrc : sc.1 = o.src) (hva : sc.2.1 = o.va)
    (hvh : sc.2.2 = o.vh)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hkO : cfg.kOpen = P.kOpen) (hGg : cfg.later = P.Gg) (hzB : cfg.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b2 : Batch)
    (hacc : firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung = some b2) :
    ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
      Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)
        <+: ((jcTermOCHT au tags cfg F nB j fr sc tM).run Gr).2 := by
  intro tgt pt gens hV
  obtain ⟨ws, tb, ts, eps, t2, point, t3, c', pos, t4, hws, hcb, hst, hfr, hpos, hold⟩ := hV
  have hp := termT_pfx Gr au tags cfg F nB j fr sc tM hcap d hd r hr
  rw [haR, hhR, hva, hvh, hkO, hzB, htM] at hr
  have hctx : (jcContextOC cfg.kOpen cfg.later r.2.1).run Gr = cxJ (liftH Gr) domain pr P o pk := by
    rw [hkO, hGg]
    exact ctx_cxJ Gr domain pr P o _ rfl hwT pk hpk P.zB hsq r hr
  have hw := bind_ws Gr domain pr P o _ rfl hwT P.zB r hr
  rw [hws] at hw
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hw)
  rw [hctx, hF, hsrc, haR, hhR, hd1] at hp
  have hacc' : ((jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung).run Gr).1 = some b2 := by
    rw [prj_run, prj_firstReplayA lo, firstBlockReplayOC_run lo]
    exact hacc
  rw [frT_recR Gr lo tags P o nttLog P.z o.src _ _ hm2 hwB b2 hacc' tgt ts eps t2 point pt t3 c' pos t4 gens hcb hst
    hfr hpos hold] at hp
  exact hp

end Tow

/-! ## 3. `TowHd` at the gated rung heads for every `TowVR` triple -/

section Heads

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstJ (towHd_rungHdG)

variable {L : ℕ} (Gr : QB L → Dig) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (domain : List UInt8) {Jp : ZK60.J.Blk.JParams BlockSrc FirstRungP} (pr : ZK60.J.Blk.JMProf Jp) {Oo : Type}
  {lr : LeafRule} (lo : LeafOC lr L)

/-- **`TowHd` AT THE BUNDLE'S GATED `.first` HEADS FOR EVERY `TowVR` TRIPLE** (module header). -/
theorem towHd_termR (au : AuOC L) (tags : Role → MTag) (P : JSegP) (o : JHd) (pk : Dig) (off : Option Dig → UInt64)
    (W : UInt64 → ℕ) (S : Steps (ItF R Ks L)) (hk : Ks (some P.kOpen)) (sHd sEnt nH mH : ℕ) (key : Option Dig)
    (Jb : ℕ → ZK60.J.Blk.JParams BlockSrc FirstRungP) (nB : ℕ → ℕ) (lo' hi : ℕ → ℕ) (o0 : ZK60.J.Blk.JOut) (k : ℕ)
    (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (hgate : GateR (L := L) R key Jb nB lo' hi o0 k out)
    (hg : gHdG S sHd sEnt nH mH (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k []))
      = (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k [])).take mH)
    (hok : ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
      Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens))
    (hfit : ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
      ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)),
        NIt.Fits R L (.std (some P.kOpen) it))
    (hm : ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
      (nHeads R L (some P.kOpen) 0 (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)).length ≤ mH)
    (cfg : BlockCfg) (nttLog : ℕ) (F : FirstOCT L BlockSrc FirstRungP)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp
      = jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z sc cx ws a h fp)
    (nBT : ℕ → ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hrec0 : out.2.getD k [] = ((jcTermOCHT au tags cfg F nBT k fr sc tM).run Gr).2)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nBT k) (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (hd1 : d.1 = o.rung) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r)
    (haR : fr.1.aRoot = o.aRoot) (hhR : fr.1.hRoot = o.hRoot) (hsrc : sc.1 = o.src) (hva : sc.2.1 = o.va)
    (hvh : sc.2.2 = o.vh)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hkO : cfg.kOpen = P.kOpen) (hGg : cfg.later = P.Gg) (hzB : cfg.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b2 : Batch)
    (hacc : firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) r.2.2
      o.aRoot o.hRoot o.rung = some b2) :
    ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
      TowHd (liftH Gr) domain pr P o pk R Ks off W
        (rungHdG R Ks S P.kOpen hk (fun c => W (c + off (some P.kOpen))) sHd sEnt nH mH key Jb nB lo' hi o0 k out)
        tgt pt gens := by
  intro tgt pt gens hV
  have hpfx := termT_towR Gr domain pr lo au tags P o cfg nttLog F hF nBT k fr sc tM hcap d hd hd1 r hr haR hhR hsrc
    hva hvh htM hkO hGg hzB hwT pk hpk hsq hm2 hwB b2 hacc tgt pt gens hV
  rw [← hrec0] at hpfx
  exact towHd_rungHdG R Ks (liftH Gr) domain pr P o pk off W S hk sHd sEnt nH mH key Jb nB lo' hi o0 k out tgt pt gens
    hgate hg hpfx (hok tgt pt gens hV) (hfit tgt pt gens hV) (hm tgt pt gens hV)

end Heads

/-! ## Non-vacuity -/

/-- `BatRecT`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatRecT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatRecT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecR
