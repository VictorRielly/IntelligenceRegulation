/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 23, option (a)), the record
prefix of `BatFstJ.towHd_rungHdG`, part 2: **block `k`'s tower record starts with the tower chain's steps, and the
plan digest `cxJ` is the terminal part's `jcContextOC` value**.

* **`ctx_cxJ`**, **`bind_ws`**: at an accepting bind of the twin pass at the block transcript after `vSJ` (the block
  output's run), `jcContextOC K_open later r.2.1` runs to `BatTwJ.cxJ` (by `SegBind.bind_parent` and
  `SegBind.context_ctx`) and the bind's draws are `drawFields` of the block transcript after `bindAb`;
* **`termT_pfx`**: the terminal twin's record starts with the first rung twin's record, once the tower bytes decode
  and the bind accepts (whatever the replay returns);
* **`acc_of_tv`**: an accepting `towerVerify` at the block output's values accepts the first rung at `cxJ` and the
  bind's draws (the first-rung conjunct of `towerVerify_ok_iff` only; the later chain is not read);
* **`termT_tow`**: for EVERY `tgt`, `pt`, `gens` with `BatTwJ.TowV`, `stpsOps (towStps … (cxJ …) tgt pt gens)` is a
  prefix of the terminal twin's record at block `j`, given the header identification at the block (the decoded
  rung, the roots, the source claims and values, the transcript after `vSJ`) and the first rung's acceptance;
* **`towHd_term`**: `TowHd` at the bundle's gated rung heads `rungHdG … k out` for every `TowV` triple, when block
  `k`'s record in `out` is that terminal twin's record (`RunPassJ.pass_blk`'s third conjunct).

The header identification premises are facts of the twin pass at block `k` (the pass-to-header bridge `hBr`, item of
the lane plan), not conclusions; `hok`/`hfit` are the profile's step widths and fits. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `cxJ` at a concrete header is the state of the plan transcript after
three absorbs (it equals `context` at the anchor's state, `SegBind.context_ctx`); failure control: an over-cap
terminal twin records nothing, so `termT_pfx`'s decode/bind premises are not vacuous.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatFstJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecT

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ TowV TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (wBind_eq frT_recV none_ne)

/-! ## 1. The plan digest and the bind's draws -/

section Ctx

variable {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **`cxJ` IS THE TERMINAL PART'S PLAN DIGEST** at an accepting bind of the block transcript after `vSJ`. -/
theorem ctx_cxJ (P : JSegP) (o : JHd) (outer : Tr)
    (houter : outer = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk) (z : Bool)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt) (r : Tr × Dig × List Fp2)
    (hb : (jcBindBlockOC P.kOpen outer o.aRoot o.hRoot o.va o.vh z).run Gr = some r) :
    (jcContextOC P.kOpen P.Gg r.2.1).run Gr = cxJ (liftH Gr) domain pr P o pk := by
  rw [jcBindBlockOC_run] at hb
  obtain ⟨t, parent, ws⟩ := r
  have hp := bind_parent (liftH Gr) domain pr P o outer houter hwT pk hpk z t parent ws hb hsq
  rw [jcContextOC_run]
  dsimp only
  rw [hp, context_ctx]
  rfl

/-- **The bind's draws** at an accepting bind of the block transcript after `vSJ`. -/
theorem bind_ws (P : JSegP) (o : JHd) (outer : Tr)
    (houter : outer = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (z : Bool) (r : Tr × Dig × List Fp2)
    (hb : (jcBindBlockOC P.kOpen outer o.aRoot o.hRoot o.va o.vh z).run Gr = some r) :
    drawFields (liftH Gr) (runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT z = some (r.2.2, r.1) := by
  rw [jcBindBlockOC_run] at hb
  obtain ⟨t, parent, ws⟩ := r
  exact (bind_blk (liftH Gr) domain pr P o outer houter hwT P.kOpen z t parent ws hb).2

/-- **An accepting `towerVerify` accepts the first rung at `cxJ`** and the bind's draws (its first-rung conjunct). -/
theorem acc_of_tv (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerify (liftH Gr) tags C (firstBlock (liftH Gr) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (t : Tr) (parent : Dig) (ws : List Fp2) (b2 : Batch),
      bindBlock (liftH Gr) P.kOpen outer o.aRoot o.hRoot o.va o.vh P.zB = some (t, parent, ws)
      ∧ firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) ws o.aRoot
        o.hRoot o.rung = some b2 := by
  obtain ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, -, -⟩ :=
    (towerVerify_ok_iff (liftH Gr) tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t').mp hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  have hpar := bind_parent (liftH Gr) domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH Gr) C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx (liftH Gr) domain pr P o (anchorPre (liftH Gr) P.kOpen pk), hfp] at hf'
  exact ⟨trial, parent, ws, b2, hb, hf'⟩

end Ctx

/-! ## 2. The terminal twin's record -/

section Term

variable {L : ℕ} (Gr : QB L → Dig) {SrcC FP : Type}

theorem wOBind_rec_some {α β : Type} (A : OC (QB L) Dig (Option α × List Op))
    (k : α → OC (QB L) Dig (Option β × List Op)) (a : α) (h : (A.run Gr).1 = some a) :
    ((wOBind A k).run Gr).2 = (A.run Gr).2 ++ ((k a).run Gr).2 := by
  unfold wOBind
  rw [wBind_rec, h]

theorem wOBind_pfx {α β : Type} (A : OC (QB L) Dig (Option α × List Op))
    (k : α → OC (QB L) Dig (Option β × List Op)) : (A.run Gr).2 <+: ((wOBind A k).run Gr).2 := by
  unfold wOBind
  rw [wBind_rec]
  exact List.prefix_append _ _

/-- **The terminal twin's record starts with the first rung twin's record** once the tower bytes decode and the bind
accepts. -/
theorem termT_pfx (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r) :
    ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run Gr).2
      <+: ((jcTermOCHT au tags cfg F nB j fr sc tM).run Gr).2 := by
  unfold jcTermOCHT
  rw [if_pos hcap, wBind_rec]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  unfold jcTermTowerOCHT
  have e1 : ((wLift (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))).run Gr).1 = some d := by
    rw [wLift_run]
    exact hd
  rw [wOBind_rec_some Gr _ _ d e1, wLift_run, List.nil_append]
  have e2 : ((wLift (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)).run Gr).1
      = some r := by
    rw [wLift_run]
    exact hr
  rw [wOBind_rec_some Gr _ _ r e2, wLift_run, List.nil_append]
  rw [wBind_eq Gr _ _ _ _ (wLift_run Gr (jcContextOC cfg.kOpen cfg.later r.2.1)), List.nil_append]
  exact wOBind_pfx Gr _ _

end Term

/-! ## 3. The record prefix at every `TowV` triple -/

section Tow

variable {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **THE RECORD PREFIX AT BLOCK `j`** (module header): for every `TowV` triple, the tower chain's operations at `cxJ`
are a prefix of the terminal twin's record, given the header identification at the block and the first rung's
acceptance at the bind's draws. -/
theorem termT_tow (tags : Role → MTag) (P : JSegP) (o : JHd) (cfg : BlockCfg) (nttLog : ℕ)
    (F : FirstOCT L BlockSrc FirstRungP)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp = jcFirstReplayOCT jcAuthOC tags P.G P.kOpen nttLog P.z sc cx ws a h fp)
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
    (hacc : firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) r.2.2
      o.aRoot o.hRoot o.rung = some b2) :
    ∀ tgt pt gens, TowV (liftH Gr) domain pr tags P o pk tgt pt gens →
      Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)
        <+: ((jcTermOCHT jcAuthOC tags cfg F nB j fr sc tM).run Gr).2 := by
  intro tgt pt gens hV
  obtain ⟨ws, tb, ts, eps, t2, point, t3, c', pos, t4, hws, hcb, hst, hfr, hpos, hold⟩ := hV
  have hp := termT_pfx Gr jcAuthOC tags cfg F nB j fr sc tM hcap d hd r hr
  rw [haR, hhR, hva, hvh, hkO, hzB, htM] at hr
  have hctx : (jcContextOC cfg.kOpen cfg.later r.2.1).run Gr = cxJ (liftH Gr) domain pr P o pk := by
    rw [hkO, hGg]
    exact ctx_cxJ Gr domain pr P o _ rfl hwT pk hpk P.zB hsq r hr
  have hw := bind_ws Gr domain pr P o _ rfl hwT P.zB r hr
  rw [hws] at hw
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hw)
  rw [hctx, hF, hsrc, haR, hhR, hd1] at hp
  have hacc' : ((jcFirstReplayOCT jcAuthOC tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung).run Gr).1 = some b2 := by
    rw [prj_run, prj_jcFirstReplayOCT, jcFirstReplayOC_run]
    exact hacc
  rw [frT_recV Gr tags P o nttLog P.z o.src _ _ hm2 hwB b2 hacc' tgt ts eps t2 point pt t3 c' pos t4 gens hcb hst
    hfr hpos hold] at hp
  exact hp

end Tow

/-! ## 4. `TowHd` at the gated rung heads -/

section Heads

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstJ (towHd_rungHdG)

variable {L : ℕ} (Gr : QB L → Dig) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (domain : List UInt8) {Jp : ZK60.J.Blk.JParams BlockSrc FirstRungP} (pr : ZK60.J.Blk.JMProf Jp) {Oo : Type}

/-- **`TowHd` AT THE BUNDLE'S GATED `.first` HEADS FOR EVERY `TowV` TRIPLE** (module header): block `k`'s gate, the
guard, and block `k`'s record in `out` being the terminal twin's record (`RunPassJ.pass_blk`), with the header
identification at the block and the first rung's acceptance at the bind's draws; `hok`/`hfit`/`hm` are the profile's
step widths, fits and head count at the tower chain's steps. -/
theorem towHd_term (tags : Role → MTag) (P : JSegP) (o : JHd) (pk : Dig) (off : Option Dig → UInt64)
    (W : UInt64 → ℕ) (S : Steps (ItF R Ks L)) (hk : Ks (some P.kOpen)) (sHd sEnt nH mH : ℕ) (key : Option Dig)
    (Jb : ℕ → ZK60.J.Blk.JParams BlockSrc FirstRungP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : ZK60.J.Blk.JOut) (k : ℕ)
    (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (hgate : GateR (L := L) R key Jb nB lo hi o0 k out)
    (hg : gHdG S sHd sEnt nH mH (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k []))
      = (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k [])).take mH)
    (hok : ∀ tgt pt gens, TowV (liftH Gr) domain pr tags P o pk tgt pt gens →
      Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens))
    (hfit : ∀ tgt pt gens, TowV (liftH Gr) domain pr tags P o pk tgt pt gens →
      ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)),
        NIt.Fits R L (.std (some P.kOpen) it))
    (hm : ∀ tgt pt gens, TowV (liftH Gr) domain pr tags P o pk tgt pt gens →
      (nHeads R L (some P.kOpen) 0 (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)).length ≤ mH)
    (cfg : BlockCfg) (nttLog : ℕ) (F : FirstOCT L BlockSrc FirstRungP)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp = jcFirstReplayOCT jcAuthOC tags P.G P.kOpen nttLog P.z sc cx ws a h fp)
    (nBT : ℕ → ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hrec0 : out.2.getD k [] = ((jcTermOCHT jcAuthOC tags cfg F nBT k fr sc tM).run Gr).2)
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
    (hacc : firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) r.2.2
      o.aRoot o.hRoot o.rung = some b2) :
    ∀ tgt pt gens, TowV (liftH Gr) domain pr tags P o pk tgt pt gens →
      TowHd (liftH Gr) domain pr P o pk R Ks off W
        (rungHdG R Ks S P.kOpen hk (fun c => W (c + off (some P.kOpen))) sHd sEnt nH mH key Jb nB lo hi o0 k out)
        tgt pt gens := by
  intro tgt pt gens hV
  have hpfx := termT_tow Gr domain pr tags P o cfg nttLog F hF nBT k fr sc tM hcap d hd hd1 r hr haR hhR hsrc hva hvh
    htM hkO hGg hzB hwT pk hpk hsq hm2 hwB b2 hacc tgt pt gens hV
  rw [← hrec0] at hpfx
  exact towHd_rungHdG R Ks (liftH Gr) domain pr P o pk off W S hk sHd sEnt nH mH key Jb nB lo hi o0 k out tgt pt gens
    hgate hg hpfx (hok tgt pt gens hV) (hfit tgt pt gens hV) (hm tgt pt gens hV)

end Heads

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.SegJ (nvP nvO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (ncFT ncTermT_capped)

/-- **Witness**: at `SegJ`'s fixture the prefix `termT_tow` demands has `17` operations (`BatTwJ.fxTow_len`), so the
record prefix is not met by an empty record. -/
theorem fxRecPfx_len : (Link.stpsOps (towStps nvP nvO zeroDig Fp2.zero Fp2.zero [])).length = 17 :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ.fxTow_len

/-- **Failure control**: over the cap the terminal twin records nothing, so the tower chain's operations are not a
prefix of its record (the cap, decode and bind premises of `termT_pfx` are needed). -/
theorem fxRecPfx_fail : ¬ Link.stpsOps (towStps nvP nvO zeroDig Fp2.zero Fp2.zero [])
    <+: ((jcTermOCHT (L := 256) jcAuthOC (fun _ => MTag.legacy) BlkRep.ncJP.cfg ncFT (fun _ => 0) 0 (ncCore, none)
      ((), [Fp2.zero], []) ⟨zeroDig, 0, none⟩).run (fun _ => zeroDig)).2 := by
  rw [(ncTermT_capped _ _ _ _ _).1]
  intro h
  have hl := h.length_le
  rw [fxRecPfx_len] at hl
  exact absurd hl (by simp)

/-- The component's non-vacuity (gate convention): `fxRecPfx_len`; failure control `fxRecPfx_fail`. No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Link.stpsOps (towStps nvP nvO zeroDig Fp2.zero Fp2.zero [])
    <+: ((jcTermOCHT (L := 256) jcAuthOC (fun _ => MTag.legacy) BlkRep.ncJP.cfg ncFT (fun _ => 0) 0 (ncCore, none)
      ((), [Fp2.zero], []) ⟨zeroDig, 0, none⟩).run (fun _ => zeroDig)).2
  honestAccepts _ := (Link.stpsOps (towStps nvP nvO zeroDig Fp2.zero Fp2.zero [])).length = 17

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxRecPfx_fail, fxRecPfx_len⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecT
