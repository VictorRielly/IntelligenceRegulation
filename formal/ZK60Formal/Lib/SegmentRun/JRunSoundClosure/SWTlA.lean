/-
Profile J v2 (D109), the S bundle's block premise `hBlkS`, part 3 (generic): **the tower tail's record is faithful from
its own fresh start, and the tail meets `PosOK` at any listing whose tower chain begins with the record's items**
(`SWBkT.TailPosT` from the record).

The terminal twin's tower tail `KeyTailS.tailT au tags cfg F …` runs the first rung's recording replay (when `F.repT` is
`TwRung.jcFirstReplayOCT`): guards, then a fresh transcript under `some K_open` (`jcNewOC`), then the rung's absorbs and
draws on it; then the later chain on the batch transcript. Here:

* **`RecF Ks H A dom k out`** (refused with nothing keyed and the empty record, or: the `Ks`-keyed entries of the log
  are the fresh start's log followed by the replay of the record from the fresh transcript, and a transcript read off
  the value is the replay's end); `recF_none`, `recF_oGuard`, `recF_key`, **`recF_bind`**, `recF_oBind`, `recF_new`,
  `recF_t0`;
* `recW_chFp2`, `allQ_oldCols` (the first rung's old columns ask only outside `Ks` when the authenticator does);
* **`recF_firstT`** (the recording first rung), **`recF_tailT`** (the tower tail: first rung then the later chain by
  `SBFa.recW_chT`);
* **`posOK_recF`** (a faithful fresh-start record whose items begin a listed chain rooted at that fresh start meets
  `PosOK` with no counted position from the empty prefix), **`tailPosT_of`** (`SWBkT.TailPosT` from the listing of the
  tail's record, at every decoded wire and accepted bind).

Named premises (none carries a conclusion): the authenticators ask only outside `Ks` (`SBFa.AuK`), `Ks (some K_open)`,
the tower root's start, and `hlist` (the tail's record's items begin a listed chain of the tower root): a fact of the
actual run, discharged at S from the recording pass's record list (the listing `hTSE2` reads it). No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `TermPos`'s (the fresh transcript and one draw meet `PosOK` with no
counted position; failure control: the same log without the replay chain does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBkT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFa
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTlA

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_nil posOK_mono posOK_append jOpsOC_posOK jcNewOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_log_app jOpsOC_run_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcBatTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (fKs fKs_append fKs_jOps posOK_filterKs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC jcOldColsOCA jcFirstReplayOCT jcLaterChainOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa (RecW AuK recW_ret recW_ops recW_bindT recW_oBindT recW_oGuard
  recW_liftO recW_sq recW_ab recW_fold recW_chIdx recW_draws recW_chT recW_key mapTr wBindLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (tailT jcNewOC_kl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkT (TailPosT)
open ZK60.Exec.Block (Core)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)

/-! ## 1. Records faithful from a fresh start -/

section Rec

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

/-- **A FAITHFUL RECORD FROM A FRESH START** at `dom` under key `k`: refused with no keyed entry, the empty record and
no transcript; or the `Ks`-keyed entries of the log are the fresh start's log followed by the replay of the record from
the fresh transcript, and a transcript read off the value is the replay's end. -/
def RecF {β : Type} (A : OC (QB L) Dig (β × List Op)) (dom : List UInt8) (k : Option Dig) (out : β → Option Tr) :
    Prop :=
  ((A.run H).2 = [] ∧ fKs Ks (A.runLog H).2 = [] ∧ out (A.run H).1 = none)
  ∨ (fKs Ks (A.runLog H).2 = ((jcNewOC (L := L) dom k).runLog H).2
        ++ ((jOpsOC ((jcNewOC (L := L) dom k).run H) (A.run H).2).runLog H).2
      ∧ ∀ t', out (A.run H).1 = some t' → t' = (jOpsOC ((jcNewOC (L := L) dom k).run H) (A.run H).2).run H)

theorem recF_none {β : Type} (b : β) (dom : List UInt8) (k : Option Dig) (out : β → Option Tr) (h : out b = none) :
    RecF Ks H (wRet (I := QB L) (O := Dig) b) dom k out :=
  Or.inl ⟨rfl, rfl, h⟩

theorem recF_oGuard {β : Type} (p : Prop) [Decidable p] {A : OC (QB L) Dig (Option β × List Op)} {dom : List UInt8}
    {k : Option Dig} {out : β → Tr} (hA : p → RecF Ks H A dom k (fun o => o.map out)) :
    RecF Ks H (wOGuard p A) dom k (fun o => o.map out) := by
  unfold wOGuard
  split_ifs with hp
  · exact hA hp
  · exact recF_none Ks H none dom k _ rfl

theorem jcNewOC_key (dom : List UInt8) (k : Option Dig) : ((jcNewOC (L := L) dom k).run H).key = k :=
  (jcNewOC_kl H (fun _ => True) dom k trivial).2

/-- A transcript read off a faithful fresh-start record is keyed by the start's key. -/
theorem recF_key {β : Type} {A : OC (QB L) Dig (β × List Op)} {dom : List UInt8} {k : Option Dig}
    {out : β → Option Tr} (hA : RecF Ks H A dom k out) {t' : Tr} (h : out (A.run H).1 = some t') : t'.key = k := by
  rcases hA with ⟨-, -, h3⟩ | ⟨-, h2⟩
  · rw [h3] at h
    cases h
  · rw [h2 t' h, jOpsOC_run, runOps_key4]
    exact jcNewOC_key H dom k

/-- **Sequencing after a fresh-start record** (`SBFa.recW_bind`'s twin). -/
theorem recF_bind {α β : Type} {A : OC (QB L) Dig (α × List Op)} {f : α → OC (QB L) Dig (β × List Op)}
    {dom : List UInt8} {k : Option Dig} {outA : α → Option Tr} {outB : β → Option Tr}
    (hA : RecF Ks H A dom k outA)
    (hk : ∀ t1, outA (A.run H).1 = some t1 → RecW Ks H (f (A.run H).1) t1 outB)
    (hn : outA (A.run H).1 = none → fKs Ks ((f (A.run H).1).runLog H).2 = [] ∧ ((f (A.run H).1).run H).2 = []
      ∧ outB ((f (A.run H).1).run H).1 = none) :
    RecF Ks H (wBind A f) dom k outB := by
  have hr := SWTwA.run_wBind L A f H
  unfold RecF
  rw [hr, wBindLog H, fKs_append]
  dsimp only
  rcases hA with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · obtain ⟨n1, n2, n3⟩ := hn h3
    left
    rw [h1, n2, h2, n1, n3]
    exact ⟨rfl, rfl, rfl⟩
  · right
    rw [h1]
    cases h : outA (A.run H).1 with
    | none =>
      obtain ⟨n1, n2, n3⟩ := hn h
      rw [n1, n2, List.append_nil, List.append_nil, n3]
      exact ⟨rfl, fun t' ht' => by cases ht'⟩
    | some t1 =>
      have e := h2 t1 h
      obtain ⟨k1, k2⟩ := hk t1 h
      rw [k1, jOpsOC_log_app, jOpsOC_run_app, ← e, List.append_assoc]
      exact ⟨rfl, k2⟩

/-- **Sequencing on an optional value after a fresh-start record.** -/
theorem recF_oBind {α β : Type} {A : OC (QB L) Dig (Option α × List Op)} {f : α → OC (QB L) Dig (Option β × List Op)}
    {dom : List UInt8} {k : Option Dig} {outA : α → Tr} {outB : β → Tr}
    (hA : RecF Ks H A dom k (fun o => o.map outA)) (hK : Ks k)
    (hk : ∀ a, Ks (outA a).key → RecW Ks H (f a) (outA a) (fun o => o.map outB)) :
    RecF Ks H (wOBind A f) dom k (fun o => o.map outB) := by
  unfold wOBind
  refine recF_bind Ks H hA (fun t1 h1 => ?_) (fun h0 => ?_)
  · revert h1
    cases ha : (A.run H).1 with
    | none => intro h1; cases h1
    | some a =>
      intro h1
      obtain rfl : outA a = t1 := Option.some.inj h1
      refine hk a ?_
      rw [recF_key Ks H hA (t' := outA a) (by rw [ha]; rfl)]
      exact hK
  · revert h0
    cases ha : (A.run H).1 with
    | none => intro _; exact ⟨rfl, rfl, rfl⟩
    | some a => intro h0; cases h0

/-- **The fresh start itself** (no record). -/
theorem recF_new (dom : List UInt8) (k : Option Dig) (hK : Ks k) :
    RecF Ks H (wLift (jcNewOC (L := L) dom k)) dom k (fun t => some t) := by
  right
  have hr : (wLift (jcNewOC (L := L) dom k)).run H = ((jcNewOC (L := L) dom k).run H, []) := by
    unfold wLift
    rw [OC.run_bind]
    rfl
  have hl : ((wLift (jcNewOC (L := L) dom k)).runLog H).2 = ((jcNewOC (L := L) dom k).runLog H).2 := by
    unfold wLift
    rw [OC.runLog_bind]
    exact List.append_nil _
  have hf : fKs Ks ((jcNewOC (L := L) dom k).runLog H).2 = ((jcNewOC (L := L) dom k).runLog H).2 := by
    refine List.filter_eq_self.mpr fun e he => ?_
    simp only [decide_eq_true_eq]
    exact (jcNewOC_kl H Ks dom k hK).1 e he
  rw [hl, hr, hf]
  exact ⟨(List.append_nil _).symm, fun t' h => (Option.some.inj h).symm⟩

/-- **The first rung's start**: the fresh transcript, then its five absorbs. -/
theorem recF_t0 (kO : Dig) (G : FirstGeo) (parent : Dig) (hK : Ks (some kO)) :
    RecF Ks H (jcFirstT0OCT (L := L) kO G parent) (ascii firstOpeningProfile) (some kO) (fun t => some t) := by
  unfold jcFirstT0OCT
  refine recF_bind Ks H (recF_new Ks H _ _ hK) (fun t1 h1 => ?_) (fun h => by cases h)
  have e : ((wLift (jcNewOC (L := L) (ascii firstOpeningProfile) (some kO))).run H).1 = t1 := Option.some.inj h1
  subst e
  refine recW_ops Ks H _ _ ?_
  rw [recF_key Ks H (recF_new Ks H _ _ hK) h1]
  exact hK

end Rec

/-! ## 2. The first rung's draws and columns -/

section Prim

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

theorem recW_chFp2 (t : Tr) (hK : Ks t.key) : RecW Ks H (jcChFp2OCT (L := L) t) t (fun e => some e.2) := by
  unfold jcChFp2OCT
  exact recW_bindT Ks H (recW_sq Ks H t hK) hK
    (fun r _ => recW_ret Ks H _ _ _ (fun t' h => (Option.some.inj h).symm))

theorem allQ_oldCols (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) : ∀ xs, AllQ (fun z : QB L => ¬ Ks z.1) (jcOldColsOCA au tags G aRoot hRoot point xs)
  | [] => allQ_ret _ _
  | x :: xs => by
    rw [jcOldColsOCA]
    refine allQ_bind (hau _ _ _ _) fun okA => allQ_bind (hau _ _ _ _) fun okH => ?_
    split
    · exact allQ_ret _ _
    · exact allQ_bind (allQ_oldCols au tags hau G aRoot hRoot point xs) fun _ => allQ_ret _ _

/-- **THE RECORDING FIRST RUNG'S RECORD IS FAITHFUL FROM ITS OWN FRESH START**, on every run. -/
theorem recF_firstT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (G : FirstGeo) (kO : Dig)
    (nttLog : ℕ) (az : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP)
    (hK : Ks (some kO)) :
    RecF Ks H (jcFirstReplayOCT au tags G kO nttLog az src parent ws aRoot hRoot p) (ascii firstOpeningProfile)
      (some kO) (fun o => o.map Batch.tr) := by
  unfold jcFirstReplayOCT
  refine recF_oGuard Ks H _ fun _ => ?_
  split
  · exact recF_none Ks H none _ _ _ rfl
  refine recF_oGuard Ks H _ fun _ => recF_oGuard Ks H _ fun _ => recF_oGuard Ks H _ fun _ => ?_
  refine recF_bind Ks H (recF_t0 Ks H kO G parent hK) (fun t0 h0 => ?_) (fun h => by cases h)
  obtain rfl : ((jcFirstT0OCT (L := L) kO G parent).run H).1 = t0 := Option.some.inj h0
  have hK0 : Ks ((jcFirstT0OCT (L := L) kO G parent).run H).1.key := by
    rw [recF_key Ks H (recF_t0 Ks H kO G parent hK) h0]
    exact hK
  refine recW_bindT Ks H (recW_ops Ks H _ _ hK0) hK0 (fun t1 hK1 => ?_)
  refine recW_bindT Ks H (recW_chFp2 Ks H t1 hK1) hK1 (fun e hKe => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_fold Ks H _ _ _ _ _ hKe) hKe (fun r2 hK2 => ?_)
  refine recW_bindT Ks H (recW_ab Ks H _ _ _ hK2) hK2 (fun t3 hK3 => ?_)
  refine recW_oBindT Ks H (recW_chIdx Ks H t3 _ _ hK3) hK3 (fun r3 hK4 => ?_)
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_liftO Ks H _ (allQ_oldCols Ks au tags hau G aRoot hRoot _ _) r3.2) hK4
    (fun gens _ => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H r3.2 _ hK4) hK4 (fun t4 hK5 => ?_)
  refine recW_oBindT Ks H (recW_draws Ks H t4 _ _ _ az hK5) hK5 (fun r5 _ => ?_)
  exact recW_ret Ks H _ _ _ (fun t' h => by
    unfold jcBatTail at h
    exact mapTr _ _ _ _ (fun _ => rfl) h)

/-- **THE TOWER TAIL'S RECORD IS FAITHFUL FROM THE FIRST RUNG'S FRESH START** (the first rung's recording replay, then
the later chain on its batch transcript). -/
theorem recF_tailT {SrcC : Type} (au au' : AuOC L) (tags tags' : Role → MTag) (hau : AuK Ks au tags)
    (hau' : AuK Ks au' tags') (cfg : BlockCfg) (F : FirstOCT L SrcC FirstRungP) (G : FirstGeo) (kO : Dig)
    (nttLog : ℕ) (az : Bool) (srcOf : SrcC → BlockSrc)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp
      = jcFirstReplayOCT au' tags' G kO nttLog az (srcOf sc) cx ws a h fp)
    (hK : Ks (some kO)) (sc : SrcC) (cx : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (d : FirstRungP × LaterTail) :
    RecF Ks H (tailT au tags cfg F sc cx ws aRoot hRoot d) (ascii firstOpeningProfile) (some kO)
      (fun o => o.map id) := by
  unfold tailT
  rw [hF]
  exact recF_oBind Ks H (recF_firstT Ks H au' tags' hau' G kO nttLog az _ cx ws aRoot hRoot d.1 hK) hK
    (fun b2 hK2 => recW_chT Ks H au tags hau cfg.nttLog cfg.later _ b2 d.2 hK2)

end Prim

/-! ## 3. `PosOK` from a faithful fresh-start record, and `TailPosT` -/

section Pos

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A FAITHFUL FRESH-START RECORD MEETS `PosOK` WITH NO COUNTED POSITION** from the empty prefix, when its items begin
a listed chain whose root is that fresh start. -/
theorem posOK_recF (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (dom : List UInt8) (k : Option Dig)
    (hL : (startMsg dom).length ≤ L) (hcst : st c = (k, ⟨startMsg dom, hL⟩)) {β : Type}
    {A : OC (QB L) Dig (β × List Op)} {out : β → Option Tr} (hA : RecF Ks H A dom k out)
    (hpfx : (opItems 0 (A.run H).2).map (NIt.std k) <+: (hds.flatMap S.items).map (fun x => x.1.1)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ [] (A.runLog H).2 := by
  refine posOK_filterKs Ks S H rep [] _ ?_
  rcases hA with ⟨-, h2, -⟩ | ⟨h1, -⟩
  · rw [h2]
    exact posOK_nil _ S H rep ∅ []
  · rw [h1]
    obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (hinj := hinj) (hst := hst) S H rep c hds dom k hL hcst []
    have h2 := (jOpsOC_posOK (hinj := hinj) (hst := hst) S H rep c hds hc k (A.run H).2 _ 0 _ n2 n4
      (by rw [n3, List.drop_zero]; exact hpfx) n5).1
    exact posOK_mono _ S H (fun _ h => h) (by simp [ZK60.Lib.SegmentRun.JRunSoundClosure.VPos.shiftX])
      (fun _ h => h) (posOK_append _ S H n1 h2)

/-- **`TailPosT` FROM THE LISTED RECORD** (`SWBkT.TailPosT` at a first rung whose recording replay is
`jcFirstReplayOCT`): at every decoded tower wire `d` and accepted bind `r`, a listed chain of the tower root
(`st cT` the first-opening fresh start) whose items begin with the tail's record's items. -/
theorem tailPosT_of {SrcC : Type} (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (au au' : AuOC L) (tags tags' : Role → MTag) (hau : AuK Ks au tags) (hau' : AuK Ks au' tags') (cfg : BlockCfg)
    (F : FirstOCT L SrcC FirstRungP) (G : FirstGeo) (kO : Dig) (nttLog : ℕ) (az : Bool) (srcOf : SrcC → BlockSrc)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp
      = jcFirstReplayOCT au' tags' G kO nttLog az (srcOf sc) cx ws a h fp)
    (hK : Ks (some kO)) (cT : ι) (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hcst : st cT = (some kO, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (sc : SrcC × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr)
    (hlist : ∀ d r, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
      (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
      ∃ hdsT, (cT, hdsT) ∈ rep ∧
        (opItems 0 ((tailT au tags cfg F sc.1 ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run H) r.2.2
          fr.1.aRoot fr.1.hRoot d).run H).2).map (NIt.std (some kO))
        <+: (hdsT.flatMap S.items).map (fun x => x.1.1)) :
    TailPosT (hinj := hinj) (hst := hst) S H rep au tags cfg F sc fr tM := by
  intro d r hd hr
  obtain ⟨hdsT, hmem, hpfx⟩ := hlist d r hd hr
  rw [← prj_log]
  exact posOK_recF S H rep cT hdsT hmem _ _ hLT hcst
    (recF_tailT Ks H au au' tags tags' hau hau' cfg F G kO nttLog az srcOf hF hK sc.1 _ r.2.2 fr.1.aRoot fr.1.hRoot d)
    hpfx

end Pos

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `TermPos`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := TermPos.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := TermPos.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTlA
