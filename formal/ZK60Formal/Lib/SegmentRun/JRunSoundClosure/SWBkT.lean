/-
Profile J v2 (D109), the S bundle's block premise `hBlkS`, part 1 (generic): **one block of the recording pass as a
triple on the run chain, with its terminal part at ANY authenticator**.

S's recording pass runs each block through `TwTerm.blkOCJT au …` at the salted leaf authenticator `auLeaf lrV2OC.oc`,
so its terminal part is the twin `TwTerm.jcTermOCHT au …`, whose projection is NOT `BridgeH.Base.jcTermOCH` (that
equation, `TwTerm.prj_jcTermOCHT`, holds at `jcAuthOC` only). `TermPos.TailPos` and `SWAnL.term_posOK_lst` therefore
do not apply to S's block. Here:

* `opItems_pfx_app` (the items of a list of operations begin those of any extension);
* **`trp_opsN`** (a capped replay within its cap keeps the run invariant `InvR.AtP`), **`trp_srcS`** (the source part
  `SrcSkip.jcSrcOCs` re-asks a prefix of the frame's operations: no counted position, the invariant kept at the
  transcript it started from);
* **`blk_trpT`**: block `j`'s projected twin computation `prj (jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0)
  termT j fr t)` is a triple with no counted position from the invariant at the block's start, with post-condition the
  invariant after the block's operations and a monotone fact `Aq` the terminal part supplies, given both caps at the
  run's own values and the block's operations a prefix of the listed run chain's items;
* **`prj_termT_eq`** (the projected terminal twin: decode, bind, plan digest, then the projected tower tail
  `KeyTailS.tailT`), **`termT_posOK`** (`SWTmG.jcTermOCH_posOKG`'s twin at any `au`: the terminal twin asks no counted
  position, with the tower tail's own `PosOK` named as `TailPosT`, the tail started from the empty log prefix).

No premise carries a conclusion: the caps, the prefix fact and the listings are facts of the actual run; `TailPosT` is
the tower tail's query-level replay at its own root (an open input, discharged at S from the record's faithfulness).
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `TermPos`'s (the fresh transcript and one draw meet `PosOK` with no
counted position; failure control: the same log without the replay chain does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWAnL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InvR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkT

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_nil posOK_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp trp_bind trp_mono trp_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP atP_mono trp_opsP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_log opItems_take)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcBlkOCT jcTermOCHT jcTermTowerOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ posOK_allQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (tailT termTowerT_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)

/-! ## 1. Replays on the run chain -/

/-- The items of a list of operations begin those of any extension. -/
theorem opItems_pfx_app (c : UInt64) (a b : List Op) : opItems c a <+: opItems c (a ++ b) := by
  rw [opItems_append]
  exact List.prefix_append _ _

section Rep

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A capped replay within its cap keeps the invariant** (no counted position). -/
theorem trp_opsN (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (k : Option Dig) (P : List (QB L × Dig)) (t : Tr) (pre ops : List Op) (n : ℕ)
    (hn : ops.length ≤ n) (h : AtP st hinj hst S H rep c hds k P t pre)
    (hl : (opItems 0 (pre ++ ops)).map (NIt.std k) <+: (hds.flatMap S.items).map (fun x => x.1.1)) :
    Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' t' => AtP st hinj hst S H rep c hds k P' t' (pre ++ ops)) P
      (jcOpsN n t ops) := by
  unfold jcOpsN
  rw [List.take_of_length_le hn]
  exact trp_opsP S H rep c hds k P t pre ops h hl

/-- **The source part re-asks a prefix of the frame's operations**: no counted position, and the invariant at the
transcript it started from is kept (with any further fact `Q` true at every longer log). -/
theorem trp_srcS {SrcC FP : Type} (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (c : ι) (hds : List (ItF R Ks L)) (k : Option Dig) (P : List (QB L × Dig)) (t0 : Tr) (pre : List Op)
    (J : ℕ → JParams SrcC FP) (mS nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (h : AtP st hinj hst S H rep c hds k P t0 pre)
    (hl : (opItems 0 (pre ++ jcPreOps J mS j fr)).map (NIt.std k) <+: (hds.flatMap S.items).map (fun x => x.1.1)) :
    Trp (forestJ R Ks L st hinj hst) S H rep 0
      (fun P' sc => AtP st hinj hst S H rep c hds k P' t0 pre ∧ sc = (jcSrcOCs J nB d0 j fr t0).run H) P
      (jcSrcOCs J nB d0 j fr t0) := by
  obtain ⟨n, hn⟩ := jcSrcOCs_log (L := L) H J mS nB d0 j fr t0
  have hl' : (opItems 0 (pre ++ (jcPreOps J mS j fr).take n)).map (NIt.std k)
      <+: (hds.flatMap S.items).map (fun x => x.1.1) := by
    refine List.IsPrefix.trans ?_ hl
    rw [opItems_append, opItems_append]
    exact List.IsPrefix.map _ (List.prefix_append_right_inj _ |>.mpr (opItems_take _ _ n))
  have hT := trp_opsP S H rep c hds k P t0 pre _ h hl'
  refine ⟨?_, atP_mono S H rep c hds k P _ t0 pre h, rfl⟩
  rw [hn]
  exact hT.1

end Rep

/-! ## 2. One block -/

section Blk

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {FP : Type}

/-- **ONE BLOCK OF THE RECORDING PASS ON THE RUN CHAIN** (any terminal twin `termT`): from the invariant at the block's
start, block `j`'s projected computation asks no counted position and ends at the invariant after its operations,
with the monotone fact `Aq` that the terminal part supplies; given the frame's and the tower's operations within the cap
(the tower's at the run's own source claims and terminal transcript) and all the block's operations a prefix of the
listed chain's items. -/
theorem blk_trpT (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (k : Option Dig) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2)
    (termT : ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (pre : List Op) (P : List (QB L × Dig))
    (Aq : List (QB L × Dig) → Prop) (hAqM : ∀ P P', Aq P → Aq (P ++ P'))
    (h : AtP st hinj hst S H rep c hds k P t pre)
    (hcap1 : (jcPreOps J (fun _ => 23) j fr).length ≤ nB j)
    (hcap2 : (jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
      ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H)).length ≤ nB j)
    (hl : (opItems 0 (pre ++ (jStageOps j (bdig0 j) ++ (jcPreOps J (fun _ => 23) j fr
        ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
          ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H))))).map
        (NIt.std k) <+: (hds.flatMap S.items).map (fun x => x.1.1))
    (hT : ∀ P', AtP st hinj hst S H rep c hds k P' (tmA H J bdig0 nB d0 j fr t).2
        (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr) →
      PosN (forestJ R Ks L st hinj hst) S H rep 0 P'
          ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).runLog H).2
        ∧ Aq (P' ++ ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).runLog H).2)) :
    Trp (forestJ R Ks L st hinj hst) S H rep 0
      (fun P' z => AtP st hinj hst S H rep c hds k P' z.2 (pre ++ z.1) ∧ Aq P') P
      (prj (jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) termT j fr t)) := by
  rw [prj_jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) termT (fun j fr sc t => prj (termT j fr sc t))
    (fun _ _ _ _ => rfl) j fr t]
  unfold jcBlkOC
  -- the prefix facts of the three replays
  have hl1 : (opItems 0 (pre ++ jStageOps j (bdig0 j))).map (NIt.std k)
      <+: (hds.flatMap S.items).map (fun x => x.1.1) := by
    refine List.IsPrefix.trans (List.IsPrefix.map _ ?_) hl
    simpa only [List.append_assoc] using opItems_pfx_app 0 (pre ++ jStageOps j (bdig0 j))
      (jcPreOps J (fun _ => 23) j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1
        (tmA H J bdig0 nB d0 j fr t).1.2.2
        ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H))
  have hl2 : (opItems 0 (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr)).map (NIt.std k)
      <+: (hds.flatMap S.items).map (fun x => x.1.1) := by
    refine List.IsPrefix.trans (List.IsPrefix.map _ ?_) hl
    simpa only [List.append_assoc] using opItems_pfx_app 0 (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr)
      (jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
        ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H))
  have hl3 : (opItems 0 (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr
      ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
          ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H))).map (NIt.std k)
      <+: (hds.flatMap S.items).map (fun x => x.1.1) := by
    simpa only [List.append_assoc] using hl
  -- the stage absorbs
  refine trp_mono _ S H rep (n := 0 + (0 + (0 + (0 + (0 + 0))))) (by norm_num) (fun _ _ h => h)
    (trp_bind _ S H rep _ _
      (Q1 := fun P' t0 => AtP st hinj hst S H rep c hds k P' t0 (pre ++ jStageOps j (bdig0 j))
        ∧ t0 = (jcOpsN 2 t (jStageOps j (bdig0 j))).run H)
      ⟨(trp_opsN S H rep c hds k P t pre _ 2 (le_refl _) h hl1).1,
        (trp_opsN S H rep c hds k P t pre _ 2 (le_refl _) h hl1).2, rfl⟩ fun P1 t0 ⟨h1, e1⟩ => ?_)
  subst e1
  -- the source part
  refine trp_bind _ S H rep _ _ (trp_srcS S H rep c hds k P1 _ _ J (fun _ => 23) nB d0 j fr h1 hl2)
    fun P2 sc ⟨h2, e2⟩ => ?_
  subst e2
  -- the frame's operations
  refine trp_bind _ S H rep _ _
    (Q1 := fun P' tM => AtP st hinj hst S H rep c hds k P' tM
        (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr)
      ∧ tM = (tmA H J bdig0 nB d0 j fr t).2)
    ⟨(trp_opsN S H rep c hds k P2 _ _ _ (nB j) hcap1 h2 hl2).1,
      (trp_opsN S H rep c hds k P2 _ _ _ (nB j) hcap1 h2 hl2).2, rfl⟩ fun P3 tM ⟨h3, e3⟩ => ?_
  subst e3
  -- the terminal part
  obtain ⟨hTp, hTa⟩ := hT P3 h3
  refine trp_bind _ S H rep _ _
    (Q1 := fun P' term => AtP st hinj hst S H rep c hds k P' (tmA H J bdig0 nB d0 j fr t).2
        (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr) ∧ Aq P'
      ∧ term = (prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H)
    ⟨hTp, atP_mono S H rep c hds k P3 _ _ _ h3, hTa, rfl⟩ fun P4 term ⟨h4, a4, e4⟩ => ?_
  subst e4
  -- the tower's operations, then the value
  refine trp_bind _ S H rep _ _
    (Q1 := fun P' t' => AtP st hinj hst S H rep c hds k P' t'
        (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
            ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H)) ∧ Aq P')
    ⟨(trp_opsN S H rep c hds k P4 _ _ _ (nB j) hcap2 h4 hl3).1,
    (trp_opsN S H rep c hds k P4 _ _ _ (nB j) hcap2 h4 hl3).2, hAqM P4 _ a4⟩ fun P5 t' ⟨h5, a5⟩ => ?_
  refine trp_ret _ S H rep _ ⟨?_, a5⟩
  simp only [List.append_assoc] at h5
  exact h5

end Blk

/-! ## 3. The terminal twin at any authenticator -/

section Term

variable {L : ℕ} {SrcC FP : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **The projected terminal twin**: over the cap the incoming transcript; under it the wire decode, the bind, the plan
digest and the projected tower tail. -/
theorem prj_termT_eq (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ)
    (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    prj (jcTermOCHT au tags cfg F nB j fr sc tM)
      = if sc.2.1.length + sc.2.2.length ≤ nB j then
          (jcOBind (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])) fun d =>
            jcOBind (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero) fun r =>
              (jcContextOC cfg.kOpen cfg.later r.2.1).bind fun cx =>
                prj (tailT au tags cfg F sc.1 cx r.2.2 fr.1.aRoot fr.1.hRoot d)).bind fun o => .ret (o.getD tM)
        else .ret tM := by
  unfold jcTermOCHT
  split_ifs
  · rw [prj_wBind, termTowerT_eq]
    simp only [prj_wOBind, prj_wBind, prj_wLift, prj_wRet]
  · rfl

/-- **The tower tail's own `PosOK` at any authenticator** (named): at every decoded tower wire `d` and accepted bind
`r`, the projected tower tail from the plan digest asks only non-links and replayed steps of listed chains, from the
empty log prefix (it starts its own fresh root). -/
def TailPosT (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC × List Fp2 × List Fp2)
    (fr : Core × Option (List UInt8)) (tM : Tr) : Prop :=
  ∀ d r, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
    (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ []
      ((prj (tailT au tags cfg F sc.1 ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run H) r.2.2 fr.1.aRoot
        fr.1.hRoot d)).runLog H).2

/-- **THE TERMINAL TWIN MEETS `PosOK` WITH NO COUNTED POSITION AT ANY AUTHENTICATOR** (`SWTmG.jcTermOCH_posOKG`'s
twin): the run transcript `tM` at position `m` of a listed run chain whose next items are the bind's absorbs and draws,
the wire decode asking outside `Ks`, the anchor and plan chains listed where they are asked, and `TailPosT`. -/
theorem termT_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (key : Dig) (m : ℕ) (hk : tM.key = some key)
    (hs : tM.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx1 : (ZK60.Exec.opItems tM.counter (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2)).map (NIt.std (some key))
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems tM.counter (List.replicate (sc.2.1.length + sc.2.2.length) .squeeze)).map
      (NIt.std (some key)) <+: ((hds.flatMap S.items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst)
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hpfxA : ∀ d, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
      ∀ r, (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
      ∃ hdsA, (ca, hdsA) ∈ rep ∧ (ZK60.Exec.opItems 0 (anchorOps key r.1)).map (NIt.std (some cfg.kOpen))
        <+: (hdsA.flatMap S.items).map (fun x => x.1.1))
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hplan : ∀ d, (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H = some d →
      ∀ r, (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H = some r →
      ∃ hdsP, (cp, hdsP) ∈ rep ∧ (ZK60.Exec.opItems 0 (ctxOps cfg.later r.2.1)).map (NIt.std (some cfg.kOpen))
        <+: (hdsP.flatMap S.items).map (fun x => x.1.1))
    (htail : TailPosT (hinj := hinj) (hst := hst) S H rep au tags cfg F sc fr tM) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P
      ((prj (jcTermOCHT au tags cfg F nB j fr sc tM)).runLog H).2 := by
  rw [prj_termT_eq]
  split_ifs with hv
  swap
  · exact posOK_nil _ S H rep ∅ P
  refine posOK_bind0 _ S H _ _ ?_ (by exact posOK_nil _ S H rep ∅ _)
  unfold jcOBind
  refine posOK_bind0 _ S H _ _ (posOK_allQ S H rep P
    (jcDecTowerOC_allQ cfg.later _ (hdec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))) ?_
  rcases hod : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H with _ | d
  · exact posOK_nil _ S H rep ∅ _
  dsimp only
  have hpre' : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ (P ++ ((jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).runLog H).2).map
        Prod.fst := fun z hz => by
    rw [List.map_append]
    exact List.mem_append_left _ (hpre z hz)
  refine posOK_bind0 _ S H _ _ (SWTmG.jcBindBlockOC_posOKG S H rep c hds hc cfg.kOpen key tM fr.1.aRoot fr.1.hRoot
    sc.2.1 sc.2.2 cfg.allowZero m _ hk hs hpfx1 hpfx2 hpre' ca hLA hcstA (hpfxA d hod)) ?_
  rcases hob : (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run H
    with _ | r
  · exact posOK_nil _ S H rep ∅ _
  dsimp only
  obtain ⟨hdsP, hcP, hpfxP⟩ := hplan d hod r hob
  refine posOK_bind0 _ S H _ _ (jcContextOC_posOK S H rep cp hdsP hcP cfg.kOpen cfg.later r.2.1 hLP hcstP hpfxP _) ?_
  exact posOK_mono _ S H (fun _ h => h) (Finset.Subset.refl _) (fun _ h => by simp at h) (htail d r hod hob)

end Term

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `TermPos`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := TermPos.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := TermPos.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkT
