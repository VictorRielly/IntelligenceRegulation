/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `HcovJ.RungTr` part 3: **the terminal part's queries are in
the recording pass's log, and block `k`'s record heads with the plan digest's absorb** (towards `RungTrJ.TermW`'s
log clauses and its head).

* `Sub G A B` (every query of `A`'s log at `G` is one of `B`'s) with `sub_refl`, `sub_trans`, `sub_bind_l`,
  `sub_bind_r`, `sub_bindS`, `sub_ret`, `sub_wBind_l`, `sub_wBind_r`;
* `loop_log_succ` (one loop step's log is block `j`'s record computation's), **`spLoopT_log`** (the recording loop's log
  is the loop's), `loop_log_pfx` (the loop to `k`, then block `k`'s record computation, is a prefix of the loop to
  `n > k`), `inPre_sub` (the IN prefix keeps a log inclusion of the continuations), **`jcRecOC_sub`** (`jcRecOC … k`'s
  log is in the recording pass's, `k < nb`);
* the record inside: **`recOC_cases`** (block `k`'s record is `[]`, or the frame decoded and the record is the block
  computation's), **`jcBlkOCT_term`** (the block computation's record is its terminal part's, at the transcript `tM`
  after the block's pre-operations; the terminal part's log is in the block's), **`jcTermOCHT_sub`** (when the terminal
  part's record is not empty, the bind and the plan digest's queries are in its log);
* at J: **`vOCJsTG_recHd`**: block `k`'s record in `vOCJsTG`'s output is `[]`, or it starts with the absorb of the plan
  digest `jcContextOC cfg.kOpen cfg.later r.2.1`, the bind having accepted with `r` from the transcript `tM`, and the
  bind's and the plan's queries are in the pass's log.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Sub` holds from a computation with an empty log
(`fxSub_ok`); failure fixture: a one-query computation's log is not in an empty log (`fxSub_fail`). No probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingTR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwHead
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spLoopF spLoopF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg LaterTail)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_log wBind wLift wRet wOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcBlkOCT jcTermOCHT jcTermTowerOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run parentOp FirstOCTH jcTermOCHT_hd)

/-! ## 1. Log inclusion -/

section Sub

variable {I O : Type} (G : I → O)

/-- **Every query of `A`'s log at `G` is one of `B`'s.** -/
def Sub {α β : Type} (A : OC I O α) (B : OC I O β) : Prop :=
  ∀ q ∈ (A.runLog G).2, q ∈ (B.runLog G).2

variable {α β γ δ : Type}

theorem sub_refl (A : OC I O α) : Sub G A A := fun _ h => h

theorem sub_trans {A : OC I O α} {B : OC I O β} {C : OC I O γ} (h1 : Sub G A B) (h2 : Sub G B C) : Sub G A C :=
  fun q hq => h2 q (h1 q hq)

theorem sub_ret (a : α) (B : OC I O β) : Sub G (OC.ret a) B := by
  intro q hq
  simp [OC.runLog] at hq

theorem sub_bind_l (A : OC I O α) (f : α → OC I O β) : Sub G A (A.bind f) := by
  intro q hq
  rw [OC.runLog_bind]
  exact List.mem_append_left _ hq

theorem sub_bind_r {B : OC I O β} (A : OC I O α) (f : α → OC I O γ) (h : Sub G B (f (A.run G))) :
    Sub G B (A.bind f) := by
  intro q hq
  rw [OC.runLog_bind]
  exact List.mem_append_right _ (h q hq)

theorem sub_bindS (A : OC I O γ) (f : γ → OC I O α) (g : γ → OC I O β) (h : Sub G (f (A.run G)) (g (A.run G))) :
    Sub G (A.bind f) (A.bind g) := by
  intro q hq
  rw [OC.runLog_bind] at hq ⊢
  rcases List.mem_append.mp hq with h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (h q h1)

theorem sub_wBind_l {B : OC I O δ} (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op)) (h : Sub G B A) :
    Sub G B (wBind A k) :=
  sub_trans G h (sub_bind_l G A _)

theorem sub_wBind_r {B : OC I O δ} (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op))
    (h : Sub G B (k (A.run G).1)) : Sub G B (wBind A k) :=
  sub_bind_r G A _ (sub_trans G h (sub_bind_l G _ _))

end Sub

/-! ## 2. The loop's log -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
  (o0 : JOut) (segs : List Bytes)

/-- The loop's step at `y` and block `j`'s record computation at `y` have one log. -/
theorem step_log (j : ℕ) (y : Tr × List Op) :
    (((match segs[j + 1]? with
      | none => OC.ret y
      | some raw => (posC y.1).bind fun p => (decFC j raw b p).bind fun od =>
        match od with
        | none => OC.ret y
        | some d => (prjB blkOCT j d.1 y.1).bind fun z => OC.ret (z.2, y.2 ++ z.1)) :
          OC (QB L) Dig (Tr × List Op)).runLog G).2
      = ((recOC decFC posC b blkOCT segs j y).runLog G).2 := by
  unfold recOC
  rcases segs[j + 1]? with _ | raw
  · rfl
  · dsimp only
    rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
    congr 2
    rcases (decFC j raw b ((posC y.1).run G)).run G with _ | d
    · rfl
    · dsimp only
      rw [runLog_bindRet, runLog_bindRet]
      exact (prj_log G _).symm

/-- **One loop step's log** is block `j`'s record computation's at the loop's state. -/
theorem loop_log_succ (x : Tr × List Op) (j : ℕ) :
    ((jcLoopOC decFC posC b (prjB blkOCT) segs x (j + 1)).runLog G).2
      = ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).runLog G).2
        ++ ((recOC decFC posC b blkOCT segs j ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G)).runLog G).2 := by
  rw [jcLoopOC, OC.runLog_bind]
  congr 1
  exact step_log G decFC posC b blkOCT segs j _

/-- **The recording loop's log is the loop's.** -/
theorem spLoopT_log (x : Tr × List Op) : ∀ n,
    ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).runLog G).2
      = ((jcLoopOC decFC posC b (prjB blkOCT) segs x n).runLog G).2
  | 0 => rfl
  | n + 1 => by
    have h1 : ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1
        = (jcLoopOC decFC posC b (prjB blkOCT) segs x n).run G := by
      rw [spLoopT_fst, spLoopF_run]
    rw [spLoopT, OC.runLog_bind, spLoopT_log x n, loop_log_succ]
    congr 1
    rw [← h1]
    generalize (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = s
    unfold spStepT recOC
    rcases segs[n + 1]? with _ | raw
    · rfl
    · dsimp only
      rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
      congr 2
      rcases (decFC n raw b ((posC s.1.1.1).run G)).run G with _ | d
      · rfl
      · dsimp only
        rw [runLog_bindRet, runLog_bindRet]

/-- **The loop to `k`, then block `k`'s record computation, is a prefix of the loop to `n > k`.** -/
theorem loop_log_pfx (x : Tr × List Op) (k : ℕ) : ∀ n, k < n →
    ((jcLoopOC decFC posC b (prjB blkOCT) segs x k).runLog G).2
        ++ ((recOC decFC posC b blkOCT segs k ((jcLoopOC decFC posC b (prjB blkOCT) segs x k).run G)).runLog G).2
      <+: ((jcLoopOC decFC posC b (prjB blkOCT) segs x n).runLog G).2
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [loop_log_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact (loop_log_pfx x k n h').trans (List.prefix_append _ _)
    · subst h'
      exact List.prefix_refl _

/-- **The IN prefix keeps a log inclusion of its continuations.** -/
theorem inPre_sub {β γ : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (d1 : β) (d2 : γ)
    (c1 : Tr → Tr × List Op → OC (QB L) Dig β) (c2 : Tr → Tr × List Op → OC (QB L) Dig γ)
    (h : ∀ t0 x, Sub G (c1 t0 x) (c2 t0 x)) :
    Sub G (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c1)
      (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d2 c2) := by
  unfold inPre
  refine sub_bindS G _ _ _ (sub_bindS G _ _ _ ?_)
  rcases segs[0]? with _ | raw0
  · exact sub_ret G _ _
  · refine sub_bindS G _ _ _ (sub_bindS G _ _ _ ?_)
    rcases (decInC raw0 (st0 _) _).run G with _ | d
    · exact sub_ret G _ _
    · exact sub_bindS G _ _ _ (h _ _)

/-- **`jcRecOC … k`'s log is in the recording pass's** (`k < nb`). -/
theorem jcRecOC_sub (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (k : ℕ) (hk : k < nb) :
    Sub G (jcRecOC decFC posC blkOCT segs domain key hdr inOps inLen stmtD0 st0 decInC k)
      (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs) := by
  refine inPre_sub G posC segs domain key hdr inOps inLen stmtD0 st0 decInC _ _ _ _ fun t0 x => ?_
  intro q hq
  rw [OC.runLog_bind] at hq
  rw [OC.runLog_bind, spLoopT_log]
  obtain ⟨s, hs⟩ := loop_log_pfx G decFC posC (st0 t0) blkOCT segs x k nb hk
  refine List.mem_append_left _ ?_
  rw [← hs]
  exact List.mem_append_left _ hq

/-- **The IN prefix's value is its default, or a continuation's whose log is in the prefix's.** -/
theorem inPre_cases {β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (d1 : β)
    (c : Tr → Tr × List Op → OC (QB L) Dig β) :
    (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c).run G = d1
      ∨ ∃ t0 x, (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c).run G = (c t0 x).run G
        ∧ Sub G (c t0 x) (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c) := by
  unfold inPre
  simp only [OC.run_bind]
  rcases h0 : segs[0]? with _ | raw0
  · exact Or.inl rfl
  · dsimp only
    simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 _) _).run G with _ | d
    · exact Or.inl rfl
    · right
      set T0 := (jOpsOC ((Replay.jcNewOC (L := L) domain key).run G) hdr).run G with hT0
      refine ⟨T0, ((jcOpsN (2 + inLen) T0 (jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1)).run G,
        hdr ++ jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1), ?_, ?_⟩
      · dsimp only
        rw [OC.run_bind]
      · refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [← hT0]
        refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [hd]
        exact sub_bind_r G _ _ (sub_refl G _)

end Loop

/-! ## 3. The record inside the pass -/

section Rec

variable {L : ℕ} {Bytes : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (segs : List Bytes)

/-- **Block `k`'s record is `[]`, or the frame decoded and the record is the block computation's** (whose log is in
the record computation's). -/
theorem recOC_cases (k : ℕ) (y : Tr × List Op) :
    ((recOC decFC posC b blkOCT segs k y).run G = [])
      ∨ ∃ fr : Core × Option (List UInt8), (recOC decFC posC b blkOCT segs k y).run G
          = ((blkOCT k fr y.1).run G).2 ∧ Sub G (blkOCT k fr y.1) (recOC decFC posC b blkOCT segs k y) := by
  unfold recOC
  rcases segs[k + 1]? with _ | raw
  · exact Or.inl rfl
  · dsimp only
    rcases hd : (decFC k raw b ((posC y.1).run G)).run G with _ | d
    · left
      rw [OC.run_bind, OC.run_bind, hd]
      rfl
    · right
      refine ⟨d.1, ?_, ?_⟩
      · rw [OC.run_bind, OC.run_bind, hd]
        dsimp only
        rw [OC.run_bind]
        rfl
      · refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [hd]
        exact sub_bind_l G _ _

end Rec

section Blk

variable {L : ℕ} {SrcC FP : Type} (G : QB L → Dig)

/-- **The block computation's record is its terminal part's**, at the transcript `tM` after the block's
pre-operations; the terminal part's log is in the block's. -/
theorem jcBlkOCT_term (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ∃ (t0 : Tr) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr),
      t0 = (jcOpsN 2 t (jStageOps j (bdig0 j))).run G
      ∧ sc = (srcOC j fr t0).run G
      ∧ tM = (jcOpsN (nB j) t0 (jcPreOps J mS j fr)).run G
      ∧ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).run G).2 = ((termOCT j fr sc tM).run G).2
      ∧ Sub G (termOCT j fr sc tM) (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · unfold jcBlkOCT
    simp only [wBind_rec, wLift_run, List.nil_append]
    simp only [wRet, OC.run, List.append_nil]
  · unfold jcBlkOCT
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    exact sub_wBind_l G _ _ (sub_refl G _)

/-- **When the terminal part records, the bind's and the plan digest's queries are in its log**: from the cap, the
wire's decode `d` and the bind's acceptance `r`. -/
theorem jcTermOCHT_sub (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ)
    (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run G = some d)
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G = some r) :
    Sub G (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)
        (jcTermOCHT au tags cfg F nB j fr sc tM)
      ∧ Sub G (jcContextOC (L := L) cfg.kOpen cfg.later r.2.1) (jcTermOCHT au tags cfg F nB j fr sc tM) := by
  unfold jcTermOCHT
  rw [ite_eq_left_iff.mpr (fun h => absurd hcap h)]
  have hd1 : ((wLift (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))).run G).1
      = some d := by
    rw [wLift_run, hd]
  have hr1 : ((wLift (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)).run
      G).1 = some r := by
    rw [wLift_run, hr]
  constructor
  · refine sub_wBind_l G _ _ ?_
    unfold jcTermTowerOCHT wOBind
    refine sub_wBind_r G _ _ ?_
    rw [hd1]
    refine sub_wBind_l G _ _ (sub_bind_l G _ _)
  · refine sub_wBind_l G _ _ ?_
    unfold jcTermTowerOCHT wOBind
    refine sub_wBind_r G _ _ ?_
    rw [hd1]
    refine sub_wBind_r G _ _ ?_
    rw [hr1]
    exact sub_wBind_l G _ _ (sub_bind_l G _ _)

end Blk

/-! ## 4. At J: block `k`'s record heads with the plan digest's absorb -/

section J

variable {L : ℕ} {PB FPj : Type}

/-- **Block `k`'s record in J's recording pass** is `[]`, or it starts with the absorb of the plan digest
`jcContextOC cfg.kOpen cfg.later r.2.1`, the bind having accepted with `r` from the transcript `tM` after block `k`'s
stage and pre-operations from a loop state `t`; the bind's and the plan's queries are in the pass's log. -/
theorem vOCJsTG_recHd (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCTH L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) (k : ℕ)
    (hk : k < blocks) :
    ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs).run G).2.getD
        k [] = []
      ∨ ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (t tM : Tr)
          (r : Tr × Dig × List Fp2) (rest : List Op),
        tM = (jcOpsN (nB k) ((jcOpsN 2 t (jStageOps k (V.blockDigest k))).run G) (jcPreOps J (fun _ => 23) k fr)).run G
        ∧ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs).run
            G).2.getD k [] = parentOp ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run G) :: rest
        ∧ (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G = some r
        ∧ Sub G (jcBindBlockOC (L := L) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)
            (vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs)
        ∧ Sub G (jcContextOC (L := L) cfg.kOpen cfg.later r.2.1)
            (vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs) := by
  rw [vOCJsTG_rec G au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs k hk]
  have hP : Sub G (jcRecOC decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT) segs domain key hdr
      (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn k)
      (vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs) :=
    jcRecOC_sub G decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT) V.blockDigest o0 segs domain key
      hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut k hk
  unfold jcRecOC at hP ⊢
  rcases inPre_cases G posOC segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn []
      (fun t0 x => (jcLoopOC decF posOC (Tr.state t0) (prjB (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT))
        segs x k).bind (recOC decF posOC (Tr.state t0) (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT) segs
          k)) with h1 | ⟨t0, x, h1, hs1⟩
  · exact Or.inl h1
  rw [h1, OC.run_bind]
  have hs2 := sub_trans G (sub_bind_r G _ _ (sub_refl G _)) (sub_trans G hs1 hP)
  rcases recOC_cases G decF posOC (Tr.state t0) (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT) segs k
      ((jcLoopOC decF posOC (Tr.state t0) (prjB (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT)) segs x k).run
        G) with h2 | ⟨fr, h2, hs3⟩
  · exact Or.inl h2
  rw [h2]
  have hs4 := sub_trans G hs3 hs2
  set y := (jcLoopOC decF posOC (Tr.state t0) (prjB (blkOCJT au J V.blockDigest nB d0 tags cfg F.toFirstOCT)) segs x
    k).run G with hy
  obtain ⟨t1, sc, tM, ht1, -, htM, h3, hs5⟩ := jcBlkOCT_term G J (fun _ => 23) V.blockDigest nB
    (SrcSkip.jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F.toFirstOCT nB) k fr y.1
  have hs6 := sub_trans G hs5 hs4
  rcases jcTermOCHT_hd G au tags cfg F nB k fr sc tM with h4 | ⟨d, r, rest, hd, hr, h4⟩
  · left
    show ((jcBlkOCT J (fun _ => 23) V.blockDigest nB (SrcSkip.jcSrcOCs J nB d0)
      (jcTermOCHT au tags cfg F.toFirstOCT nB) k fr y.1).run G).2 = []
    rw [h3, h4]
  · have hcap : sc.2.1.length + sc.2.2.length ≤ nB k := by
      by_contra hc
      have h5 : ((jcTermOCHT au tags cfg F.toFirstOCT nB k fr sc tM).run G).2 = [] := by
        unfold jcTermOCHT
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        rfl
      rw [h5] at h4
      cases h4
    obtain ⟨hB, hC⟩ := jcTermOCHT_sub G au tags cfg F.toFirstOCT nB k fr sc tM hcap d hd r hr
    right
    refine ⟨fr, sc, y.1, tM, r, rest, ?_, ?_, hr, sub_trans G hB hs6, sub_trans G hC hs6⟩
    · rw [htM, ht1]
    · show ((jcBlkOCT J (fun _ => 23) V.blockDigest nB (SrcSkip.jcSrcOCs J nB d0)
        (jcTermOCHT au tags cfg F.toFirstOCT nB) k fr y.1).run G).2 = _
      rw [h3, h4]

end J

/-! ## Non-vacuity -/

section NonVac

/-- A one-query computation. -/
def fxOneQ : OC ℕ ℕ Unit := .ask 0 fun _ => .ret ()

theorem fxSub_ok (n : ℕ) : Sub (fun _ => n) (OC.ret () : OC ℕ ℕ Unit) fxOneQ := sub_ret _ _ _

/-- **Failure fixture**: a one-query computation's log is not in an empty log. -/
theorem fxSub_fail (n : ℕ) : ¬ Sub (fun _ => n) fxOneQ (OC.ret () : OC ℕ ℕ Unit) := by
  intro h
  have h1 := h (0, n) (by simp [fxOneQ, OC.runLog])
  simp [OC.runLog] at h1

/-- The component's non-vacuity (gate convention): an empty log is in a one-query log; the one-query log is not in an
empty one, so `Sub` is not trivial. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := Sub (fun _ => n) (OC.ret () : OC ℕ ℕ Unit) fxOneQ ∧ ¬ Sub (fun _ => n) fxOneQ (OC.ret () : OC ℕ ℕ Unit)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fxSub_ok 0, fxSub_fail 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ
