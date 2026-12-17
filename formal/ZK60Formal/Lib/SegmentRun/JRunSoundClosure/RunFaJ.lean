/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `RungTrJ.TermW`'s run-chain clauses, part 1: **the run
transcript of the recording pass is the fresh replay of the recorded operations** wherever no replay cap cut them.

The pass replays the run in pieces: the fresh start and the header, `bind_root` and IN-C (capped at `2 + inLen`), then
per decoded block the two stage absorbs, the frame's operations (capped at `nB j`) and the tower's (capped at `nB j`);
it records the uncapped operations. Here:

* `frOC` (the fresh replay of a list of operations), **`Fa`** (a loop state is faithful in `B`: its transcript is the
  fresh replay of its operations, whose queries are in `B`'s log), `fa_mono`, **`fa_step`** (one more replay);
* **`inPre_fa`**: the IN prefix's value is its default, or a continuation's at a faithful state (IN-C's cap does not
  cut: `hIn`, `VInJ.jcIn_full` at J);
* `blkT_fst`, `blkT_snd` (the block computation's value and record), **`blk_fa`**: one block from a faithful state,
  when its frame's operations are within the cap: the transcript `tM` before the terminal part is faithful, the
  record is the terminal part's, and when the tower's operations are within the cap too the next state is faithful;
* **`loop_fa`**: the loop's state before block `n` is faithful when no earlier decoded block's replay was cut (`NBj`);
* **`pass_blk`**: in the recording pass `vSingOCT` at a block computation `jcBlkOCT`, when no block before `k` was
  cut (`NBo`, read off the pass's OWN output: its `JOut`s and its per-block operations) and block `k`'s frame
  operations are within the cap, block `k`'s record is `[]`, or block `k` decoded a frame `fr` and: its `JOut` is the
  operations before it with the stage absorbs, its per-block operations are those followed by the frame's and the
  tower's operations, its record is the terminal part's at `tM`, `tM` is faithful in the pass after the stage and
  frame operations, and the terminal part's queries are in the pass's log.

No premise carries a conclusion (`hIn` is a fact of IN-C's decoder shape). Non-vacuity (`nonVacuitySpec`,
`nonVacuity`): the empty list is faithful in its own fresh replay (`fxFa_ok`); failure fixture: a transcript with
counter `1` is not the fresh replay of the empty list (`fxFa_fail`), so the transcript clause is load-bearing. No
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre tailOC outOC outOC_run_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spLoopF spLoopF_run outOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcNewOC jcNewOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_run_app jOpsOC_log_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_log prj_run wBind wLift wRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub sub_refl sub_trans sub_ret sub_bind_l sub_bind_r sub_bindS
  sub_wBind_l sub_wBind_r spLoopT_log loop_log_pfx)

/-! ## 1. Faithful states -/

section Fa

variable {L : ℕ} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)

/-- **The fresh replay of `ops`.** -/
def frOC (ops : List Op) : OC (QB L) Dig Tr := (jcNewOC (L := L) domain key).bind fun tn => jOpsOC tn ops

/-- **`y` is faithful in `B`**: its transcript is the fresh replay of its operations, whose queries are in `B`'s log. -/
def Fa {β : Type} (B : OC (QB L) Dig β) (y : Tr × List Op) : Prop :=
  y.1 = (frOC domain key y.2).run G ∧ Sub G (frOC domain key y.2) B

theorem jcOpsN_eq (n : ℕ) (t : Tr) (ops : List Op) (h : ops.length ≤ n) : jcOpsN (L := L) n t ops = jOpsOC t ops := by
  unfold jcOpsN
  rw [List.take_of_length_le h]

theorem frOC_run (ops : List Op) :
    (frOC (L := L) domain key ops).run G = (jOpsOC ((jcNewOC (L := L) domain key).run G) ops).run G := by
  unfold frOC
  rw [OC.run_bind]

theorem fa_mono {β γ : Type} {B : OC (QB L) Dig β} {B' : OC (QB L) Dig γ} (y : Tr × List Op)
    (h : Fa G domain key B y) (hB : Sub G B B') : Fa G domain key B' y :=
  ⟨h.1, sub_trans G h.2 hB⟩

/-- **One more replay keeps a state faithful.** -/
theorem fa_step {β : Type} (B : OC (QB L) Dig β) (y : Tr × List Op) (e : List Op) (h : Fa G domain key B y)
    (hs : Sub G (jOpsOC y.1 e) B) : Fa G domain key B ((jOpsOC y.1 e).run G, y.2 ++ e) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (jOpsOC ((jcNewOC (L := L) domain key).run G) y.2).run G = y.1 := by
    rw [h1, frOC_run]
  refine ⟨?_, ?_⟩
  · show (jOpsOC y.1 e).run G = (frOC domain key (y.2 ++ e)).run G
    rw [frOC_run, jOpsOC_run_app, h1']
  · intro q hq
    unfold frOC at hq
    rw [OC.runLog_bind, jOpsOC_log_app, h1'] at hq
    rcases List.mem_append.mp hq with h3 | h3
    · exact h2 q (by unfold frOC; rw [OC.runLog_bind]; exact List.mem_append_left _ h3)
    · rcases List.mem_append.mp h3 with h4 | h4
      · exact h2 q (by unfold frOC; rw [OC.runLog_bind]; exact List.mem_append_right _ h4)
      · exact hs q h4

/-- The fresh replay's transcript keeps the key. -/
theorem frOC_key (ops : List Op) : ((frOC (L := L) domain key ops).run G).key = key := by
  rw [frOC_run, jOpsOC_run, runOps_key, jcNewOC_run]
  rfl

/-- The fresh replay's transcript's counter counts the squeezes. -/
theorem frOC_counter (ops : List Op) : ((frOC (L := L) domain key ops).run G).counter = opsCtr 0 ops := by
  rw [frOC_run, jOpsOC_run, runOps_counter, jcNewOC_run]
  rfl

end Fa

/-! ## 2. The IN prefix -/

section In

variable {L : ℕ} {Bytes InSeg : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)

/-- **The IN prefix's value is its default, or a continuation's at a faithful state** whose log is in the prefix's. -/
theorem inPre_fa {β : Type} (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig)
    (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (c : Tr → Tr × List Op → OC (QB L) Dig β)
    (hIn : ∀ a r s, (jBindOps a r ++ inOps s).length ≤ 2 + inLen) :
    (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt c).run G = dflt
      ∨ ∃ t0 x, (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt c).run G = (c t0 x).run G
        ∧ Sub G (c t0 x) (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt c)
        ∧ Fa G domain key (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt c) x := by
  have hF0 : Fa G domain key (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt c)
      ((jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G, hdr) := by
    refine ⟨(frOC_run G domain key hdr).symm, ?_⟩
    unfold inPre frOC
    exact sub_bindS G _ _ _ (sub_bind_l G _ _)
  revert hF0
  unfold inPre
  simp only [OC.run_bind]
  rcases h0 : segs[0]? with _ | raw0
  · intro _
    exact Or.inl rfl
  · intro hF0
    dsimp only
    simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 _) _).run G with _ | d
    · exact Or.inl rfl
    · right
      set T0 := (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G with hT0
      have he := hIn (stmtD0 (st0 T0)) d.2.1 d.1
      refine ⟨T0, ((jcOpsN (2 + inLen) T0 (jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1)).run G,
        hdr ++ jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1), ?_, ?_, ?_⟩
      · dsimp only
        rw [OC.run_bind]
      · refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [← hT0]
        refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [hd]
        exact sub_bind_r G _ _ (sub_refl G _)
      · have hs : Sub G (jOpsOC T0 (jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1))
            ((jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
              (posC t0).bind fun p0 => (decInC raw0 (st0 t0) p0).bind fun od =>
                match od with
                | none => OC.ret dflt
                | some d =>
                  (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
                    c t0 (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)) := by
          refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
          rw [← hT0]
          refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
          rw [hd]
          dsimp only
          rw [jcOpsN_eq _ _ _ he]
          exact sub_bind_l G _ _
        have h1 := fa_step G domain key _ (T0, hdr) _ hF0 hs
        rw [jcOpsN_eq _ _ _ he, List.append_assoc]
        exact h1

end In

/-! ## 3. One block -/

section Blk

variable {L : ℕ} {SrcC FP : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))

theorem jStageOps_length (j : ℕ) (d : Dig) : (jStageOps j d).length = 2 := rfl

/-- **The block computation's value**: the stage, frame and tower operations, and the transcript after their capped
replays. -/
theorem blkT_fst (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).run G).1
      = (jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot
            ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G).2.1
            ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G).2.2
            ((termOCT j fr ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G)
              ((jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G) (jcPreOps J mS j fr)).run G)).run G).1),
        (jcOpsN (nB j) ((jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G) (jcPreOps J mS j fr)).run G)
          (jTowerOps fr.1.aRoot fr.1.hRoot
            ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G).2.1
            ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G).2.2
            ((termOCT j fr ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G)
              ((jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G) (jcPreOps J mS j fr)).run G)).run G).1)).run
          G) := by
  unfold jcBlkOCT
  simp only [wBind_run1, wLift_run]
  rfl

/-- **The block computation's record is the terminal part's.** -/
theorem blkT_snd (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).run G).2
      = ((termOCT j fr ((srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G)).run G)
          ((jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G) (jcPreOps J mS j fr)).run G)).run G).2 := by
  unfold jcBlkOCT
  simp only [wBind_rec, wLift_run, List.nil_append]
  simp only [wRet, OC.run, List.append_nil]

/-- **ONE BLOCK FROM A FAITHFUL STATE**: when the frame's operations are within the cap, the transcript `tM` before the
terminal part is faithful after the stage and frame operations, the value's operations are the stage, frame and tower
operations, the record is the terminal part's (logged in `B`); when the value's operations are within `2 + |frame| +
nB j` (the tower's within the cap) the next state is faithful. -/
theorem blk_fa {β : Type} (B : OC (QB L) Dig β) (j : ℕ) (fr : Core × Option (List UInt8)) (y : Tr × List Op)
    (hy : Fa G domain key B y) (hB : Sub G (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1) B)
    (hpre : (jcPreOps J mS j fr).length ≤ nB j) :
    ∃ (sc : SrcC × List Fp2 × List Fp2) (tM : Tr),
      Fa G domain key B (tM, y.2 ++ (jStageOps j (bdig0 j) ++ jcPreOps J mS j fr))
      ∧ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1).run G).1.1 = jStageOps j (bdig0 j)
          ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termOCT j fr sc tM).run G).1)
      ∧ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1).run G).2 = ((termOCT j fr sc tM).run G).2
      ∧ Sub G (termOCT j fr sc tM) B
      ∧ (((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1).run G).1.1.length ≤ 2 + (jcPreOps J mS j fr).length + nB j →
          Fa G domain key B (((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1).run G).1.2,
            y.2 ++ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1).run G).1.1)) := by
  set t0 := (jcOpsN 2 y.1 (jStageOps j (bdig0 j))).run G with ht0
  set sc := (srcOC j fr t0).run G with hsc
  set tM := (jcOpsN (nB j) t0 (jcPreOps J mS j fr)).run G with htM
  set tw := (termOCT j fr sc tM).run G with htw
  have hv := blkT_fst G J mS bdig0 nB srcOC termOCT j fr y.1
  have hr := blkT_snd G J mS bdig0 nB srcOC termOCT j fr y.1
  rw [← ht0, ← hsc, ← htM, ← htw] at hv
  rw [← ht0, ← hsc, ← htM, ← htw] at hr
  -- the three replays are logged in the block computation
  have hs1 : Sub G (jcOpsN 2 y.1 (jStageOps j (bdig0 j))) (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1) := by
    unfold jcBlkOCT
    exact sub_wBind_l G _ _ (sub_bind_l G _ _)
  have hs2 : Sub G (jcOpsN (nB j) t0 (jcPreOps J mS j fr)) (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1) := by
    unfold jcBlkOCT
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    exact sub_wBind_l G _ _ (sub_bind_l G _ _)
  have hs3 : Sub G (termOCT j fr sc tM) (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1) := by
    unfold jcBlkOCT
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    exact sub_wBind_l G _ _ (sub_refl G _)
  have hs4 : Sub G (jcOpsN (nB j) tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 tw.1))
      (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr y.1) := by
    unfold jcBlkOCT
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    rw [wLift_run]
    refine sub_wBind_r G _ _ ?_
    exact sub_wBind_l G _ _ (sub_bind_l G _ _)
  -- the stage and frame replays are full
  rw [jcOpsN_eq _ _ _ (le_of_eq (jStageOps_length j _))] at hs1 ht0
  have hF1 := fa_step G domain key B y _ hy (sub_trans G hs1 hB)
  rw [← ht0] at hF1
  rw [jcOpsN_eq _ _ _ hpre] at hs2 htM
  have hF2 := fa_step G domain key B (t0, y.2 ++ jStageOps j (bdig0 j)) _ hF1 (sub_trans G hs2 hB)
  rw [← htM, List.append_assoc] at hF2
  refine ⟨sc, tM, hF2, by rw [hv], hr, sub_trans G hs3 hB, fun hlen => ?_⟩
  have htow : (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 tw.1).length ≤ nB j := by
    rw [hv] at hlen
    simp only [List.length_append, jStageOps_length] at hlen
    omega
  rw [jcOpsN_eq _ _ _ htow] at hs4
  have hF3 := fa_step G domain key B (tM, y.2 ++ (jStageOps j (bdig0 j) ++ jcPreOps J mS j fr)) _ hF2
    (sub_trans G hs4 hB)
  rw [hv]
  dsimp only
  rw [jcOpsN_eq _ _ _ htow]
  simp only [List.append_assoc] at hF3 ⊢
  exact hF3

end Blk

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: the empty list is faithful in its own fresh replay. -/
theorem fxFa_ok (G : QB 64 → Dig) :
    Fa G [] none (frOC (L := 64) [] none []) ((frOC (L := 64) [] none []).run G, []) :=
  ⟨rfl, sub_refl G _⟩

/-- **Failure fixture**: a transcript with counter `1` is not the fresh replay of the empty list. -/
theorem fxFa_fail (G : QB 64 → Dig) (d : Dig) :
    ¬ Fa G [] none (frOC (L := 64) [] none []) (⟨d, 1, none⟩, []) := by
  rintro ⟨h, -⟩
  have h2 := congrArg Tr.counter h
  rw [frOC_counter] at h2
  cases h2

/-- The component's non-vacuity (gate convention): the empty list is faithful in its fresh replay; a transcript with
counter `1` is not, so the transcript clause is load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises G := ∀ q, G q = zeroDig
  honestAccepts G := Fa G [] none (frOC (L := 64) [] none []) ((frOC (L := 64) [] none []).run G, [])
    ∧ ¬ Fa G [] none (frOC (L := 64) [] none []) (⟨zeroDig, 1, none⟩, [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, fun _ => rfl, fxFa_ok _, fxFa_fail _ zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ
