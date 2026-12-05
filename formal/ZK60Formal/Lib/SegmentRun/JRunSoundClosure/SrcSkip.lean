/-
D102 step 7, J7 closure, item 3 (Neon's ruling, option (c)): **the source part's skip-on-error twin** and its
query-level replay.

`SrcRep.jcSlotStepOC` absorbs `pb-term` even when the slot's sumcheck stopped with an error; that query is then a link
at the stopped transcript, not the next item of the run chain. The twin asks it only on an accepted sumcheck:

* `jcSlotTailOCs` (the slot's tail: `pb-term` and `jcJSlotStepX` on an accepted sumcheck, `jcJSlotStepX` at the
  stopped transcript otherwise), `jcSlotStepOCs`, `jcSlotsLoopOCs`, `jcSrcOCs` (new definitions; `SrcRep` untouched);
* the slot function's decomposition `jcSlotStepX_okD` / `jcJSlotStepX_okD` (an accepted slot read an accepted sumcheck
  and returns the transcript after `pb-term`) and `jcSlotStepX_t6` / `jcJSlotStepX_t6` (on a stopped sumcheck the slot's
  value does not read the transcript after `pb-term`);
* **THE RUN EQUATIONS AGAINST THE ORIGINALS**: `jcSlotTailOCs_run`, **`jcSlotStepOCs_run_eq`** (`(jcSlotStepOCs …).run
  G = (jcSlotStepOC …).run G` on every oracle), **`jcSlotsLoopOCs_run_eq`**, **`jcSrcOCs_run_eq`**, and to the
  executable (`jcSlotStepOCs_run`, `jcSlotsLoopOCs_run`); the twin changes only which queries are logged on the error
  path; budgets unchanged (`jcSlotStepOCs_bounded`, `jcSlotsLoopOCs_bounded`, `jcSrcOCs_bounded`);
* `RepP H x t ops ok out` (`x`'s log is the replay `jOpsOC t` of a prefix of `ops`; when `ok` holds of its value it
  replayed all of `ops` and `out` of its value is the transcript after them), `repP_ops`, `repP_stop`, `repP_nil`,
  `repP_map`, **`repP_bind`**, `repP_congr`; the components `repP_sq`, `repP_ab`, `repP_chVec`, `repP_scLoop`,
  `repP_scVerify`, `repP_slot` (one twin slot replays `slotPreOps ++ scOps ++ [termOp]`), `repP_loop` (`fullOps`);
* **`jcSrcOCs_log`**: at every oracle the twin source part's log IS the replay `jOpsOC t0` of a prefix of the block's
  frame operations `jcPreOps`; **`jcSrcOCs_posOK`**: so, on J's forest, from a transcript at position `m` of a listed
  replay chain whose next items are `jcPreOps`'s, it meets `PosOK` with NO counted position (`VPos.jOpsOC_posOK`);
* **`jcBlkRepH_of_run`**, `jcBlkOC_run_src`, **`jcInst_blkRepShieldS`**: `JcBlkRepH` at the installed public instance
  with the twin source part, no premise (from `RepInstP.jcInst_blkRepShield` by the run equation).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256`, a sumcheck verdict that stopped (`fxSv`, an error) makes the
twin's tail ask NOTHING (`fxTail_ok`: bounded by `0`, value equal to the original tail's), while the original tail asks
the `pb-term` absorb (`fxTail_fail`: the original is not bounded by `0`); the skip is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepInstP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VPos
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip

open ZK60
open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK jOpsOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jOpsOC_append4)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData shieldPublic)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP NIt)

/-! ## 1. One slot's value on a stopped sumcheck -/

section Pure

/-- **An accepted slot read an accepted sumcheck and returns the transcript after `pb-term`.** -/
theorem jcSlotStepX_okD (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc) (t' : Tr)
    (h : jcSlotStepX P s hist sp acc dr ct sv t6 = .ok (r, a, t')) : t' = t6 ∧ ∃ v, sv.1 = .ok v := by
  unfold jcSlotStepX at h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨u1, -, h⟩ := ex_bind_ok h
  obtain ⟨u2, -, h⟩ := ex_bind_ok h
  obtain ⟨u3, -, h⟩ := ex_bind_ok h
  obtain ⟨claimed, -, h⟩ := ex_bind_ok h
  obtain ⟨fr, hfr, h⟩ := ex_bind_ok h
  have hsv := scCheck_ok hfr
  obtain ⟨fin, rhoFull⟩ := fr
  obtain ⟨vals, -, h⟩ := ex_bind_ok h
  obtain ⟨u4, -, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  exact ⟨rfl, _, hsv⟩

/-- **The same for `jSlotStep`'s function of its reads.** -/
theorem jcJSlotStepX_okD (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc)
    (new : List (Lane × TermClaim)) (t' : Tr) (h : jcJSlotStepX P k s hist sp acc dr ct sv t6 = .ok (r, a, new, t')) :
    t' = t6 ∧ ∃ v, sv.1 = .ok v := by
  unfold jcJSlotStepX at h
  obtain ⟨u, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, h⟩ := ex_bind_ok h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨cl, recs⟩, -, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, rfl⟩ := h
  exact jcSlotStepX_okD P s hist sp acc dr ct sv t6 r1 a1 t1 hs

/-- **On a stopped sumcheck the slot's value does not read the transcript after `pb-term`.** -/
theorem jcSlotStepX_t6 (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (e : ScErr) (he : sv.1 = .error e) (t6 t6' : Tr) :
    jcSlotStepX P s hist sp acc dr ct sv t6 = jcSlotStepX P s hist sp acc dr ct sv t6' := by
  simp only [jcSlotStepX, he, scCheck, jcExB_err]

theorem jcJSlotStepX_t6 (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (e : ScErr) (he : sv.1 = .error e) (t6 t6' : Tr) :
    jcJSlotStepX P k s hist sp acc dr ct sv t6 = jcJSlotStepX P k s hist sp acc dr ct sv t6' := by
  unfold jcJSlotStepX
  rw [jcSlotStepX_t6 P s hist sp acc dr ct sv e he t6 t6']

end Pure

/-! ## 2. The twins and their run equations against the originals -/

section Twin

variable {L : ℕ}

/-- **The slot's tail, skipping `pb-term` on a stopped sumcheck.** -/
def jcSlotTailOCs (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) :
    OC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  match sv.1 with
  | .error _ => .ret (jcJSlotStepX P k s hist sp acc dr ct sv sv.2)
  | .ok _ => (jcAbOC sv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
      .ret (jcJSlotStepX P k s hist sp acc dr ct sv t6)

/-- **One J slot, skipping `pb-term` on a stopped sumcheck** (`SrcRep.jcSlotStepOC`'s twin). -/
def jcSlotStepOCs (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    OC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
    (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
      (jcSqOC t2).bind fun sq =>
        (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
          (jcScVerifyOC (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2
              ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
            jcSlotTailOCs P k s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv

theorem jcSlotTailOCs_run (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) :
    (jcSlotTailOCs (L := L) P k s hist sp acc dr ct sv).run G
      = jcJSlotStepX P k s hist sp acc dr ct sv
          ((jcAbOC (L := L) sv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).run G) := by
  rcases sv with ⟨_ | v, t⟩
  · exact jcJSlotStepX_t6 P k s hist sp acc dr ct _ _ rfl _ _
  · show ((jcAbOC (L := L) t labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
      (OC.ret (jcJSlotStepX P k s hist sp acc dr ct (.ok v, t) t6) : OC (QB L) Dig _)).run G = _
    rw [OC.run_bind]
    rfl

/-- **THE RUN EQUATION AGAINST THE ORIGINAL**: the twin slot's value is `jcSlotStepOC`'s, on every oracle. -/
theorem jcSlotStepOCs_run_eq (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) : (jcSlotStepOCs (L := L) P k s hist sp acc t).run G = (jcSlotStepOC (L := L) P k s hist sp acc t).run G := by
  unfold jcSlotStepOCs jcSlotStepOC
  simp only [OC.run_bind, jcSlotTailOCs_run, OC.run]

theorem jcSlotStepOCs_run (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) : (jcSlotStepOCs (L := L) P k s hist sp acc t).run G = jSlotStep (liftH G) P k s hist sp acc t := by
  rw [jcSlotStepOCs_run_eq, jcSlotStepOC_run]

theorem jcSlotTailOCs_bounded (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) :
    (jcSlotTailOCs (L := L) P k s hist sp acc dr ct sv).Bounded 1 := by
  rcases sv with ⟨_ | v, t⟩
  · trivial
  · exact OC.Bounded.mono (OC.Bounded.bind (q := 0) (jcAbOC_bounded (L := L) t _ _) fun _ => trivial) (by omega)

theorem jcSlotStepOCs_bounded (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    (jcSlotStepOCs (L := L) P k s hist sp acc t).Bounded (jcSlotB P s) := by
  have hb : (jcSlotStepOCs (L := L) P k s hist sp acc t).Bounded (P.draws s + (1 + (1 + (1 +
      (2 * ((slotShape P s).1 + (slotShape P s).2.1) + 1))))) :=
    OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) dr.2 _ _) fun t2 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq =>
          OC.Bounded.bind (jcAbOC_bounded (L := L) sq.2 _ _) fun t4 =>
            OC.Bounded.bind (jcScVerifyOC_bounded (L := L) _ _ _ sp.rounds t4) fun sv =>
              jcSlotTailOCs_bounded P k s hist sp acc dr _ sv
  refine hb.mono ?_
  unfold jcSlotB
  omega

/-- **The slot loop with the twin slot.** -/
def jcSlotsLoopOCs (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr →
      OC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t => .ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: sps, acc, ios, t =>
    (jcSlotStepOCs P k s (histOf b g a recs) sp acc t).bind fun x =>
      match x with
      | .error e => .ret (.error e)
      | .ok (r, acc', new, t') => jcSlotsLoopOCs P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

theorem jcSlotsLoopOCs_run_eq (G : QB L → Dig) (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (jcSlotsLoopOCs (L := L) P k b g a recs s sps acc ios t).run G
        = (jcSlotsLoopOC (L := L) P k b g a recs s sps acc ios t).run G
  | recs, s, [], acc, ios, t => rfl
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcSlotsLoopOCs, jcSlotsLoopOC, OC.run_bind, jcSlotStepOCs_run_eq]
    cases (jcSlotStepOC (L := L) P k s (histOf b g a recs) sp acc t).run G with
    | error e => rfl
    | ok x =>
      obtain ⟨r, acc', new, t'⟩ := x
      exact jcSlotsLoopOCs_run_eq G P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

theorem jcSlotsLoopOCs_run (G : QB L → Dig) (P : BlockParams) (k : ℕ) (b g a : Fp2) (recs : List SlotRec) (s : ℕ)
    (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr) :
    (jcSlotsLoopOCs (L := L) P k b g a recs s sps acc ios t).run G = jSlotsLoop (liftH G) P k b g a recs s sps acc ios t := by
  rw [jcSlotsLoopOCs_run_eq, jcSlotsLoopOC_run]

theorem jcSlotsLoopOCs_bounded (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (jcSlotsLoopOCs (L := L) P k b g a recs s sps acc ios t).Bounded (jcSlotsB P s sps.length)
  | recs, s, [], acc, ios, t => trivial
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcSlotsLoopOCs, List.length_cons, jcSlotsB]
    refine OC.Bounded.bind (jcSlotStepOCs_bounded P k s _ sp acc t) fun x => ?_
    cases x with
    | error e => trivial
    | ok x =>
      obtain ⟨r, acc', new, t'⟩ := x
      exact jcSlotsLoopOCs_bounded P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

variable {SrcC FP : Type}

/-- **Block `j`'s source part with the twin slot loop** (`SrcRep.jcSrcOC`'s twin). -/
def jcSrcOCs (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t0 : Tr) : OC (QB L) Dig (SrcC × List Fp2 × List Fp2) :=
  if fr.1.slots.length ≤ nB j then
    (jcOpsN 7 t0 (jRootOpsA (J j).srcA fr.1)).bind fun t1 =>
      (jcSqOC t1).bind fun b =>
        (jcSqOC b.2).bind fun g =>
          (jcSqOC g.2).bind fun a =>
            (jcOpsN 6 a.2 (jRootOpsH (J j).srcH fr.1)).bind fun tH =>
              (jcSlotsLoopOCs (J j).P j (challengeFp2Of b.1) (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0
                  fr.1.slots {} [] tH).bind fun res =>
                .ret (jcSrcOut (J j) d0 res)
  else .ret d0

theorem jcSrcOCs_run_eq (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t0 : Tr) :
    (jcSrcOCs (L := L) J nB d0 j fr t0).run G = (jcSrcOC (L := L) J nB d0 j fr t0).run G := by
  unfold jcSrcOCs jcSrcOC
  split_ifs
  · simp only [OC.run_bind, jcSlotsLoopOCs_run_eq]
  · rfl

theorem jcSrcOCs_bounded (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t0 : Tr) :
    (jcSrcOCs (L := L) J nB d0 j fr t0).Bounded (16 + jcSlotsB (J j).P 0 (nB j)) := by
  by_cases hl : fr.1.slots.length ≤ nB j
  · have hb : (jcSrcOCs (L := L) J nB d0 j fr t0).Bounded (7 + (1 + (1 + (1 + (6 + (jcSlotsB (J j).P 0 (nB j)
        + 0)))))) := by
      rw [jcSrcOCs, ite_eq_left_of_eq_true _ _ (eq_true hl)]
      exact OC.Bounded.bind (jcOpsN_bounded (L := L) 7 t0 _) fun t1 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun b =>
          OC.Bounded.bind (jcSqOC_bounded (L := L) b.2) fun g =>
            OC.Bounded.bind (jcSqOC_bounded (L := L) g.2) fun a =>
              OC.Bounded.bind (jcOpsN_bounded (L := L) 6 a.2 _) fun tH =>
                OC.Bounded.bind (OC.Bounded.mono (jcSlotsLoopOCs_bounded (L := L) (J j).P j (challengeFp2Of b.1)
                    (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0 fr.1.slots {} [] tH)
                    (jcSlotsB_mono (J j).P 0 _ _ hl)) fun res =>
                  (trivial : OC.Bounded (OC.ret (jcSrcOut (J j) d0 res) : OC (QB L) Dig _) 0)
    exact hb.mono (by omega)
  · rw [jcSrcOCs, ite_eq_right_of_eq_false _ _ (eq_false hl)]
    trivial

end Twin

/-! ## 3. Replaying a prefix of the operations (query level) -/

section RepP

variable {L : ℕ} {α β : Type} (H : QB L → Dig)

/-- **`x` replays a prefix of `ops` from `t`**: its log is the log of `jOpsOC t` of a prefix of `ops`; when `ok` holds
of its value it replayed all of `ops` and `out` of its value is the transcript after them. -/
structure RepP (x : OC (QB L) Dig α) (t : Tr) (ops : List Op) (ok : α → Prop) (out : α → Tr) : Prop where
  pfx : ∃ n, (x.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2
  full : ok (x.run H) → (x.runLog H).2 = ((jOpsOC t ops).runLog H).2 ∧ out (x.run H) = (jOpsOC t ops).run H

theorem jOpsOC_log_app (t : Tr) (a b : List Op) :
    ((jOpsOC (L := L) t (a ++ b)).runLog H).2
      = ((jOpsOC t a).runLog H).2 ++ ((jOpsOC ((jOpsOC t a).run H) b).runLog H).2 := by
  rw [jOpsOC_append4, OC.runLog_bind]

theorem jOpsOC_run_app (t : Tr) (a b : List Op) :
    (jOpsOC (L := L) t (a ++ b)).run H = (jOpsOC ((jOpsOC t a).run H) b).run H := by
  rw [jOpsOC_append4, OC.run_bind]

theorem take_len_app (a b : List Op) : ∀ n, (a ++ b).take (a.length + n) = a ++ b.take n := by
  induction a with
  | nil => intro n; simp
  | cons x a ih =>
    intro n
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.take_succ_cons, ih, List.cons_append]

/-- A prefix of `a` is a prefix of `a ++ b`. -/
theorem take_pfx (a b : List Op) (n : ℕ) : ∃ m, a.take n = (a ++ b).take m := by
  by_cases hn : n ≤ a.length
  · exact ⟨n, (List.take_append_of_le_length hn).symm⟩
  · refine ⟨a.length, ?_⟩
    rw [List.take_of_length_le (by omega), List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]

theorem repP_ops (t : Tr) (ops : List Op) : RepP H (jOpsOC (L := L) t ops) t ops (fun _ => True) (fun t => t) :=
  ⟨⟨ops.length, by rw [List.take_of_length_le (le_refl _)]⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem repP_stop (a : α) (t : Tr) (ops : List Op) {ok : α → Prop} (out : α → Tr) (hna : ¬ ok a) :
    RepP H (OC.ret a : OC (QB L) Dig α) t ops ok out :=
  ⟨⟨0, rfl⟩, fun h => absurd h hna⟩

theorem repP_nil (a : α) (t : Tr) {ok : α → Prop} {out : α → Tr} (hout : ok a → out a = t) :
    RepP H (OC.ret a : OC (QB L) Dig α) t [] ok out :=
  ⟨⟨0, rfl⟩, fun h => ⟨rfl, hout h⟩⟩

theorem repP_map {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hx : RepP H x t ops ok out) (g : α → β) {ok' : β → Prop} {out' : β → Tr}
    (hg : ∀ a, ok' (g a) → ok a ∧ out' (g a) = out a) : RepP H (x.bind fun a => OC.ret (g a)) t ops ok' out' := by
  have hlog : ((x.bind fun a => OC.ret (g a)).runLog H).2 = (x.runLog H).2 := by
    rw [OC.runLog_bind]
    exact List.append_nil _
  have hrun : (x.bind fun a => OC.ret (g a)).run H = g (x.run H) := OC.run_bind H x _
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := hx.1
    exact ⟨n, hlog.trans hn⟩
  · rw [hrun] at h ⊢
    obtain ⟨h1, h2⟩ := hg _ h
    obtain ⟨h3, h4⟩ := hx.2 h1
    exact ⟨hlog.trans h3, h2.trans h4⟩

/-- **Sequential composition**: `x` replays a prefix of `ops1`; on its accepted values `f` replays a prefix of `ops2`
from `x`'s output transcript; on the others `f` asks nothing and is not accepted. -/
theorem repP_bind {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} {t : Tr} {ops1 ops2 : List Op}
    {ok1 : α → Prop} {out1 : α → Tr} {ok2 : β → Prop} {out2 : β → Tr} (hx : RepP H x t ops1 ok1 out1)
    (hf : ok1 (x.run H) → RepP H (f (x.run H)) (out1 (x.run H)) ops2 ok2 out2)
    (hn : ¬ ok1 (x.run H) → ((f (x.run H)).runLog H).2 = [] ∧ ¬ ok2 ((f (x.run H)).run H)) :
    RepP H (x.bind f) t (ops1 ++ ops2) ok2 out2 := by
  have hlog : ((x.bind f).runLog H).2 = (x.runLog H).2 ++ ((f (x.run H)).runLog H).2 := OC.runLog_bind H x f
  have hrun : (x.bind f).run H = (f (x.run H)).run H := OC.run_bind H x f
  by_cases h1 : ok1 (x.run H)
  · obtain ⟨hl1, ho1⟩ := hx.2 h1
    obtain ⟨⟨n, hn2⟩, hf2⟩ := hf h1
    refine ⟨⟨ops1.length + n, ?_⟩, fun h2 => ?_⟩
    · rw [hlog, hl1, hn2, ho1, take_len_app, jOpsOC_log_app]
    · rw [hrun] at h2 ⊢
      obtain ⟨hl2, ho2⟩ := hf2 h2
      rw [ho1] at hl2 ho2
      exact ⟨by rw [hlog, hl1, hl2, jOpsOC_log_app], by rw [ho2, jOpsOC_run_app]⟩
  · obtain ⟨n, hn1⟩ := hx.1
    obtain ⟨hz, hno⟩ := hn h1
    obtain ⟨m, hm⟩ := take_pfx ops1 ops2 n
    refine ⟨⟨m, ?_⟩, fun h2 => absurd (by rw [hrun] at h2; exact h2) hno⟩
    rw [hlog, hz, List.append_nil, hn1, hm]

theorem repP_congr {x : OC (QB L) Dig α} {t : Tr} {ops ops' : List Op} {ok : α → Prop} {out : α → Tr}
    (h : ops = ops') (hx : RepP H x t ops ok out) : RepP H x t ops' ok out :=
  h ▸ hx

/-! ### The components -/

theorem jcSqOC_eqOps (t : Tr) : jcSqOC (L := L) t = (jOpsOC t [.squeeze]).bind fun t' => OC.ret (t'.state, t') := by
  unfold jcSqOC
  by_cases h : (squeezeMsg t.state t.counter).length ≤ L
  · simp only [jOpsOC, h, ↓reduceDIte]
    rfl
  · simp only [jOpsOC, h, ↓reduceDIte]
    rfl

theorem repP_opsN (n : ℕ) (t : Tr) (ops : List Op) :
    RepP H (jcOpsN (L := L) n t ops) t (ops.take n) (fun _ => True) (fun t => t) :=
  repP_ops H t _

theorem repP_sq (t : Tr) : RepP H (jcSqOC (L := L) t) t [.squeeze] (fun _ => True) Prod.snd := by
  rw [jcSqOC_eqOps]
  exact repP_map H (repP_ops H t _) _ (fun _ _ => ⟨trivial, rfl⟩)

theorem repP_ab (t : Tr) (l x : List UInt8) :
    RepP H (jcAbOC (L := L) t l x) t [.absorb l x] (fun _ => True) (fun t => t) :=
  repP_ops H t [.absorb l x]

theorem repP_chVec : ∀ (t : Tr) (n : ℕ), RepP H (jcChVecOC (L := L) t n) t (drawOps n) (fun _ => True) Prod.snd
  | t, 0 => repP_nil H _ t (fun _ => rfl)
  | t, n + 1 => by
    show RepP H ((jcSqOC (L := L) t).bind fun r => (jcChVecOC r.2 n).bind fun rs =>
      OC.ret (challengeFp2Of r.1 :: rs.1, rs.2)) t ([.squeeze] ++ drawOps n) _ _
    exact repP_bind H (repP_sq H t) (fun _ => repP_map H (repP_chVec _ n) _ (fun _ _ => ⟨trivial, rfl⟩))
      (fun h => absurd trivial h)

theorem repP_scLoop (degree : ℕ) :
    ∀ (j : ℕ) (claim : Fp2) (chs : List Fp2) (rounds : List (List Fp2)) (t : Tr),
      RepP H (jcScLoopOC (L := L) degree j claim chs rounds t) t (scOps rounds) (fun r => ∃ v, r.1 = .ok v) Prod.snd
  | _, claim, chs, [], t => repP_nil H _ t (fun _ => rfl)
  | j, claim, chs, s :: ss, t => by
    have hops : scOps (s :: ss) = [.absorb scLabel (s.flatMap Fp2.toBytes)] ++ ([.squeeze] ++ scOps ss) := by
      simp only [scOps, List.flatMap_cons]
      rfl
    rw [hops]
    simp only [jcScLoopOC]
    by_cases h1 : s.length ≠ degree + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rcases h0 : s[0]? with _ | s0 <;> rcases h2 : s[1]? with _ | s1
      · exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
      · exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
      · exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
      · dsimp only
        by_cases h3 : s0.add s1 ≠ claim
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          exact repP_bind H (repP_ab H t _ _) (fun _ => repP_bind H (repP_sq H _)
            (fun _ => repP_scLoop degree _ _ _ ss _) (fun h => absurd trivial h)) (fun h => absurd trivial h)

theorem repP_scVerify (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    RepP H (jcScVerifyOC (L := L) claimed degree nRounds rounds t) t (scOps rounds) (fun r => ∃ v, r.1 = .ok v)
      Prod.snd := by
  unfold jcScVerifyOC
  by_cases h : rounds.length ≠ nRounds
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact repP_stop H _ t _ _ (by rintro ⟨v, hv⟩; cases hv)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact repP_scLoop H degree 0 claimed [] rounds t

/-- An accepted result. -/
def ExOk {ε γ : Type} (r : Except ε γ) : Prop := ∃ v, r = .ok v

/-- The transcript an accepted result carries (`t0` otherwise). -/
def exOut {ε γ : Type} (t0 : Tr) (f : γ → Tr) : Except ε γ → Tr
  | .ok v => f v
  | .error _ => t0

theorem repP_tail_ok (t0 : Tr) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (hok : ∃ v, sv.1 = .ok v) :
    RepP H (jcSlotTailOCs (L := L) P k s hist sp acc dr ct sv) sv.2 [termOp sp] ExOk
      (exOut t0 (fun v => v.2.2.2)) := by
  obtain ⟨v, hv⟩ := hok
  rcases sv with ⟨_ | v', t⟩
  · cases hv
  · show RepP H ((jcAbOC (L := L) t labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
      OC.ret (jcJSlotStepX P k s hist sp acc dr ct (.ok v', t) t6)) t [termOp sp] ExOk (exOut t0 (fun v => v.2.2.2))
    refine repP_map H (repP_ab H t _ _) _ (fun t6 h => ⟨trivial, ?_⟩)
    obtain ⟨⟨r, a, new, t'⟩, hw⟩ := h
    rw [hw]
    exact (jcJSlotStepX_okD P k s hist sp acc dr ct _ t6 r a new t' hw).1

theorem repP_tail_no (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (hno : ¬ ∃ v, sv.1 = .ok v) :
    ((jcSlotTailOCs (L := L) P k s hist sp acc dr ct sv).runLog H).2 = []
      ∧ ¬ ExOk ((jcSlotTailOCs (L := L) P k s hist sp acc dr ct sv).run H) := by
  rcases sv with ⟨_ | v', t⟩
  · refine ⟨rfl, ?_⟩
    rintro ⟨⟨r, a, new, t'⟩, hw⟩
    obtain ⟨-, w, hw'⟩ := jcJSlotStepX_okD P k s hist sp acc dr ct _ t r a new t' hw
    cases hw'
  · exact absurd ⟨v', rfl⟩ hno

/-- The slot's last part: the sumcheck and the tail (inputs as variables). -/
theorem repP_slot5 (t0 : Tr) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (sq : Dig × Tr) (t4 : Tr) :
    RepP H ((jcScVerifyOC (L := L) (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2
        ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
          jcSlotTailOCs P k s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv) t4 (scOps sp.rounds ++ [termOp sp]) ExOk
      (exOut t0 (fun v => v.2.2.2)) :=
  repP_bind H (repP_scVerify H _ _ _ _ t4) (fun hok => repP_tail_ok H t0 P k s hist sp acc dr _ _ hok)
    (fun hno => repP_tail_no H P k s hist sp acc dr _ _ hno)

/-- The slot from its mask challenge on (inputs as variables). -/
theorem repP_slot3 (t0 : Tr) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (t2 : Tr) :
    RepP H ((jcSqOC (L := L) t2).bind fun sq =>
        (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
          (jcScVerifyOC (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2
              ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
            jcSlotTailOCs P k s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv) t2
      ([.squeeze] ++ ([.absorb labPbScalar ([sp.scalar].flatMap Fp2.toBytes)] ++ (scOps sp.rounds ++ [termOp sp])))
      ExOk (exOut t0 (fun v => v.2.2.2)) :=
  repP_bind H (repP_sq H t2) (fun _ => repP_bind H (repP_ab H _ _ _)
    (fun _ => repP_slot5 H t0 P k s hist sp acc dr _ _) (fun h => absurd trivial h)) (fun h => absurd trivial h)

/-- **One twin slot replays `slotPreOps ++ scOps ++ [termOp]` (a prefix on a stopped slot).** -/
theorem repP_slot (t0 : Tr) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    RepP H (jcSlotStepOCs (L := L) P k s hist sp acc t) t (slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp]) ExOk
      (exOut t0 (fun v => v.2.2.2)) := by
  have hops : slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp] = drawOps (P.draws s)
      ++ ([.absorb labPbSlot (le64 (UInt64.ofNat s))] ++ ([.squeeze]
      ++ ([.absorb labPbScalar ([sp.scalar].flatMap Fp2.toBytes)] ++ (scOps sp.rounds ++ [termOp sp])))) := by
    simp only [slotPreOps, List.append_assoc, List.cons_append, List.nil_append]
  refine repP_congr H hops.symm ?_
  unfold jcSlotStepOCs
  exact repP_bind H (repP_chVec H t _) (fun _ => repP_bind H (repP_ab H _ _ _)
    (fun _ => repP_slot3 H t0 P k s hist sp acc _ _) (fun h => absurd trivial h)) (fun h => absurd trivial h)

/-- **The twin slot loop replays `fullOps` (a prefix on a stopped slot).** -/
theorem repP_loop (t0 : Tr) (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      RepP H (jcSlotsLoopOCs (L := L) P k b g a recs s sps acc ios t) t (fullOps P s sps) ExOk
        (exOut t0 (fun v => v.2.2.2))
  | recs, s, [], acc, ios, t => repP_nil H _ t (fun _ => rfl)
  | recs, s, sp :: sps, acc, ios, t => by
    show RepP H ((jcSlotStepOCs (L := L) P k s (histOf b g a recs) sp acc t).bind fun x =>
      match x with
      | .error e => .ret (.error e)
      | .ok (r, acc', new, t') => jcSlotsLoopOCs P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t') t
      ((slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp]) ++ fullOps P (s + 1) sps) ExOk
        (exOut t0 (fun v => v.2.2.2))
    refine repP_bind H (repP_slot H t0 P k s _ sp acc t) (fun hok => ?_) (fun hno => ?_)
    · obtain ⟨⟨r, acc', new, t'⟩, hv⟩ := hok
      rw [hv]
      dsimp only [exOut]
      exact repP_loop t0 P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'
    · generalize (jcSlotStepOCs (L := L) P k s (histOf b g a recs) sp acc t).run H = y at hno ⊢
      rcases y with e | v
      · exact ⟨rfl, by rintro ⟨w, hw⟩; cases hw⟩
      · exact absurd ⟨v, rfl⟩ hno

end RepP

/-! ## 4. The twin source part's log is a replay of a prefix of the block's frame operations -/

section Src

variable {L : ℕ} {SrcC FP : Type}

theorem jRootOpsA_len (sA : SrcShape) (core : Core) : (jRootOpsA sA core).length = 7 := by
  simp [jRootOpsA, srcOps]

theorem jRootOpsH_len (sH : SrcShape) (core : Core) : (jRootOpsH sH core).length = 6 := by
  simp [jRootOpsH, srcOps]

theorem repP_srcLoop (H : QB L → Dig) (t0 : Tr) (J : ℕ → JParams SrcC FP) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (slots : List SlotProof) (b g a : Fp2) (tH : Tr) :
    RepP H ((jcSlotsLoopOCs (L := L) (J j).P j b g a [] 0 slots {} [] tH).bind fun res =>
      OC.ret (jcSrcOut (J j) d0 res)) tH (fullOps (J j).P 0 slots) (fun _ => False) (fun _ => t0) :=
  repP_map H (repP_loop H t0 _ _ _ _ _ [] 0 slots {} [] tH) _ (fun _ h => h.elim)

theorem repP_srcHdr (H : QB L → Dig) (t0 : Tr) (J : ℕ → JParams SrcC FP) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t1 : Tr) :
    RepP H ((jcSqOC (L := L) t1).bind fun b =>
        (jcSqOC b.2).bind fun g =>
          (jcSqOC g.2).bind fun a =>
            (jcOpsN 6 a.2 (jRootOpsH (J j).srcH fr.1)).bind fun tH =>
              (jcSlotsLoopOCs (J j).P j (challengeFp2Of b.1) (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0
                  fr.1.slots {} [] tH).bind fun res =>
                .ret (jcSrcOut (J j) d0 res)) t1
      ([.squeeze] ++ ([.squeeze] ++ ([.squeeze] ++ ((jRootOpsH (J j).srcH fr.1).take 6
        ++ fullOps (J j).P 0 fr.1.slots)))) (fun _ => False) (fun _ => t0) := by
  refine repP_bind H (repP_sq H t1) (fun _ => ?_) (fun h => absurd trivial h)
  refine repP_bind H (repP_sq H _) (fun _ => ?_) (fun h => absurd trivial h)
  refine repP_bind H (repP_sq H _) (fun _ => ?_) (fun h => absurd trivial h)
  refine repP_bind H (repP_opsN H 6 _ _) (fun _ => ?_) (fun h => absurd trivial h)
  exact repP_srcLoop H t0 J d0 j _ _ _ _ _

/-- **THE TWIN SOURCE PART'S LOG**: at every oracle, the log of `jOpsOC t0` of a prefix of `jcPreOps`. -/
theorem jcSrcOCs_log (H : QB L → Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (nB : ℕ → ℕ)
    (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ) (fr : Core × Option (List UInt8)) (t0 : Tr) :
    ∃ n, ((jcSrcOCs (L := L) J nB d0 j fr t0).runLog H).2 = ((jOpsOC t0 ((jcPreOps J mS j fr).take n)).runLog H).2 := by
  by_cases hl : fr.1.slots.length ≤ nB j
  · have hA : (jRootOpsA (J j).srcA fr.1).take 7 = jRootOpsA (J j).srcA fr.1 :=
      List.take_of_length_le (by rw [jRootOpsA_len])
    have hH : (jRootOpsH (J j).srcH fr.1).take 6 = jRootOpsH (J j).srcH fr.1 :=
      List.take_of_length_le (by rw [jRootOpsH_len])
    have hR : RepP H (jcSrcOCs (L := L) J nB d0 j fr t0) t0
        ((jRootOpsA (J j).srcA fr.1).take 7 ++ ([.squeeze] ++ ([.squeeze] ++ ([.squeeze]
          ++ ((jRootOpsH (J j).srcH fr.1).take 6 ++ fullOps (J j).P 0 fr.1.slots))))) (fun _ => False) (fun _ => t0) := by
      rw [jcSrcOCs, ite_eq_left_of_eq_true _ _ (eq_true hl)]
      exact repP_bind H (repP_opsN H 7 t0 _) (fun _ => repP_srcHdr H t0 J d0 j fr _) (fun h => absurd trivial h)
    have hops : (jRootOpsA (J j).srcA fr.1).take 7 ++ ([.squeeze] ++ ([.squeeze] ++ ([.squeeze]
          ++ ((jRootOpsH (J j).srcH fr.1).take 6 ++ fullOps (J j).P 0 fr.1.slots))))
        = jRootOps (J j).srcA (J j).srcH fr.1 ++ fullOps (J j).P 0 fr.1.slots := by
      rw [hA, hH]
      simp only [jRootOps, List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨n, hn⟩ := hR.1
    rw [hops] at hn
    obtain ⟨m, hm⟩ := take_pfx (jRootOps (J j).srcA (J j).srcH fr.1 ++ fullOps (J j).P 0 fr.1.slots)
      (ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS j) fr.1.maskOpen)) n
    exact ⟨m, by rw [hn, hm]; rfl⟩
  · refine ⟨0, ?_⟩
    rw [jcSrcOCs, ite_eq_right_of_eq_false _ _ (eq_false hl)]
    rfl

theorem opItems_take : ∀ (c : UInt64) (ops : List Op) (n : ℕ),
    ZK60.Exec.opItems c (ops.take n) <+: ZK60.Exec.opItems c ops
  | c, [], n => by simp [ZK60.Exec.opItems]
  | c, op :: ops, 0 => by simp [ZK60.Exec.opItems]
  | c, .absorb l x :: ops, n + 1 => by
    simp only [List.take_succ_cons, ZK60.Exec.opItems]
    exact List.cons_prefix_cons.mpr ⟨rfl, opItems_take c ops n⟩
  | c, .squeeze :: ops, n + 1 => by
    simp only [List.take_succ_cons, ZK60.Exec.opItems]
    exact List.cons_prefix_cons.mpr ⟨rfl, opItems_take (c + 1) ops n⟩

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type} {st : ι → QB L}
  {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **THE TWIN SOURCE PART ON J'S FOREST**: from a transcript under the key `k` at position `m` of a listed replay
chain whose next items are the frame operations' (`jcPreOps`), the twin source part's log meets `PosOK` with NO counted
position. -/
theorem jcSrcOCs_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (k : Option Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ) (fr : Core × Option (List UInt8)) (t0 : Tr) (m : ℕ)
    (P : List (QB L × Dig)) (hk : t0.key = k)
    (hs : t0.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx : (ZK60.Exec.opItems t0.counter (jcPreOps J mS j fr)).map (NIt.std k)
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jcSrcOCs (L := L) J nB d0 j fr t0).runLog H).2 := by
  obtain ⟨n, hn⟩ := jcSrcOCs_log H J mS nB d0 j fr t0
  rw [hn]
  exact (jOpsOC_posOK S H rep c hds hc k _ t0 m P hk hs
    (((opItems_take t0.counter (jcPreOps J mS j fr) n).map _).trans hpfx) hpre).1

end Src

/-! ## 5. `JcBlkRepH` with the twin source part at the installed public instance -/

section Inst

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The block computation's value depends on the source part only through its value.** -/
theorem jcBlkOC_run_src (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC srcOC' : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hs : ∀ j fr t, (srcOC j fr t).run G = (srcOC' j fr t).run G) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    (jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G = (jcBlkOC J mS bdig0 nB srcOC' termOC j fr t).run G := by
  unfold jcBlkOC
  simp only [OC.run_bind, hs]

/-- **`JcBlkRepH` reads the block computation only through its value.** -/
theorem jcBlkRepH_of_run (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (blkOC blkOC' : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (h : ∀ G j fr t, (blkOC j fr t).run G = (blkOC' j fr t).run G)
    (hb : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) : JcBlkRepH R J tags cfg fH mS bdig0 blkOC' :=
  fun G s b j hj tr c tr' c' Bk => (h G j Bk.fr tr).symm.trans (hb G s b j hj tr c tr' c' Bk)

variable {PB : Type}

/-- **`JcBlkRepH` at the installed public instance `shieldPublic P R` with the TWIN source part** (no premise). -/
theorem jcInst_blkRepShieldS (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FP) (F : FirstOC L BlockSrc FP)
    (d0 : BlockSrc × List Fp2 × List Fp2) :
    JcBlkRepH (fun G => runStepsPub (liftH G) (shieldPublic P R))
      (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0) tags
      (jCfgV2 kOpen nttLog) F.fH (fun _ => 23) (shieldPublic P R).blockDigest
      (jcBlkOC (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
        (fun _ => 23) (shieldPublic P R).blockDigest
        (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
        (jcSrcOCs (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
          (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0) d0)
        (jcTermOCH tags (jCfgV2 kOpen nttLog) F
          (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0))) :=
  jcBlkRepH_of_run _ _ _ _ _ _ _ _ _
    (fun G j fr t => jcBlkOC_run_src G _ _ _ _ _ _ _ (fun j' fr' t' => (jcSrcOCs_run_eq G _ _ d0 j' fr' t').symm) j fr t)
    (jcInst_blkRepShield P R srcEval tags kOpen nttLog first0 F d0)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- A sumcheck verdict that stopped (the round count), at the empty transcript. -/
def fxSv : Except ScErr (Fp2 × List Fp2) × Tr := (.error (.rounds 1 0), PosOC.tr0)

/-- The zero history. -/
def fxHist : Hist := ⟨Fp2.zero, Fp2.zero, Fp2.zero, []⟩

/-- The empty slot proof. -/
def fxSp : SlotProof := ⟨Fp2.zero, [], []⟩

/-- **The twin's tail on a stopped sumcheck asks nothing**, and its value is the original tail's at every oracle. -/
theorem fxTail_ok (P : BlockParams) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr) (ct : Fp2 × Tr) :
    (jcSlotTailOCs (L := 256) P 0 0 fxHist sp acc dr ct fxSv).Bounded 0
      ∧ ∀ G : QB 256 → Dig, (jcSlotTailOCs (L := 256) P 0 0 fxHist sp acc dr ct fxSv).run G
        = ((jcAbOC (L := 256) fxSv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
            (OC.ret (jcJSlotStepX P 0 0 fxHist sp acc dr ct fxSv t6) : OC (QB 256) Dig _)).run G :=
  ⟨trivial, fun G => by rw [jcSlotTailOCs_run, OC.run_bind]; rfl⟩

/-- **Failure fixture**: the original tail (`pb-term` unconditionally) asks a query on the same stopped verdict. -/
theorem fxTail_fail (P : BlockParams) (acc : Acc) (dr : List Fp2 × Tr) (ct : Fp2 × Tr) :
    ¬ ((jcAbOC (L := 256) fxSv.2 labPbTerm (fxSp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
        (OC.ret (jcJSlotStepX P 0 0 fxHist fxSp acc dr ct fxSv t6) : OC (QB 256) Dig _)).Bounded 0 := by
  have hL : (absorbMsg PosOC.tr0.state labPbTerm (fxSp.terms.flatMap Fp2.toBytes)).length ≤ 256 := by
    simp [absorbMsg, labPbTerm, fxSp, length_le64]
  intro h
  simp only [jcAbOC, fxSv, jOpsOC, hL, ↓reduceDIte, OC.bind] at h
  exact h

/-- The component's non-vacuity (gate convention): on the empty slot proof, the twin tail on the stopped verdict asks
nothing and agrees with the original tail's value at every oracle, while the original tail asks the `pb-term` absorb. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlockParams
  premises _ := True
  honestAccepts P := (jcSlotTailOCs (L := 256) P 0 0 fxHist fxSp {} ([], PosOC.tr0) (Fp2.zero, PosOC.tr0) fxSv).Bounded 0
    ∧ (∀ G : QB 256 → Dig,
        (jcSlotTailOCs (L := 256) P 0 0 fxHist fxSp {} ([], PosOC.tr0) (Fp2.zero, PosOC.tr0) fxSv).run G
          = ((jcAbOC (L := 256) fxSv.2 labPbTerm (fxSp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
            (OC.ret (jcJSlotStepX P 0 0 fxHist fxSp {} ([], PosOC.tr0) (Fp2.zero, PosOC.tr0) fxSv t6) :
              OC (QB 256) Dig _)).run G)
    ∧ ¬ ((jcAbOC (L := 256) fxSv.2 labPbTerm (fxSp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
        (OC.ret (jcJSlotStepX P 0 0 fxHist fxSp {} ([], PosOC.tr0) (Fp2.zero, PosOC.tr0) fxSv t6) :
          OC (QB 256) Dig _)).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncJP.P, trivial, (fxTail_ok ncJP.P fxSp {} _ _).1, (fxTail_ok ncJP.P fxSp {} _ _).2,
    fxTail_fail ncJP.P {} _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip
