/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `RungTrJ.TermW`'s run-chain clauses, part 2: **block `k`'s
terminal transcript in the recording pass is faithful when no earlier block's replay was cut**.

On top of `RunFaJ` (faithful states, the IN prefix, one block):

* `sub_prj`, `tail_dec` (a decoded block's `JOut`), `loop_dec` (a decoded block's loop step), `rec_dec` / `rec_nil` (a
  decoded block's record is its block computation's; an undecoded block records nothing);
* `NBj` (block `j` not cut at the loop state: the frame's operations within the cap, the block's within `2 + |frame| +
  nB j`), **`loop_fa`**: the loop's state is faithful while no decoded block was cut;
* `NBo` (the same, read off the pass's OWN output: the block's `JOut` and its per-block operations), `out_lists` (the
  pass's three per-block lists at a branch of the IN prefix), **`pass_blk`**: in the recording pass `vSingOCT` at a
  block computation `jcBlkOCT`, when `NBo` holds before `k` and block `k`'s frame operations are within the cap, block
  `k`'s record is `[]`, or block `k` decoded a frame `fr` and its `JOut` is the operations `opsK` before it with the
  stage absorbs, its per-block operations are `opsK` followed by the stage, frame and tower operations, its record is
  the terminal part's at `tM`, `tM` is faithful in the pass after `opsK`, the stage and frame operations, and the
  terminal part's queries are in the pass's log.

The cut conditions are read off the pass's output, so a family of windows can be gated on them (a decidable fact of the
output); they are not premises about the adversary. Named premise: `hIn` (IN-C's operations never exceed its cap: a
fact of the decoder's shape, `VInJ.jcIn_full` at J). Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an undecoded
block (`JOut` without operations) is never cut (`fxNB_ok`); failure fixture: a decoded block with no cap room whose
per-block operations grow by two is cut (`fxNB_fail`), so `NBo`'s bound is load-bearing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFaJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunPassJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcNewOC jcNewOC_run ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps ncJP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_log prj_run wBind wLift wRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub sub_refl sub_trans sub_ret sub_bind_l sub_bind_r sub_bindS
  sub_wBind_l sub_wBind_r spLoopT_log loop_log_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ

/-! ## 1. Reading one block of the loop -/

section Step

variable {L : ℕ} {Bytes : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
  (o0 : JOut) (segs : List Bytes)

theorem sub_prj {α : Type} (A : OC (QB L) Dig (α × List Op)) : Sub G A (prj A) := by
  intro q hq
  rw [← prj_log]
  exact hq

/-- **A decoded block's `JOut`**: the operations before it with the stage absorbs, and the frame. -/
theorem tail_dec (j : ℕ) (y : Tr × List Op) (raw : Bytes) (d : (Core × Option (List UInt8)) × Dig)
    (h1 : segs[j + 1]? = some raw) (hd : (decFC j raw b ((posC y.1).run G)).run G = some d) :
    (tailOC decFC posC b bdig0 o0 segs j y).run G = ((y.2 ++ jStageOps j (bdig0 j), d.1.2), d.1.1) := by
  unfold tailOC
  rw [h1]
  simp only [OC.run_bind]
  rw [hd]
  rfl

/-- **A decoded block's loop step**: the block computation's transcript and the operations extended by its value's. -/
theorem loop_dec (x : Tr × List Op) (j : ℕ) (raw : Bytes) (d : (Core × Option (List UInt8)) × Dig)
    (h1 : segs[j + 1]? = some raw)
    (hd : (decFC j raw b ((posC ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).1).run G)).run G = some d) :
    (jcLoopOC decFC posC b (prjB blkOCT) segs x (j + 1)).run G
      = (((blkOCT j d.1 ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).1).run G).1.2,
        ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).2
          ++ ((blkOCT j d.1 ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).1).run G).1.1) := by
  rw [jcLoopOC, OC.run_bind, h1]
  simp only [OC.run_bind]
  rw [hd]
  dsimp only
  have hp : (prjB blkOCT j d.1 ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).1).run G
      = ((blkOCT j d.1 ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G).1).run G).1 := (prj_run G _).symm
  rw [OC.run_bind, hp]
  rfl

/-- **A decoded block's record** is its block computation's. -/
theorem rec_dec (j : ℕ) (y : Tr × List Op) (raw : Bytes) (d : (Core × Option (List UInt8)) × Dig)
    (h1 : segs[j + 1]? = some raw) (hd : (decFC j raw b ((posC y.1).run G)).run G = some d) :
    (recOC decFC posC b blkOCT segs j y).run G = ((blkOCT j d.1 y.1).run G).2
      ∧ Sub G (blkOCT j d.1 y.1) (recOC decFC posC b blkOCT segs j y) := by
  unfold recOC
  rw [h1]
  refine ⟨?_, ?_⟩
  · simp only [OC.run_bind]
    rw [hd]
    dsimp only
    rw [OC.run_bind]
    rfl
  · refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
    rw [hd]
    exact sub_bind_l G _ _

/-- **An undecoded block records nothing.** -/
theorem rec_nil (j : ℕ) (y : Tr × List Op)
    (h : segs[j + 1]? = none ∨ ∃ raw, segs[j + 1]? = some raw ∧ (decFC j raw b ((posC y.1).run G)).run G = none) :
    (recOC decFC posC b blkOCT segs j y).run G = [] := by
  unfold recOC
  rcases h with h1 | ⟨raw, h1, hd⟩
  · rw [h1]
    rfl
  · rw [h1]
    simp only [OC.run_bind]
    rw [hd]
    rfl

end Step

/-! ## 2. The loop -/

section Loop

variable {L : ℕ} {Bytes SrcC FP : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
  (segs : List Bytes)

/-- **Block `j` is not cut at the loop state `y`**: when its frame decodes, the frame's operations are within the cap
and the block's operations within `2 + |frame| + nB j` (the tower's within the cap). -/
def NBj (j : ℕ) (y : Tr × List Op) : Prop :=
  ∀ raw d, segs[j + 1]? = some raw → (decFC j raw b ((posC y.1).run G)).run G = some d →
    (jcPreOps J mS j d.1).length ≤ nB j
    ∧ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j d.1 y.1).run G).1.1.length ≤ 2 + (jcPreOps J mS j d.1).length + nB j

/-- **THE LOOP KEEPS FAITHFULNESS** while no decoded block was cut. -/
theorem loop_fa {β : Type} (B : OC (QB L) Dig β) (x : Tr × List Op) (hx : Fa G domain key B x) : ∀ n,
    Sub G (jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x n) B →
    (∀ j < n, NBj G decFC posC b J mS bdig0 nB srcOC termOCT segs j
      ((jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x j).run G)) →
    Fa G domain key B ((jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x n).run G)
  | 0, _, _ => hx
  | n + 1, hB, hN => by
    have hBn : Sub G (jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x n) B :=
      sub_trans G (sub_bind_l G _ _) hB
    have ih := loop_fa B x hx n hBn (fun j hj => hN j (Nat.lt_succ_of_lt hj))
    have hNn := hN n (Nat.lt_succ_self n)
    rcases h1 : segs[n + 1]? with _ | raw
    · rw [jcLoopOC, OC.run_bind, h1]
      exact ih
    · rcases hd : (decFC n raw b ((posC ((jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs
          x n).run G).1).run G)).run G with _ | d
      · rw [jcLoopOC, OC.run_bind, h1]
        simp only [OC.run_bind]
        rw [hd]
        exact ih
      · rw [loop_dec G decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x n raw d h1 hd]
        have hS : Sub G (jcBlkOCT J mS bdig0 nB srcOC termOCT n d.1
            ((jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x n).run G).1) B := by
          refine sub_trans G ?_ hB
          rw [jcLoopOC]
          refine sub_bind_r G _ _ ?_
          rw [h1]
          refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
          rw [hd]
          exact sub_trans G (sub_prj G _) (sub_bind_l G _ _)
        obtain ⟨hp, hl⟩ := hNn raw d h1 hd
        obtain ⟨-, -, -, -, -, -, h5⟩ := blk_fa G domain key J mS bdig0 nB srcOC termOCT B n d.1 _ ih hS hp
        exact h5 hl

end Loop

/-! ## 3. The recording pass -/

section Pass

variable {L : ℕ} {Bytes InSeg Oo SrcC FP : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig)
  (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
  (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
  (o0 : JOut) (nb : ℕ) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)

/-- **Block `j` not cut, read off the pass's output**: its `JOut` `jo` is undecoded (no operations), or its frame's
operations are within the cap and its per-block operations `sn` exceed `jo`'s by at most the frame's and `nB j`. -/
def NBo (j : ℕ) (jo : JOut) (sn : List Op) : Prop :=
  jo.1.1 = [] ∨ ((jcPreOps J mS j (jo.2, jo.1.2)).length ≤ nB j
    ∧ sn.length ≤ jo.1.1.length + (jcPreOps J mS j (jo.2, jo.1.2)).length + nB j)

/-- The pass's three per-block lists at a branch of the IN prefix. -/
theorem out_lists (b : Dig) (x : Tr × List Op) (j : ℕ) (hj : j < nb) :
    let o := ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
      (outOCT posC decOutC b segs nb)).run G
    let y := (jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x j).run G
    o.1.1.1.getD j o0 = (tailOC decFC posC b bdig0 o0 segs j y).run G
    ∧ o.1.2.1.getD j [] = ((jcLoopOC decFC posC b (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x (j + 1)).run G).2
    ∧ o.2.getD j [] = (recOC decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs j y).run G := by
  intro o y
  have e : o = (((outOC posC decOutC b segs nb
      (((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).run G).1.1,
        ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).run G).1.2.1)).run G,
      ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).run G).1.2.2,
      ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).run G).1.1.2),
      ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).run G).2) := by
    show ((spLoopT decFC posC b (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
      (outOCT posC decOutC b segs nb)).run G = _
    rw [OC.run_bind]
    unfold outOCT outOCF
    rw [OC.run_bind, OC.run_bind]
    rfl
  rw [e, outOC_run_fst, spLoopT_fst, spLoopT_rec, spLoopF_run]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl

/-- **BLOCK `k` IN THE RECORDING PASS, FAITHFULLY**: when no block before `k` was cut and block `k`'s frame operations
are within the cap (both read off the pass's output), block `k`'s record is `[]`, or block `k` decoded a frame `fr`
and: its `JOut` is the operations `opsK` before it with the stage absorbs, its per-block operations are `opsK`
followed by the stage, frame and tower operations, its record is the terminal part's at `tM`, `tM` is faithful in the
pass after `opsK`, the stage and the frame operations, and the terminal part's queries are in the pass's log. -/
theorem pass_blk (hIn : ∀ a r s, (jBindOps a r ++ inOps s).length ≤ 2 + inLen) (k : ℕ) (hk : k < nb)
    (hNB : ∀ j < k, NBo J mS nB j
      (((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC (jcBlkOCT J mS bdig0 nB srcOC termOCT)
        o0 nb decOutC segs).run G).1.1.1.getD j o0)
      (((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC (jcBlkOCT J mS bdig0 nB srcOC termOCT)
        o0 nb decOutC segs).run G).1.2.1.getD j []))
    (hpk : (jcPreOps J mS k
      ((((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
        (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).1.1.1.getD k o0).2,
       (((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
        (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).1.1.1.getD k o0).1.2)).length ≤ nB k) :
    ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC (jcBlkOCT J mS bdig0 nB srcOC termOCT)
        o0 nb decOutC segs).run G).2.getD k [] = []
      ∨ ∃ (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
        ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC (jcBlkOCT J mS bdig0 nB srcOC termOCT)
          o0 nb decOutC segs).run G).1.1.1.getD k o0 = ((opsK ++ jStageOps k (bdig0 k), fr.2), fr.1)
        ∧ ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
            (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).1.2.1.getD k []
          = opsK ++ (jStageOps k (bdig0 k) ++ (jcPreOps J mS k fr
              ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termOCT k fr sc tM).run G).1))
        ∧ ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
            (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs).run G).2.getD k []
          = ((termOCT k fr sc tM).run G).2
        ∧ Fa G domain key (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
            (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs)
            (tM, opsK ++ (jStageOps k (bdig0 k) ++ jcPreOps J mS k fr))
        ∧ Sub G (termOCT k fr sc tM) (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
            (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs) := by
  set P := vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC
    (jcBlkOCT J mS bdig0 nB srcOC termOCT) o0 nb decOutC segs with hP
  have eP : P = inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs
      (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
      (fun t0 x => (spLoopT decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
        (outOCT posC decOutC (st0 t0) segs nb)) :=
    rfl
  rcases inPre_fa G domain key hdr inOps inLen stmtD0 st0 posC decInC segs
      (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
      (fun t0 x => (spLoopT decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) bdig0 o0 segs x nb).bind
        (outOCT posC decOutC (st0 t0) segs nb)) hIn
    with h0 | ⟨t0, x, hv, hsub, hfa⟩
  · left
    rw [eP, h0]
    simp [List.getD_eq_getElem?_getD, hk]
  rw [← eP] at hv hsub hfa
  obtain ⟨o1, o2, o3⟩ := out_lists G posC decFC J mS bdig0 nB srcOC termOCT o0 nb decOutC segs (st0 t0) x k hk
  rw [hv] at hNB hpk
  rw [hv]
  set yk := (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x k).run G with hyk
  -- the loop's log is in the pass's
  have hLn : Sub G (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x nb) P := by
    refine sub_trans G ?_ hsub
    refine sub_trans G ?_ (sub_bind_l G _ _)
    intro q hq
    rw [spLoopT_log]
    exact hq
  obtain ⟨sfx, hsfx⟩ := loop_log_pfx G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x k nb hk
  have hLk : Sub G (jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x k) P := by
    intro q hq
    refine hLn q ?_
    rw [← hsfx]
    exact List.mem_append_left _ (List.mem_append_left _ hq)
  have hRk : Sub G (recOC decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk) P := by
    intro q hq
    refine hLn q ?_
    rw [← hsfx]
    exact List.mem_append_left _ (List.mem_append_right _ hq)
  -- no earlier block was cut
  have hNj : ∀ j < k, NBj G decFC posC (st0 t0) J mS bdig0 nB srcOC termOCT segs j
      ((jcLoopOC decFC posC (st0 t0) (prjB (jcBlkOCT J mS bdig0 nB srcOC termOCT)) segs x j).run G) := by
    intro j hj raw d h1 hd
    have hjn : j < nb := lt_trans hj hk
    obtain ⟨p1, p2, -⟩ := out_lists G posC decFC J mS bdig0 nB srcOC termOCT o0 nb decOutC segs (st0 t0) x j hjn
    have h := hNB j hj
    rw [p1, p2, tail_dec G decFC posC (st0 t0) bdig0 o0 segs j _ raw d h1 hd,
      loop_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x j raw d h1 hd] at h
    rcases h with h | ⟨h2, h3⟩
    · exact absurd h (by simp [jStageOps])
    · refine ⟨h2, ?_⟩
      dsimp only at h3
      simp only [List.length_append, jStageOps_length, Prod.mk.eta] at h3
      omega
  have hFk := loop_fa G domain key decFC posC (st0 t0) J mS bdig0 nB srcOC termOCT segs P x hfa k hLk hNj
  -- block `k`
  rcases h1 : segs[k + 1]? with _ | raw
  · left
    rw [o3]
    exact rec_nil G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk (Or.inl h1)
  rcases hd : (decFC k raw (st0 t0) ((posC yk.1).run G)).run G with _ | d
  · left
    rw [o3]
    exact rec_nil G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk (Or.inr ⟨raw, h1, hd⟩)
  right
  obtain ⟨r1, r2⟩ := rec_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs k yk raw d h1 hd
  have hBk : Sub G (jcBlkOCT J mS bdig0 nB srcOC termOCT k d.1 yk.1) P := sub_trans G r2 hRk
  have hpk' : (jcPreOps J mS k d.1).length ≤ nB k := by
    rw [o1, tail_dec G decFC posC (st0 t0) bdig0 o0 segs k yk raw d h1 hd] at hpk
    exact hpk
  obtain ⟨sc, tM, f1, f2, f3, f4, -⟩ := blk_fa G domain key J mS bdig0 nB srcOC termOCT P k d.1 yk hFk hBk hpk'
  refine ⟨d.1, sc, tM, yk.2, ?_, ?_, ?_, f1, f4⟩
  · rw [o1, tail_dec G decFC posC (st0 t0) bdig0 o0 segs k yk raw d h1 hd]
  · rw [o2, loop_dec G decFC posC (st0 t0) (jcBlkOCT J mS bdig0 nB srcOC termOCT) segs x k raw d h1 hd, ← hyk]
    dsimp only
    rw [f2]
  · rw [o3, r1, f3]

end Pass

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: an undecoded block (`JOut` without operations) is never cut. -/
theorem fxNB_ok (sn : List Op) :
    NBo (fun _ => ncJP) (fun _ => 23) (fun _ => 0) 0 ((([] : List Op), none), ncCore) sn :=
  Or.inl rfl

/-- **Failure fixture**: a decoded block with no cap room whose per-block operations grow by two is cut. -/
theorem fxNB_fail : ¬ NBo (fun _ => ncJP) (fun _ => 23) (fun _ => 0) 0 (([Op.squeeze], none), ncCore)
    [Op.squeeze, Op.squeeze] := by
  rintro (h | ⟨h1, h2⟩)
  · cases h
  · simp only [List.length_cons, List.length_nil] at h1 h2
    omega

/-- The component's non-vacuity (gate convention): an undecoded block is never cut; a decoded block with no cap room
whose operations grow by two is, so the bound is load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises sn := sn = [Op.squeeze, Op.squeeze]
  honestAccepts sn := NBo (fun _ => ncJP) (fun _ => 23) (fun _ => 0) 0 ((([] : List Op), none), ncCore) sn
    ∧ ¬ NBo (fun _ => ncJP) (fun _ => 23) (fun _ => 0) 0 (([Op.squeeze], none), ncCore) sn

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze, Op.squeeze], rfl, fxNB_ok _, fxNB_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunPassJ
