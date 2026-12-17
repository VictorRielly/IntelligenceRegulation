/-
Profile J v2 (D109), lane J7 instance, item 6 (the replay listings at S's pass), part 3: **the single pass's `hpos`
along the states it actually takes, with a final post-condition** (generic in the chain encoding, the components and the
invariant).

`VSingG.vSingOCG_trp` asks the block fact `hB` at every state meeting the invariant. A replay listing fixed per oracle
(the run root's heads at the run's operations) only covers the states the pass actually reaches; and the run root's
`hrep` needs the invariant AFTER the pass. Here, at the oracle `H`:

* the pass's actual values: `tnA` (fresh transcript), `t0A` (after the header), `x1A` (the state entering block `0`,
  `none` on a missing segment `0` or a refused IN-C), `sA … x j` (`RepOC.jcLoopOC`'s state after `j` blocks), `opsA`
  (the run's operations after `n` blocks; the header on an early exit);
* the loop's steps: `sA_succ_none`, `sA_succ_ref`, **`sA_succ_blk`**, and **`sA_pfx`** (the operations after `j`
  blocks are a prefix of those after `n ≥ j`);
* **`spStepR_trp`**, **`spLoopR_trp`**, **`vSingOCR_trp`**: `Trp (2·(nb + 2))` of `vSingOC` with the final
  post-condition `Fn`, from: `hNew` / `hHdr` / `hIn` at the actual values, the block fact `hB` asked only at the
  actual state `sA … x j` on block `j`'s path, `Fn` after an early exit (`hFin0`) and after the last block (`hFin`).
  The invariant is not indexed, and no skip premise is asked (a skipped block keeps the state).

No premise carries a conclusion; no bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `VSingG`'s (block `0`'s path holds for an accepting decoder and fails for a
refusing one).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (spStep spLoop spLoop_run outOC vSingOC inPre PosN Trp trp_ret
  trp_mono trp_bind outOC_trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)

/-! ## 1. The pass's actual values -/

section Act

variable {L : ℕ} {Bytes InSeg : Type}

/-- The fresh transcript at `H`. -/
def tnA (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) : Tr := (jcNewOC domain key).run H

/-- The transcript after the header at `H`. -/
def t0A (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) : Tr :=
  (jOpsOC (tnA H domain key) hdr).run H

/-- **The state entering block `0` at `H`**: `none` on a missing segment `0` or a refused IN-C. -/
def x1A (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) :
    Option (Tr × List Op) :=
  match segs[0]? with
  | none => none
  | some raw0 =>
    match (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H with
    | none => none
    | some d =>
      some ((jcOpsN (2 + inLen) (t0A H domain key hdr)
          (jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)).run H,
        hdr ++ jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)

/-- **The loop's state after `j` blocks at `H`.** -/
def sA (H : QB L → Dig) (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) (j : ℕ) : Tr × List Op :=
  (jcLoopOC decFC posC b blkOC segs x j).run H

/-- **The run's operations after `n` blocks at `H`** (the header on an early exit). -/
def opsA (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes) (n : ℕ) :
    List Op :=
  match x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs with
  | none => hdr
  | some x => (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x n).2

theorem opsA_none (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes) (n : ℕ)
    (h : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = none) :
    opsA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs n = hdr := by
  unfold opsA
  rw [h]

theorem opsA_some (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes) (n : ℕ)
    (x : Tr × List Op) (h : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x) :
    opsA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs n
      = (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x n).2 := by
  unfold opsA
  rw [h]

/-- `x1A` on an accepted IN-C. -/
theorem x1A_some (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (raw0 : Bytes)
    (d : InSeg × Dig × Dig) (hr : segs[0]? = some raw0)
    (hd : (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H = some d) :
    x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs
      = some ((jcOpsN (2 + inLen) (t0A H domain key hdr)
          (jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)).run H,
        hdr ++ jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1) := by
  unfold x1A
  rw [hr]
  dsimp only
  rw [hd]

/-- `x1A` on a missing segment `0`. -/
theorem x1A_none0 (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes)
    (hr : segs[0]? = none) : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = none := by
  unfold x1A
  rw [hr]

/-- `x1A` on a refused IN-C. -/
theorem x1A_ref (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (raw0 : Bytes)
    (hr : segs[0]? = some raw0)
    (hd : (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H = none) :
    x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = none := by
  unfold x1A
  rw [hr]
  dsimp only
  rw [hd]

end Act

/-! ## 2. The loop's steps -/

section Loop

variable {L : ℕ} {Bytes : Type}
variable (H : QB L → Dig) (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
  (x : Tr × List Op)

theorem sA_zero : sA H decFC posC b blkOC segs x 0 = x := rfl

/-- A missing segment keeps the state. -/
theorem sA_succ_none (j : ℕ) (hr : segs[j + 1]? = none) :
    sA H decFC posC b blkOC segs x (j + 1) = sA H decFC posC b blkOC segs x j := by
  unfold sA
  rw [jcLoopOC, OC.run_bind]
  simp only [hr]
  rfl

/-- A refused frame keeps the state. -/
theorem sA_succ_ref (j : ℕ) (raw : Bytes) (hr : segs[j + 1]? = some raw)
    (hd : (decFC j raw b ((posC (sA H decFC posC b blkOC segs x j).1).run H)).run H = none) :
    sA H decFC posC b blkOC segs x (j + 1) = sA H decFC posC b blkOC segs x j := by
  unfold sA at hd ⊢
  rw [jcLoopOC, OC.run_bind]
  simp only [hr]
  rw [OC.run_bind, OC.run_bind, hd]
  rfl

/-- **An accepted frame runs the block computation.** -/
theorem sA_succ_blk (j : ℕ) (raw : Bytes) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hr : segs[j + 1]? = some raw)
    (hd : (decFC j raw b ((posC (sA H decFC posC b blkOC segs x j).1).run H)).run H = some (fr, fin)) :
    sA H decFC posC b blkOC segs x (j + 1)
      = (((blkOC j fr (sA H decFC posC b blkOC segs x j).1).run H).2,
          (sA H decFC posC b blkOC segs x j).2 ++ ((blkOC j fr (sA H decFC posC b blkOC segs x j).1).run H).1) := by
  unfold sA at hd ⊢
  rw [jcLoopOC, OC.run_bind]
  simp only [hr]
  rw [OC.run_bind, OC.run_bind, hd]
  dsimp only
  rw [OC.run_bind]
  rfl

/-- One block extends the operations. -/
theorem sA_pfx_succ (j : ℕ) :
    (sA H decFC posC b blkOC segs x j).2 <+: (sA H decFC posC b blkOC segs x (j + 1)).2 := by
  cases hr : segs[j + 1]? with
  | none => rw [sA_succ_none H decFC posC b blkOC segs x j hr]
  | some raw =>
    cases hd : (decFC j raw b ((posC (sA H decFC posC b blkOC segs x j).1).run H)).run H with
    | none => rw [sA_succ_ref H decFC posC b blkOC segs x j raw hr hd]
    | some e =>
      rw [sA_succ_blk H decFC posC b blkOC segs x j raw e.1 e.2 hr hd]
      exact List.prefix_append _ _

/-- **The operations after `j` blocks are a prefix of those after `n ≥ j`.** -/
theorem sA_pfx (j : ℕ) : ∀ n, j ≤ n →
    (sA H decFC posC b blkOC segs x j).2 <+: (sA H decFC posC b blkOC segs x n).2
  | 0, h => by
    rw [Nat.le_zero.mp h]
  | n + 1, h => by
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact (sA_pfx j n (by omega)).trans (sA_pfx_succ H decFC posC b blkOC segs x n)
    · rw [show j = n + 1 by omega]

end Loop

/-! ## 3. The triples along the actual states -/

section Pos

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)
  (rep : List (ι × List It))
variable {Bytes InSeg Oo : Type}

/-- **One block, at the actual state**: two counted positions; the invariant kept; the state is the loop's. -/
theorem spStepR_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x0 : Tr × List Op) (nb : ℕ) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j raw p fr fin, j < nb →
      PathF decFC posC b segs H j raw p fr fin (sA H decFC posC b blkOC segs x0 j).1 →
      Inv P (sA H decFC posC b blkOC segs x0 j) →
      Trp C S H rep 0 (fun P' z => Inv P' (z.2, (sA H decFC posC b blkOC segs x0 j).2 ++ z.1)) P
        (blkOC j fr (sA H decFC posC b blkOC segs x0 j).1))
    (j : ℕ) (hj : j < nb) (x : (Tr × List Op) × List JOut) (hxs : x.1 = sA H decFC posC b blkOC segs x0 j)
    (P : List (QB L × Dig)) (hx : Inv P x.1) :
    Trp C S H rep 2 (fun P' z => Inv P' z.1 ∧ z.1 = sA H decFC posC b blkOC segs x0 (j + 1)) P
      (spStep decFC posC b blkOC bdig0 o0 segs j x) := by
  unfold spStep
  cases hr : segs[j + 1]? with
  | none =>
    exact trp_mono C S H rep (Nat.zero_le 2) (fun _ _ h => h)
      (trp_ret C S H rep _ ⟨hx, by rw [hxs, sA_succ_none H decFC posC b blkOC segs x0 j hr]⟩)
  | some raw =>
    refine trp_mono C S H rep (le_of_eq (by norm_num : 2 + (0 + 0) = 2)) (fun _ _ h => h)
      (trp_bind C S H rep (n1 := 2) (n2 := 0 + 0) (Q1 := fun P' a => Inv P' x.1 ∧ (posC x.1.1).run H = a) _ _
        ⟨hP P x.1.1, hInvM _ _ _ hx, rfl⟩ fun P1 p hp1 =>
      trp_bind C S H rep (n1 := 0) (n2 := 0)
        (Q1 := fun P' od => Inv P' x.1 ∧ (decFC j raw b p).run H = od) _ _
        ⟨hF P1 j raw p, hInvM _ _ _ hp1.1, rfl⟩ fun P2 od hp2 => ?_)
    have hpS : (posC (sA H decFC posC b blkOC segs x0 j).1).run H = p := by rw [← hxs]; exact hp1.2
    rcases od with _ | ⟨fr, fin⟩
    · refine trp_ret C S H rep _ ⟨hp2.1, ?_⟩
      rw [hxs, sA_succ_ref H decFC posC b blkOC segs x0 j raw hr (by rw [hpS]; exact hp2.2)]
    · have hB' := hB P2 j raw p fr fin hj ⟨hr, hpS, hp2.2⟩ (hxs ▸ hp2.1)
      rw [← hxs] at hB'
      refine trp_mono C S H rep (le_refl _) (fun _ _ h => h)
        (trp_bind C S H rep (n1 := 0) (n2 := 0)
          (Q1 := fun P' z => Inv P' (z.2, x.1.2 ++ z.1) ∧ z = (blkOC j fr x.1.1).run H) _ _
          ⟨hB'.1, hB'.2, rfl⟩ fun P3 z hz => trp_ret C S H rep _ ⟨hz.1, ?_⟩)
      rw [hz.2, hxs, sA_succ_blk H decFC posC b blkOC segs x0 j raw fr fin hr (by rw [hpS]; exact hp2.2)]

/-- **The loop over `n ≤ nb` blocks, at the actual states**: `2·n` counted positions. -/
theorem spLoopR_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x0 : Tr × List Op) (nb : ℕ) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j raw p fr fin, j < nb →
      PathF decFC posC b segs H j raw p fr fin (sA H decFC posC b blkOC segs x0 j).1 →
      Inv P (sA H decFC posC b blkOC segs x0 j) →
      Trp C S H rep 0 (fun P' z => Inv P' (z.2, (sA H decFC posC b blkOC segs x0 j).2 ++ z.1)) P
        (blkOC j fr (sA H decFC posC b blkOC segs x0 j).1)) :
    ∀ n, n ≤ nb → ∀ (P : List (QB L × Dig)), Inv P x0 →
      Trp C S H rep (2 * n) (fun P' y => Inv P' y.1 ∧ y.1 = sA H decFC posC b blkOC segs x0 n) P
        (spLoop decFC posC b blkOC bdig0 o0 segs x0 n)
  | 0, _, P, hx => trp_ret C S H rep _ ⟨hx, rfl⟩
  | n + 1, hn, P, hx =>
    trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
      (trp_bind C S H rep _ _
        (spLoopR_trp decFC posC b blkOC bdig0 o0 segs x0 nb Inv hInvM hP hF hB n (by omega) P hx)
        fun P' y hy => spStepR_trp C S H rep decFC posC b blkOC bdig0 o0 segs x0 nb Inv hInvM hP hF hB n
          (by omega) y hy.2 P' hy.1)

/-- **THE SINGLE PASS ALONG ITS ACTUAL STATES, WITH A FINAL POST-CONDITION** (module header). -/
theorem vSingOCR_trp (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (Fn : List (QB L × Dig) → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (hFnM : ∀ P P', Fn P → Fn (P ++ P'))
    (P0 : List (QB L × Dig)) (hNew : Trp C S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P, InvN P (tnA H domain key) → Trp C S H rep 0 InvS P (jOpsOC (tnA H domain key) hdr))
    (hFin0 : ∀ P, InvS P (t0A H domain key hdr) →
      x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = none → Fn P)
    (hIn : ∀ P raw0 (d : InSeg × Dig × Dig), segs[0]? = some raw0 →
      (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H = some d →
      InvS P (t0A H domain key hdr) → Trp C S H rep 0
        (fun P' t1 => Inv P' (t1, hdr ++ jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)) P
        (jcOpsN (2 + inLen) (t0A H domain key hdr)
          (jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)))
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hI : ∀ P raw b p, PosN C S H rep 0 P ((decInC raw b p).runLog H).2)
    (hF : ∀ P j raw b p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ x, x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x →
      ∀ P j raw p fr fin, j < nb →
      PathF decFC posC (st0 (t0A H domain key hdr)) segs H j raw p fr fin
        (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1 →
      Inv P (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j) →
      Trp C S H rep 0
        (fun P' z => Inv P' (z.2, (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).2 ++ z.1)) P
        (blkOC j fr (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1))
    (hFin : ∀ x, x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x →
      ∀ P, Inv P (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x nb) → Fn P)
    (hO : ∀ P raw b p, PosN C S H rep 0 P ((decOutC raw b p).runLog H).2) :
    Trp C S H rep (2 * (nb + 2)) (fun P' _ => Fn P') P0
      (vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs) := by
  unfold vSingOC inPre
  refine trp_mono C S H rep (n := 0 + (0 + 2 * (nb + 2))) (by omega) (fun _ _ h => h)
    (trp_bind C S H rep (n1 := 0) (n2 := 0 + 2 * (nb + 2)) (Q1 := fun P' a => InvN P' a ∧ a = tnA H domain key)
      _ _ ⟨hNew.1, hNew.2, rfl⟩ fun P1 tn h1 => ?_)
  obtain ⟨h1, rfl⟩ := h1
  refine trp_bind C S H rep (n1 := 0) (n2 := 2 * (nb + 2))
    (Q1 := fun P' a => InvS P' a ∧ a = t0A H domain key hdr) _ _
    ⟨(hHdr P1 h1).1, (hHdr P1 h1).2, rfl⟩ fun P2 t0 h2 => ?_
  obtain ⟨h2, rfl⟩ := h2
  dsimp only
  cases hr0 : segs[0]? with
  | none =>
    exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ h => h)
      (trp_ret C S H rep _ (hFin0 P2 h2 (x1A_none0 H domain key hdr inOps inLen stmtD0 st0 posC decInC segs hr0)))
  | some raw0 =>
    refine trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
      (trp_bind C S H rep (n1 := 2) (n2 := 0 + (0 + (2 * nb + 2)))
        (Q1 := fun P' a => InvS P' (t0A H domain key hdr) ∧ (posC (t0A H domain key hdr)).run H = a) _ _
        ⟨hP P2 _, hInvSM _ _ _ h2, rfl⟩ fun P3 p0 h3 =>
      trp_bind C S H rep (n1 := 0) (n2 := 0 + (2 * nb + 2))
        (Q1 := fun P' od => InvS P' (t0A H domain key hdr)
          ∧ (decInC raw0 (st0 (t0A H domain key hdr)) p0).run H = od) _ _
        ⟨hI P3 raw0 _ p0, hInvSM _ _ _ h3.1, rfl⟩ fun P4 od h4 => ?_)
    have hd4 := h4.2
    rw [← h3.2] at hd4
    rcases od with _ | d
    · exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ h => h)
        (trp_ret C S H rep _ (hFin0 P4 h4.1
          (x1A_ref H domain key hdr inOps inLen stmtD0 st0 posC decInC segs raw0 hr0 hd4)))
    · have hx1 := x1A_some H domain key hdr inOps inLen stmtD0 st0 posC decInC segs raw0 d hr0 hd4
      have hIn' := hIn P4 raw0 d hr0 hd4 h4.1
      refine trp_bind C S H rep (n1 := 0) (n2 := 2 * nb + 2)
        (Q1 := fun P' t1 => Inv P' (t1, hdr ++ jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)
          ∧ t1 = (jcOpsN (2 + inLen) (t0A H domain key hdr)
            (jBindOps (stmtD0 (st0 (t0A H domain key hdr))) d.2.1 ++ inOps d.1)).run H) _ _
        ⟨hIn'.1, hIn'.2, rfl⟩ fun P5 t1 h5 => ?_
      obtain ⟨h5, rfl⟩ := h5
      refine trp_bind C S H rep (n1 := 2 * nb) (n2 := 2)
        (Q1 := fun P' y => Fn P') _ _ (trp_mono C S H rep le_rfl (fun P' y hy => hFin _ hx1 P' (by rw [← hy.2]; exact hy.1))
          (spLoopR_trp C S H rep decFC posC (st0 (t0A H domain key hdr)) blkOC bdig0 o0 segs _ nb Inv hInvM hP
            (fun P j raw p => hF P j raw _ p) (hB _ hx1) nb le_rfl P5 h5)) fun P6 y h6 => ?_
      exact ⟨(outOC_trp C S H rep posC decOutC (st0 (t0A H domain key hdr)) segs nb hP
        (fun P raw p => hO P raw _ p) y P6).1, hFnM _ _ h6⟩

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `VSingG`'s (block `0`'s path holds for an accepting decoder and
fails for a refusing one). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := VSingG.nonVacuitySpec.Fixture
  premises x := VSingG.nonVacuitySpec.premises x
  honestAccepts x := VSingG.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := VSingG.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun
