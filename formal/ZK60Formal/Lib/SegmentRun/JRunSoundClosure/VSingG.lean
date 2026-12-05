/-
D102 step 7, lane J7 closure, item 3 (the audit note on `VSing` §4): **the guarded twin of the single pass's `hpos`
algebra**, keeping the path equalities and the step index.

`VSing.spStep_trp` / `spLoop_trp` / `vSingOC_trp` ask the block computation's fact `hB` and IN-C's fact `hIn` at
EVERY state, frame and decoded segment, with one run invariant `Inv`. Instantiating them at J (the run chain's
listing, `BlkFull.jcInstS_full` on frames the installed decoder accepts) needs the path that led there. The twins below
ask the same facts only on the path the single pass takes:

* `PathF` (block `j`'s path: segment `j + 1` present, the position tag's value `p` at the state, the frame decoder
  accepting at `p` with `(fr, fin)`);
* **`spStepG_trp`**, **`spLoopG_trp`**: the invariant `InvJ j` is indexed by the number of blocks done; `hB` is asked
  only for `j < nb`, on `PathF`; a skipped block (missing segment, refused frame) moves `InvJ j` to `InvJ (j + 1)`
  unchanged (`hSkip`);
* **`vSingOCG_trp`**: `PosN (2·(nb + 2))` of `vSingOC`'s log, as `VSing.vSingOC_trp`, with `hIn` asked only when
  segment 0 is present, the position tag's value is `p0` and the IN-C decoder accepts at `p0` with `d`.

No premise of `VSing` is strengthened: every guarded premise is implied by the unguarded one (`hSkip` by an
unindexed invariant). Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `VSing`'s one-block fixture (segments `[[], []]`,
a free position tag), `PathF` holds at block 0 for the decoder returning `VSing.fxFr` (`fxPath_ok`); failure fixture
`fxPath_fail`: with a refusing decoder `PathF` holds for no frame, so the guard is a real restriction of `hB`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSing
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (spStep spLoop outOC vSingOC inPre PosN Trp trp_ret trp_mono trp_bind
  outOC_trp fxFr)

/-! ## 1. The path of a block -/

section Path

variable {L : ℕ} {Bytes : Type}

/-- **Block `j`'s path in the single pass** at state `t`: segment `j + 1` is `raw`, the position tag's value at `t` is
`p`, the frame decoder accepts `raw` at `p` with `(fr, fin)`. -/
def PathF (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig) (segs : List Bytes) (H : QB L → Dig) (j : ℕ) (raw : Bytes) (p : Dig)
    (fr : Core × Option (List UInt8)) (fin : Dig) (t : Tr) : Prop :=
  segs[j + 1]? = some raw ∧ (posC t).run H = p ∧ (decFC j raw b p).run H = some (fr, fin)

end Path

/-! ## 2. The guarded triples -/

section Pos

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)
  (rep : List (ι × List It))
variable {Bytes InSeg Oo : Type}

/-- **One block, guarded**: two counted positions; `InvJ j` to `InvJ (j + 1)`; the block fact asked on the path only. -/
theorem spStepG_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (nb : ℕ) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < nb → InvJ j P y → InvJ (j + 1) P y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j raw p fr fin y, j < nb → PathF decFC posC b segs H j raw p fr fin y.1 → InvJ j P y →
      Trp C S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
    (j : ℕ) (hj : j < nb) (x : (Tr × List Op) × List JOut) (P : List (QB L × Dig)) (hx : InvJ j P x.1) :
    Trp C S H rep 2 (fun P' z => InvJ (j + 1) P' z.1) P (spStep decFC posC b blkOC bdig0 o0 segs j x) := by
  unfold spStep
  cases hr : segs[j + 1]? with
  | none => exact trp_mono C S H rep (Nat.zero_le 2) (fun _ _ h => h) (trp_ret C S H rep _ (hSkip j P x.1 hj hx))
  | some raw =>
    refine trp_mono C S H rep (le_of_eq (by norm_num : 2 + (0 + 0) = 2)) (fun _ _ h => h)
      (trp_bind C S H rep (n1 := 2) (n2 := 0 + 0) (Q1 := fun P' a => InvJ j P' x.1 ∧ (posC x.1.1).run H = a) _ _
        ⟨hP P x.1.1, hInvM _ _ _ _ hx, rfl⟩ fun P1 p hp1 =>
      trp_bind C S H rep (n1 := 0) (n2 := 0)
        (Q1 := fun P' od => InvJ j P' x.1 ∧ (decFC j raw b p).run H = od) _ _
        ⟨hF P1 j raw p, hInvM _ _ _ _ hp1.1, rfl⟩ fun P2 od hp2 => ?_)
    rcases od with _ | ⟨fr, fin⟩
    · exact trp_ret C S H rep _ (hSkip j P2 x.1 hj hp2.1)
    · exact trp_mono C S H rep (le_refl _) (fun _ _ h => h)
        (trp_bind C S H rep (n1 := 0) (n2 := 0) _ _
          (hB P2 j raw p fr fin x.1 hj ⟨hr, hp1.2, hp2.2⟩ hp2.1) fun P3 z hz => trp_ret C S H rep _ hz)

/-- **The single pass over `n ≤ nb` blocks, guarded**: `2·n` counted positions, `InvJ 0` to `InvJ n`. -/
theorem spLoopG_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (nb : ℕ) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < nb → InvJ j P y → InvJ (j + 1) P y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j raw p fr fin y, j < nb → PathF decFC posC b segs H j raw p fr fin y.1 → InvJ j P y →
      Trp C S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
    (x : Tr × List Op) :
    ∀ n, n ≤ nb → ∀ (P : List (QB L × Dig)), InvJ 0 P x →
      Trp C S H rep (2 * n) (fun P' y => InvJ n P' y.1) P (spLoop decFC posC b blkOC bdig0 o0 segs x n)
  | 0, _, P, hx => trp_ret C S H rep _ hx
  | n + 1, hn, P, hx =>
    trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
      (trp_bind C S H rep _ _
        (spLoopG_trp decFC posC b blkOC bdig0 o0 segs nb InvJ hInvM hSkip hP hF hB x n (by omega) P hx)
        fun P' y hy => spStepG_trp C S H rep decFC posC b blkOC bdig0 o0 segs nb InvJ hInvM hSkip hP hF hB n
          (by omega) y P' hy)

/-- **THE SINGLE PASS's `hpos`, GUARDED**: `2·(nb + 2)` counted positions from component facts asked on the path only:
`hIn` when segment 0 is `raw0`, the position tag's value is `p0` and the IN-C decoder accepts at `p0` with `d`; `hB`
on `PathF` for `j < nb`, the invariant indexed by blocks done. -/
theorem vSingOCG_trp (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < nb → InvJ j P y → InvJ (j + 1) P y)
    (P0 : List (QB L × Dig)) (hNew : Trp C S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P tn, InvN P tn → Trp C S H rep 0 InvS P (jOpsOC tn hdr))
    (hIn : ∀ P t0 raw0 p0 (d : InSeg × Dig × Dig), segs[0]? = some raw0 → (posC t0).run H = p0 →
      (decInC raw0 (st0 t0) p0).run H = some d → InvS P t0 → Trp C S H rep 0
        (fun P' t1 => InvJ 0 P' (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)) P
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)))
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hI : ∀ P raw b p, PosN C S H rep 0 P ((decInC raw b p).runLog H).2)
    (hF : ∀ P j raw b p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P b j raw p fr fin y, j < nb → PathF decFC posC b segs H j raw p fr fin y.1 → InvJ j P y →
      Trp C S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
    (hO : ∀ P raw b p, PosN C S H rep 0 P ((decOutC raw b p).runLog H).2) :
    PosN C S H rep (2 * (nb + 2)) P0
      ((vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).runLog H).2 := by
  unfold vSingOC inPre
  refine (trp_mono C S H rep (n := 0 + (0 + 2 * (nb + 2))) (m := 2 * (nb + 2)) (Q := fun _ _ => True)
    (Q' := fun _ _ => True) (by omega) (fun _ _ _ => trivial)
    (trp_bind C S H rep (n1 := 0) (n2 := 0 + 2 * (nb + 2)) (Q1 := InvN) (Q2 := fun _ _ => True) _ _ hNew
      fun P1 tn h1 => trp_bind C S H rep (n1 := 0) (n2 := 2 * (nb + 2)) (Q1 := InvS) (Q2 := fun _ _ => True) _ _
        (hHdr P1 tn h1) fun P2 t0 h2 => ?_)).1
  · dsimp only
    cases hr0 : segs[0]? with
    | none =>
      exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ _ => trivial) (trp_ret C S H rep (Q := fun _ _ => True) _ trivial)
    | some raw0 =>
      refine trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
        (trp_bind C S H rep (n1 := 2) (n2 := 0 + (0 + (2 * nb + 2)))
          (Q1 := fun P' a => InvS P' t0 ∧ (posC t0).run H = a) _ _
          ⟨hP P2 t0, hInvSM _ _ _ h2, rfl⟩ fun P3 p0 h3 =>
        trp_bind C S H rep (n1 := 0) (n2 := 0 + (2 * nb + 2))
          (Q1 := fun P' od => InvS P' t0 ∧ (decInC raw0 (st0 t0) p0).run H = od) _ _
          ⟨hI P3 raw0 (st0 t0) p0, hInvSM _ _ _ h3.1, rfl⟩ fun P4 od h4 => ?_)
      rcases od with _ | d
      · exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ _ => trivial)
          (trp_ret C S H rep (Q := fun _ _ => True) _ trivial)
      · exact trp_bind C S H rep _ _ (hIn P4 t0 raw0 p0 d hr0 h3.2 h4.2 h4.1) fun P5 t1 h5 =>
          trp_bind C S H rep _ _
            (spLoopG_trp C S H rep decFC posC (st0 t0) blkOC bdig0 o0 segs nb InvJ hInvM hSkip hP
              (fun P j raw p => hF P j raw _ p) (fun P j raw p fr fin y => hB P (st0 t0) j raw p fr fin y) _ nb
              le_rfl P5 h5)
            fun P6 y _ => outOC_trp C S H rep posC decOutC (st0 t0) segs nb hP (fun P raw p => hO P raw _ p) y P6

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- **The guard holds on an accepting path**: at `VSing`'s one-block fixture, block 0's path is met by the decoder
returning `fxFr`. -/
theorem fxPath_ok (G : QB 64 → Dig) (t : Tr) :
    PathF (Bytes := List UInt8) (fun _ _ _ _ => .ret (some (fxFr, zeroDig))) (fun _ => .ret zeroDig) zeroDig [[], []] G 0 [] zeroDig fxFr
      zeroDig t :=
  ⟨rfl, rfl, rfl⟩

/-- **Failure fixture**: with a refusing frame decoder no frame meets the guard. -/
theorem fxPath_fail (G : QB 64 → Dig) (t : Tr) (raw : List UInt8) (p : Dig) (fr : Core × Option (List UInt8))
    (fin : Dig) :
    ¬ PathF (Bytes := List UInt8) (fun _ _ _ _ => (.ret none : OC (QB 64) Dig _)) (fun _ => .ret zeroDig) zeroDig [[], []] G 0 raw p fr
      fin t := by
  rintro ⟨-, -, h⟩
  cases h

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (QB 64 → Dig) × Tr
  premises _ := True
  honestAccepts x :=
    PathF (Bytes := List UInt8) (fun _ _ _ _ => .ret (some (fxFr, zeroDig))) (fun _ => .ret zeroDig) zeroDig [[], []] x.1 0 [] zeroDig fxFr
        zeroDig x.2
      ∧ ¬ PathF (Bytes := List UInt8) (fun _ _ _ _ => (.ret none : OC (QB 64) Dig _)) (fun _ => .ret zeroDig) zeroDig [[], []] x.1 0 [] zeroDig
        fxFr zeroDig x.2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => zeroDig, PosOC.tr0), trivial, fxPath_ok _ _, fxPath_fail _ _ _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG
