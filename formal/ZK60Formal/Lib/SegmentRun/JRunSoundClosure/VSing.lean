/-
D102 step 7, J7 closure, item 2: **the single-pass oracle replay `vOC`** (the verifier's oracle-reading components
asked ONCE over the whole run, every block's `JOut` collected), its projection to `RepOC.jcRepOC`, its budget, and
the composition algebra for `ChgJ.run_chain_sound_FR`'s `hpos`.

`RepOC.jcRepOC … k` replays the run up to block `k` and returns block `k`'s `JOut` (the operations before it and its
stage operations, its decoded frame). The block provers `A_k := (runP Adv vOC).bind (ret ∘ f k)` need ONE oracle
computation `vOC` whose log is charged once. Here, generic in the components (at the installed record `PosOC.posOC`,
`DecIO.jDecInOC`, `DecOC.decFrameOC`, the block computation with `SrcSkip.jcSrcOCs`, `DecIO.decOutOC`):

* `inPre` (the fresh transcript, the header, segment 0's position tag and decoder, `bind_root` and IN-C, then a
  continuation), `tailOC` (block `k`'s position tag and frame decoder, its `JOut`), **`jcRepOC_inPre`** (`jcRepOC` IS
  `inPre` with the loop to `k` and `tailOC k`);
* `spStep` / `spLoop` (each block: position tag, frame decoder, then, on a decoded frame, its `JOut` recorded and the
  block computation run; on a missing segment or a refused frame the default `o0` recorded and the transcript kept, as
  `jcLoopOC`), `outOC` (THE OUT-C DECODE: segment `nb + 1`'s position tag and decoder, after the last block),
  **`vSingOC`** (`inPre` with `spLoop … nb` then `outOC`), `projOut o0 k` (the `k`-th collected `JOut`);
* **`spLoop_run`** (the loop's value: `jcLoopOC`'s state and the list of `tailOC j`'s values at every earlier state),
  **`vSingOC_proj`**: for `k < nb`, at EVERY oracle, `projOut o0 k (vSingOC ….run G) = (jcRepOC … k).run G`, so every
  value fact about `jcRepOC` (`RepOC.jcRepOC_runH`, hence `hBr`) holds at the projection;
* **`vSingOC_bounded`**: `1 + |hdr| + bP + bI + (2 + inLen) + Σ_{j<nb} (bP + bF j + qb j) + bP + bO`;
* the `hpos` algebra: `PosN` (`PosOK` with at most `n` counted positions), `posN_ret`, `posN_mono`, **`posN_bind`**;
  `Trp` (a computation's log is `PosN n` after the prefix `P`, and a post-condition holds of the longer prefix and its
  value), `trp_ret`, `trp_mono`, **`trp_bind`**; `spStep_trp`, **`spLoop_trp`** (`2·n` counted positions: the
  position tags), `outOC_trp`, **`vSingOC_trp`** (`2 + 2·nb + 2` counted positions, from component facts: the position
  tag `PosN 2`, the decoders `PosN 0`, and the IN part and the block computations `PosN 0` keeping a run invariant
  `Inv`); **`hpos_of_posN`** / `XpOf`: the counted positions `Xp G` with `card ≤ n` and `hpos` in
  `run_chain_sound_FR`'s exact form.

CHOICE: `vSingOC` INCLUDES the OUT-C decode (its position tag and decoder), so its counted positions are the position
tags of IN-C, the `nb` blocks and OUT-C: `nX = 2·(nb + 2)`, at J (`nb = blocks = 26`) `nX = 56` (`nX_J`); the run's
trailer tags are not asked by `vOC`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one block (`nb = 1`) with a free position tag, a frame decoder returning
the frame `fxFr` (wire `some [1]`) and the empty block computation: the single pass collects block 0's frame
(`fxLoop_run`: its `JOut` carries `fxFr`'s wire, not the default `o0`'s `none`); failure fixture: with a frame decoder
refusing, the collected entry is the default (`fxLoop0_run`), so the collected list reads the decoder.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepOC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VPos

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VSing

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_append posOK_nil shiftX card_shiftX_le)
open Finset

/-! ## 1. The single pass -/

section Def

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The IN part shared by the replays**: the fresh transcript, the header, segment 0's position tag and decoder,
`bind_root` and IN-C, then the continuation at the header transcript and the state after IN-C (default `dflt` on a
missing segment 0 or a refused IN-C). -/
def inPre {β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → Tr × List Op → OC (QB L) Dig β) : OC (QB L) Dig β :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret dflt
    | some raw0 => (posC t0).bind fun p0 => (decInC raw0 (st0 t0) p0).bind fun od =>
      match od with
      | none => .ret dflt
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          cont t0 (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)

/-- **Block `k`'s `JOut` from the loop's state `y`**: its position tag and frame decoder (`jcRepOC`'s tail). -/
def tailOC (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig) (bdig0 : ℕ → Dig) (o0 : JOut) (segs : List Bytes) (k : ℕ)
    (y : Tr × List Op) : OC (QB L) Dig JOut :=
  match segs[k + 1]? with
  | none => .ret o0
  | some raw => (posC y.1).bind fun p => (decFC k raw b p).bind fun oe =>
    match oe with
    | none => .ret o0
    | some e => .ret ((y.2 ++ jStageOps k (bdig0 k), e.1.2), e.1.1)

/-- **`jcRepOC` is `inPre` with the loop to `k` and `tailOC k`.** -/
theorem jcRepOC_inPre (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (segs : List Bytes) :
    jcRepOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k segs
      = inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs o0 fun t0 x =>
          (jcLoopOC decFC posC (st0 t0) blkOC segs x k).bind (tailOC decFC posC (st0 t0) bdig0 o0 segs k) :=
  rfl

/-- **One block of the single pass**: its position tag and frame decoder; on a decoded frame its `JOut` recorded and
the block computation run; otherwise the default recorded and the state kept. -/
def spStep (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (j : ℕ) (x : (Tr × List Op) × List JOut) : OC (QB L) Dig ((Tr × List Op) × List JOut) :=
  match segs[j + 1]? with
  | none => .ret (x.1, x.2 ++ [o0])
  | some raw => (posC x.1.1).bind fun p => (decFC j raw b p).bind fun od =>
    match od with
    | none => .ret (x.1, x.2 ++ [o0])
    | some d => (blkOC j d.1 x.1.1).bind fun z =>
        .ret ((z.2, x.1.2 ++ z.1), x.2 ++ [((x.1.2 ++ jStageOps j (bdig0 j), d.1.2), d.1.1)])

/-- **The single pass over the first `n` blocks.** -/
def spLoop (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x : Tr × List Op) : ℕ → OC (QB L) Dig ((Tr × List Op) × List JOut)
  | 0 => .ret (x, [])
  | j + 1 => (spLoop decFC posC b blkOC bdig0 o0 segs x j).bind (spStep decFC posC b blkOC bdig0 o0 segs j)

/-- **The OUT-C decode after the last block**: segment `nb + 1`'s position tag and decoder. -/
def outOC (posC : Tr → OC (QB L) Dig Dig) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (b : Dig)
    (segs : List Bytes) (nb : ℕ) (y : (Tr × List Op) × List JOut) : OC (QB L) Dig (List JOut × Option Oo) :=
  match segs[nb + 1]? with
  | none => .ret (y.2, none)
  | some raw => (posC y.1.1).bind fun p => (decOutC raw b p).bind fun oo => .ret (y.2, oo)

/-- **THE SINGLE-PASS ORACLE REPLAY**: IN-C, the `nb` blocks (every `JOut` collected), then the OUT-C decode. -/
def vSingOC (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    OC (QB L) Dig (List JOut × Option Oo) :=
  inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs (List.replicate nb o0, none) fun t0 x =>
    (spLoop decFC posC (st0 t0) blkOC bdig0 o0 segs x nb).bind (outOC posC decOutC (st0 t0) segs nb)

/-- The `k`-th collected `JOut` (default `o0`). -/
def projOut (o0 : JOut) (k : ℕ) (o : List JOut × Option Oo) : JOut := o.1.getD k o0

end Def

/-! ## 2. Values -/

section Val

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **`inPre` under a map**: equal defaults and continuations equal under `g` at `G` give equal values. -/
theorem inPre_map {β γ : Type} (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes)
    (d1 : β) (d2 : γ) (c1 : Tr → Tr × List Op → OC (QB L) Dig β) (c2 : Tr → Tr × List Op → OC (QB L) Dig γ)
    (g : β → γ) (hd : g d1 = d2) (hc : ∀ t0 x, g ((c1 t0 x).run G) = (c2 t0 x).run G) :
    g ((inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c1).run G)
      = (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d2 c2).run G := by
  unfold inPre
  simp only [OC.run_bind]
  rcases segs[0]? with _ | raw0
  · exact hd
  · simp only [OC.run_bind]
    rcases (decInC raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
      ((posC ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)).run G)).run G with _ | d
    · exact hd
    · simp only [OC.run_bind]
      exact hc _ _

/-- **The single pass's value**: `jcLoopOC`'s state, and `tailOC j`'s value at the loop's state before block `j`, for
every `j < n`. -/
theorem spLoop_run (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, (spLoop decFC posC b blkOC bdig0 o0 segs x n).run G
      = ((jcLoopOC decFC posC b blkOC segs x n).run G,
          (List.range n).map fun j =>
            (tailOC decFC posC b bdig0 o0 segs j ((jcLoopOC decFC posC b blkOC segs x j).run G)).run G)
  | 0 => rfl
  | n + 1 => by
    rw [spLoop, OC.run_bind, spLoop_run G decFC posC b blkOC bdig0 o0 segs x n, jcLoopOC, OC.run_bind,
      List.range_succ, List.map_append, List.map_singleton]
    unfold spStep tailOC
    rcases segs[n + 1]? with _ | raw
    · rfl
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC ((jcLoopOC decFC posC b blkOC segs x n).run G).1).run G)).run G with _ | d
      · rfl
      · dsimp only
        rw [OC.run_bind, OC.run_bind]
        rfl

theorem outOC_run_fst (G : QB L → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (b : Dig) (segs : List Bytes) (nb : ℕ)
    (y : (Tr × List Op) × List JOut) : ((outOC posC decOutC b segs nb y).run G).1 = y.2 := by
  unfold outOC
  rcases segs[nb + 1]? with _ | raw
  · rfl
  · simp only [OC.run_bind]
    rfl

/-- **THE PROJECTION IS THE PER-BLOCK REPLAY**: for `k < nb`, at every oracle, the single pass's `k`-th collected
`JOut` is `jcRepOC … k`'s value. -/
theorem vSingOC_proj (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (k : ℕ) (hk : k < nb) :
    projOut o0 k ((vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC
        segs).run G)
      = (jcRepOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k segs).run G := by
  rw [jcRepOC_inPre]
  refine inPre_map G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ _ _ (projOut o0 k) ?_ ?_
  · simp [projOut, List.getD_eq_getElem?_getD, hk]
  · intro t0 x
    rw [OC.run_bind, OC.run_bind]
    unfold projOut
    rw [outOC_run_fst, spLoop_run]
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl

/-- At J's block count the counted positions of the single pass: the position tags of IN-C, the 26 blocks and OUT-C. -/
theorem nX_J : 2 * (blocks + 2) = 56 := rfl

end Val

/-! ## 3. Budget -/

section Bud

variable {L : ℕ} {Bytes InSeg Oo : Type}

theorem spLoop_bounded
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (bP : ℕ) (bF qb : ℕ → ℕ) (hP : ∀ t, (posC t).Bounded bP) (hF : ∀ j r b p, (decFC j r b p).Bounded (bF j))
    (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, (spLoop decFC posC b blkOC bdig0 o0 segs x n).Bounded (∑ j ∈ Finset.range n, (bP + (bF j + qb j)))
  | 0 => trivial
  | n + 1 => by
    rw [Finset.sum_range_succ]
    refine OC.Bounded.bind (spLoop_bounded decFC posC b blkOC bdig0 o0 bP bF qb hP hF hB segs x n) fun y => ?_
    unfold spStep
    rcases segs[n + 1]? with _ | raw
    · trivial
    · refine OC.Bounded.bind (hP _) fun p => OC.Bounded.bind (hF n raw b p) fun od => ?_
      rcases od with _ | d
      · trivial
      · have := OC.Bounded.bind (k := fun z : List Op × Tr =>
          (OC.ret ((z.2, y.1.2 ++ z.1), y.2 ++ [((y.1.2 ++ jStageOps n (bdig0 n), d.1.2), d.1.1)]) :
            OC (QB L) Dig ((Tr × List Op) × List JOut))) (q := 0) (hB n d.1 y.1.1) (fun _ => trivial)
        simpa using this

/-- **The single pass's budget**: the fresh transcript, the header, IN-C's position tag, decoder and `bind_root` +
IN-C, every block's position tag, frame decoder and computation, OUT-C's position tag and decoder. -/
theorem vSingOC_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo))
    (bP bI bO : ℕ) (bF qb : ℕ → ℕ) (hP : ∀ t, (posC t).Bounded bP) (hI : ∀ r b s, (decInC r b s).Bounded bI)
    (hF : ∀ j r b p, (decFC j r b p).Bounded (bF j)) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j))
    (hO : ∀ r b p, (decOutC r b p).Bounded bO) (segs : List Bytes) :
    (vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).Bounded
      (1 + (hdr.length + (bP + (bI + ((2 + inLen) + (∑ j ∈ Finset.range nb, (bP + (bF j + qb j))
        + (bP + (bO + 0)))))))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  rcases segs[0]? with _ | raw0
  · trivial
  · refine OC.Bounded.bind (hP t0) fun p0 => OC.Bounded.bind (hI raw0 (st0 t0) p0) fun od => ?_
    rcases od with _ | d
    · trivial
    · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => ?_
      refine OC.Bounded.bind (spLoop_bounded decFC posC (st0 t0) blkOC bdig0 o0 bP bF qb hP hF hB segs _ nb)
        fun y => ?_
      unfold outOC
      rcases segs[nb + 1]? with _ | raw
      · trivial
      · exact OC.Bounded.bind (hP y.1.1) fun p => OC.Bounded.bind (hO raw (st0 t0) p) fun _ => trivial

end Bud

/-! ## 4. The `hpos` algebra -/

section Pos

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)
  (rep : List (ι × List It))

/-- **`PosOK` with at most `n` counted positions.** -/
def PosN (n : ℕ) (P LV : List (QB L × Dig)) : Prop := ∃ X : Finset ℕ, X.card ≤ n ∧ PosOK C S H rep X P LV

theorem posN_ret {α : Type} (n : ℕ) (P : List (QB L × Dig)) (a : α) :
    PosN C S H rep n P ((OC.ret a : OC (QB L) Dig α).runLog H).2 :=
  ⟨∅, by simp, posOK_nil C S H rep ∅ P⟩

theorem posN_mono {n m : ℕ} {P LV : List (QB L × Dig)} (hnm : n ≤ m) (h : PosN C S H rep n P LV) :
    PosN C S H rep m P LV := by
  obtain ⟨X, hc, hp⟩ := h
  exact ⟨X, hc.trans hnm, hp⟩

/-- **A bind's log**: the counted positions add. -/
theorem posN_bind {α β : Type} {n1 n2 : ℕ} {P : List (QB L × Dig)} (x : OC (QB L) Dig α) (f : α → OC (QB L) Dig β)
    (h1 : PosN C S H rep n1 P (x.runLog H).2) (h2 : PosN C S H rep n2 (P ++ (x.runLog H).2) ((f (x.run H)).runLog H).2) :
    PosN C S H rep (n1 + n2) P ((x.bind f).runLog H).2 := by
  obtain ⟨X1, c1, p1⟩ := h1
  obtain ⟨X2, c2, p2⟩ := h2
  refine ⟨X1 ∪ shiftX (x.runLog H).2.length X2,
    (card_union_le _ _).trans (add_le_add c1 ((card_shiftX_le _ _).trans c2)), ?_⟩
  rw [OC.runLog_bind]
  exact posOK_append C S H p1 p2

/-- **A triple**: the computation's log is `PosN n` after the prefix `P`, and `Q` holds of the longer prefix and the
computation's value. -/
def Trp {α : Type} (n : ℕ) (Q : List (QB L × Dig) → α → Prop) (P : List (QB L × Dig)) (c : OC (QB L) Dig α) : Prop :=
  PosN C S H rep n P (c.runLog H).2 ∧ Q (P ++ (c.runLog H).2) (c.run H)

theorem trp_ret {α : Type} {Q : List (QB L × Dig) → α → Prop} {P : List (QB L × Dig)} (a : α) (h : Q P a) :
    Trp C S H rep 0 Q P (OC.ret a) := by
  refine ⟨posN_ret C S H rep 0 P a, ?_⟩
  show Q (P ++ []) a
  rw [List.append_nil]
  exact h

theorem trp_mono {α : Type} {n m : ℕ} {Q Q' : List (QB L × Dig) → α → Prop} {P : List (QB L × Dig)}
    {c : OC (QB L) Dig α} (hnm : n ≤ m) (hQ : ∀ P a, Q P a → Q' P a) (h : Trp C S H rep n Q P c) :
    Trp C S H rep m Q' P c :=
  ⟨posN_mono C S H rep hnm h.1, hQ _ _ h.2⟩

/-- **The triples compose along a bind.** -/
theorem trp_bind {α β : Type} {n1 n2 : ℕ} {Q1 : List (QB L × Dig) → α → Prop} {Q2 : List (QB L × Dig) → β → Prop}
    {P : List (QB L × Dig)} (x : OC (QB L) Dig α) (f : α → OC (QB L) Dig β) (h1 : Trp C S H rep n1 Q1 P x)
    (h2 : ∀ P' a, Q1 P' a → Trp C S H rep n2 Q2 P' (f a)) : Trp C S H rep (n1 + n2) Q2 P (x.bind f) := by
  obtain ⟨p1, q1⟩ := h1
  obtain ⟨p2, q2⟩ := h2 _ _ q1
  refine ⟨posN_bind C S H rep x f p1 p2, ?_⟩
  rw [OC.runLog_bind, OC.run_bind, ← List.append_assoc]
  exact q2

variable {Bytes InSeg Oo : Type}

/-- **One block of the single pass**: two counted positions (its position tag), the run invariant kept. -/
theorem spStep_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j fr y, Inv P y → Trp C S H rep 0 (fun P' z => Inv P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
    (j : ℕ) (x : (Tr × List Op) × List JOut) (P : List (QB L × Dig)) (hx : Inv P x.1) :
    Trp C S H rep 2 (fun P' z => Inv P' z.1) P (spStep decFC posC b blkOC bdig0 o0 segs j x) := by
  unfold spStep
  rcases segs[j + 1]? with _ | raw
  · exact trp_mono C S H rep (Nat.zero_le 2) (fun _ _ h => h) (trp_ret C S H rep _ hx)
  · refine trp_mono C S H rep (le_of_eq (by norm_num : 2 + (0 + 0) = 2)) (fun _ _ h => h)
      (trp_bind C S H rep (n1 := 2) (n2 := 0 + 0) (Q1 := fun P' _ => Inv P' x.1) _ _
        ⟨hP P x.1.1, hInvM _ _ _ hx⟩ fun P1 p hp1 =>
      trp_bind C S H rep (n1 := 0) (n2 := 0) (Q1 := fun P' _ => Inv P' x.1) _ _
        ⟨hF P1 j raw p, hInvM _ _ _ hp1⟩ fun P2 od hp2 => ?_)
    rcases od with _ | d
    · exact trp_ret C S H rep _ hp2
    · exact trp_mono C S H rep (le_refl _) (fun _ _ h => h)
        (trp_bind C S H rep (n1 := 0) (n2 := 0) _ _ (hB P2 j d.1 x.1 hp2) fun P3 z hz => trp_ret C S H rep _ hz)

/-- **The single pass over `n` blocks**: `2·n` counted positions (the blocks' position tags), the run invariant
kept. -/
theorem spLoop_trp (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hF : ∀ P j raw p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j fr y, Inv P y → Trp C S H rep 0 (fun P' z => Inv P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
    (x : Tr × List Op) :
    ∀ n (P : List (QB L × Dig)), Inv P x →
      Trp C S H rep (2 * n) (fun P' y => Inv P' y.1) P (spLoop decFC posC b blkOC bdig0 o0 segs x n)
  | 0, P, hx => trp_ret C S H rep _ hx
  | n + 1, P, hx =>
    trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
      (trp_bind C S H rep _ _ (spLoop_trp decFC posC b blkOC bdig0 o0 segs Inv hInvM hP hF hB x n P hx)
        fun P' y hy => spStep_trp C S H rep decFC posC b blkOC bdig0 o0 segs Inv hInvM hP hF hB n y P' hy)

/-- **The OUT-C decode**: two counted positions (its position tag). -/
theorem outOC_trp (posC : Tr → OC (QB L) Dig Dig) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (b : Dig)
    (segs : List Bytes) (nb : ℕ) (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hO : ∀ P raw p, PosN C S H rep 0 P ((decOutC raw b p).runLog H).2) (y : (Tr × List Op) × List JOut)
    (P : List (QB L × Dig)) :
    Trp C S H rep 2 (fun _ _ => True) P (outOC posC decOutC b segs nb y) := by
  unfold outOC
  rcases segs[nb + 1]? with _ | raw
  · exact trp_mono C S H rep (Nat.zero_le 2) (fun _ _ h => h) (trp_ret C S H rep _ trivial)
  · exact trp_mono C S H rep (le_of_eq (by norm_num : 2 + (0 + 0) = 2)) (fun _ _ h => h)
      (trp_bind C S H rep (n1 := 2) (n2 := 0 + 0) (Q1 := fun _ _ => True) _ _ ⟨hP P y.1.1, trivial⟩ fun P1 p _ =>
        trp_bind C S H rep (n1 := 0) (n2 := 0) (Q1 := fun _ _ => True) _ _ ⟨hO P1 raw p, trivial⟩ fun _ _ _ =>
          trp_ret C S H rep _ trivial)

/-- **THE SINGLE PASS's `hpos` FROM COMPONENT FACTS**: `2 + 2·nb + 2` counted positions (the position tags of IN-C,
the blocks and OUT-C), from: the fresh transcript (`hNew`, establishing `InvN`), the header replay (`hHdr`, from `InvN`
to `InvS`), `bind_root` + IN-C (`hIn`, from `InvS` to the run invariant `Inv`), the position tag (`PosN 2`), the
decoders (`PosN 0`), the block computations (`PosN 0`, keeping `Inv`). -/
theorem vSingOC_trp (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (Inv : List (QB L × Dig) → Tr × List Op → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ P P' y, Inv P y → Inv (P ++ P') y)
    (P0 : List (QB L × Dig)) (hNew : Trp C S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P tn, InvN P tn → Trp C S H rep 0 InvS P (jOpsOC tn hdr))
    (hIn : ∀ P t0 (d : InSeg × Dig × Dig), InvS P t0 → Trp C S H rep 0
      (fun P' t1 => Inv P' (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)) P
      (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)))
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hI : ∀ P raw b p, PosN C S H rep 0 P ((decInC raw b p).runLog H).2)
    (hF : ∀ P j raw b p, PosN C S H rep 0 P ((decFC j raw b p).runLog H).2)
    (hB : ∀ P j fr y, Inv P y → Trp C S H rep 0 (fun P' z => Inv P' (z.2, y.2 ++ z.1)) P (blkOC j fr y.1))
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
    rcases segs[0]? with _ | raw0
    · exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ _ => trivial) (trp_ret C S H rep (Q := fun _ _ => True) _ trivial)
    · refine trp_mono C S H rep (le_of_eq (by ring)) (fun _ _ h => h)
        (trp_bind C S H rep (n1 := 2) (n2 := 0 + (0 + (2 * nb + 2))) (Q1 := fun P' _ => InvS P' t0) _ _
          ⟨hP P2 t0, hInvSM _ _ _ h2⟩ fun P3 p0 h3 =>
        trp_bind C S H rep (n1 := 0) (n2 := 0 + (2 * nb + 2)) (Q1 := fun P' _ => InvS P' t0) _ _
          ⟨hI P3 raw0 (st0 t0) p0, hInvSM _ _ _ h3⟩ fun P4 od h4 => ?_)
      rcases od with _ | d
      · exact trp_mono C S H rep (Nat.zero_le _) (fun _ _ _ => trivial)
          (trp_ret C S H rep (Q := fun _ _ => True) _ trivial)
      · exact trp_bind C S H rep _ _ (hIn P4 t0 d h4) fun P5 t1 h5 =>
          trp_bind C S H rep _ _
            (spLoop_trp C S H rep decFC posC (st0 t0) blkOC bdig0 o0 segs Inv hInvM hP (fun P j raw p => hF P j raw _ p)
              hB _ nb P5 h5)
            fun P6 y _ => outOC_trp C S H rep posC decOutC (st0 t0) segs nb hP (fun P raw p => hO P raw _ p) y P6

end Pos

/-! ## 5. `hpos` in `run_chain_sound_FR`'s form -/

section Hpos

variable {ι It β α : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It)

/-- **The counted positions** chosen from a `PosN` fact at every oracle. -/
noncomputable def XpOf (rep : (QB L → Dig) → List (ι × List It)) (n : ℕ) (Adv : OC (QB L) Dig β)
    (vOC : β → OC (QB L) Dig α) (h : ∀ G, PosN C S G (rep G) n (Adv.runLog G).2 ((vOC (Adv.run G)).runLog G).2)
    (G : QB L → Dig) : Finset ℕ :=
  Classical.choose (h G)

/-- **`hpos` and `hX` from `PosN` at every oracle**: `Xp := XpOf …` has at most `n` positions and every position of
the components' log is a non-link, counted, or a replayed step (`run_chain_sound_FR`'s exact `hpos`). -/
theorem hpos_of_posN (rep : (QB L → Dig) → List (ι × List It)) (n : ℕ) (Adv : OC (QB L) Dig β)
    (vOC : β → OC (QB L) Dig α) (h : ∀ G, PosN C S G (rep G) n (Adv.runLog G).2 ((vOC (Adv.run G)).runLog G).2) :
    (∀ G, (XpOf C S rep n Adv vOC h G).card ≤ n)
    ∧ ∀ G t e, ((vOC (Adv.run G)).runLog G).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ XpOf C S rep n Adv vOC h G
      ∨ RepAt C S G (rep G) ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2.take t) e.1 :=
  ⟨fun G => (Classical.choose_spec (h G)).1, fun G t e he => (Classical.choose_spec (h G)).2 t e he⟩

end Hpos

/-! ## Non-vacuity -/

section NonVac

/-- The fixture frame: the null core with the wire `[1]`. -/
def fxFr : Core × Option (List UInt8) := (ncCore, some [1])

/-- The fixture's single pass over one block: a free position tag, the frame decoder `dec`, the empty block
computation. -/
def fxLoop (dec : ℕ → List UInt8 → Dig → Dig → OC (QB 64) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (x : Tr × List Op) : OC (QB 64) Dig ((Tr × List Op) × List JOut) :=
  spLoop dec (fun _ => .ret zeroDig) zeroDig (fun _ _ t => .ret ([], t)) (fun _ => zeroDig) (([], none), ncCore)
    [[], []] x 1

/-- **The single pass collects block 0's decoded frame.** -/
theorem fxLoop_run (G : QB 64 → Dig) (x : Tr × List Op) :
    (fxLoop (fun _ _ _ _ => .ret (some (fxFr, zeroDig))) x).run G
      = (x, [((x.2 ++ jStageOps 0 zeroDig, some [1]), ncCore)]) := by
  simp [fxLoop, spLoop, spStep, fxFr, OC.run_bind, OC.run]

/-- **Failure fixture**: with a refusing frame decoder the collected entry is the default. -/
theorem fxLoop0_run (G : QB 64 → Dig) (x : Tr × List Op) :
    (fxLoop (fun _ _ _ _ => .ret none) x).run G = (x, [(([], none), ncCore)]) := by
  simp [fxLoop, spLoop, spStep, OC.run_bind, OC.run]

/-- The component's non-vacuity (gate convention): at every oracle and state, the single pass over one block collects
the decoded frame's wire `some [1]`; with a refusing decoder it collects the default's `none`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr × List Op
  premises _ := True
  honestAccepts x := (∀ G : QB 64 → Dig,
      (((fxLoop (fun _ _ _ _ => .ret (some (fxFr, zeroDig))) x).run G).2.map (fun o => o.1.2)) = [some [1]])
    ∧ ∀ G : QB 64 → Dig, (((fxLoop (fun _ _ _ _ => .ret none) x).run G).2.map (fun o => o.1.2)) = [none]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(PosOC.tr0, []), trivial, fun G => by rw [fxLoop_run]; rfl, fun G => by rw [fxLoop0_run]; rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VSing
