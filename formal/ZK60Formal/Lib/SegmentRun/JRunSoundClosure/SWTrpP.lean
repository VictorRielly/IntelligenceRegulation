/-
Profile J v2 (D109), the S bundle's `hposN` with the anchor and plan listings of ruling J7c-pos1 (a), part 2: **the run
root's triple with the block premise PINNED TO THE PASS'S PATH**, and a per-block fact carried to the end of the pass.

`RepSRoot.root_trpR` asks its block premise `hBlk` at EVERY transcript and operation prefix meeting the run-root
invariant `AtP`. A listing of the anchor and plan chains pinned to the actual run cannot meet that premise at prefixes
the run does not reach. Here the twin takes it only along the pass's own states (`RepSRun.vSingOCR_trp`'s path-pinned
`hB`): block `j` runs from the state `sA H … x j` after the entry `x`, on its path `VSingG.PathF`. It also carries a
per-block fact `Aq j` (monotone in the log; at S: the block's anchor and plan chains' queries in the log, for `hrep`)
from each block that runs to the end of the pass:

* `RanP` (block `i` runs: its path holds at the pass's state), **`sA_lt`** (a running block lengthens the operations;
  its value's operations are non-empty), **`sA_npfx`** (so the operations after it are no prefix of any earlier state's);
* `ExP` (every block that ran before the state `y`, by the operations of `y`, has its fact), `FnP` (every block that
  ran has its fact): **`exP_mono`**, **`fnP_mono`**, **`fnP_none`** (no entry, no block), **`exP_init`** (at the entry
  no block has run), **`exP_step`** (a block keeps `ExP` and adds its own fact), **`exP_fin`**;
* **`root_trpRP`**: `Trp (2·(blocks + 2))` of the single pass with the post-condition `RootQ ∧ FnP`, from the
  path-pinned block premise.

Named premises (none carries a conclusion): those of `root_trpR` with `hBlk` replaced by its path-pinned form, the
block value's operations non-empty (`hne`; at J the stage absorbs come first), and `Aq`'s monotonicity. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RepSRoot`'s (at `L = 64` the one-squeeze run's listing carries its item;
at `L = 10` it carries none).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSRoot
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTrpP

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd (hdsR_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (posOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp vSingOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP atP_mono trp_imp trp_opsP trp_newP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv (jcIn_fullL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot

/-! ## 1. Blocks that run, and the carried fact (generic) -/

section Gen

variable {L : ℕ} {Bytes : Type}
variable (H : QB L → Dig) (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)

/-- **Block `i` runs** after the entry `x`: its path holds at the pass's state. -/
def RanP (x : Tr × List Op) (i : ℕ) : Prop :=
  ∃ raw q fr fin, PathF decFC posC b segs H i raw q fr fin (sA H decFC posC b blkOC segs x i).1

/-- **A running block lengthens the operations** (its value's operations are non-empty). -/
theorem sA_lt (hne : ∀ j fr t, ((blkOC j fr t).run H).1 ≠ []) (x : Tr × List Op) (i : ℕ)
    (h : RanP H decFC posC b blkOC segs x i) :
    (sA H decFC posC b blkOC segs x i).2.length < (sA H decFC posC b blkOC segs x (i + 1)).2.length := by
  obtain ⟨raw, q, fr, fin, hr, hq, hd⟩ := h
  rw [sA_succ_blk H decFC posC b blkOC segs x i raw fr fin hr (by rw [hq]; exact hd), List.length_append]
  have := List.length_pos_iff_ne_nil.mpr (hne i fr (sA H decFC posC b blkOC segs x i).1)
  omega

/-- **After a running block `i`, the operations are no prefix of an earlier state's.** -/
theorem sA_npfx (hne : ∀ j fr t, ((blkOC j fr t).run H).1 ≠ []) (x : Tr × List Op) (n i : ℕ) (hn : n ≤ i)
    (h : RanP H decFC posC b blkOC segs x i) :
    ¬ (sA H decFC posC b blkOC segs x (i + 1)).2 <+: (sA H decFC posC b blkOC segs x n).2 := fun hp => by
  have h1 := (sA_pfx H decFC posC b blkOC segs x n i hn).length_le
  have h2 := hp.length_le
  have h3 := sA_lt H decFC posC b blkOC segs hne x i h
  omega

variable (Aq : ℕ → List (QB L × Dig) → Prop) (nb : ℕ) (X1 : Option (Tr × List Op))

/-- **Every block that ran before the state `y`** (by `y`'s operations) has its fact at `P`. -/
def ExP (P : List (QB L × Dig)) (y : Tr × List Op) : Prop :=
  ∀ x, X1 = some x → ∀ i < nb, RanP H decFC posC b blkOC segs x i →
    (sA H decFC posC b blkOC segs x (i + 1)).2 <+: y.2 → Aq i P

/-- **Every block that ran** has its fact at `P`. -/
def FnP (P : List (QB L × Dig)) : Prop :=
  ∀ x, X1 = some x → ∀ i < nb, RanP H decFC posC b blkOC segs x i → Aq i P

theorem exP_mono (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P')) (P P' : List (QB L × Dig)) (y : Tr × List Op)
    (h : ExP H decFC posC b blkOC segs Aq nb X1 P y) : ExP H decFC posC b blkOC segs Aq nb X1 (P ++ P') y :=
  fun x hx i hi hr hp => hAqM i P P' (h x hx i hi hr hp)

theorem fnP_mono (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P')) (P P' : List (QB L × Dig))
    (h : FnP H decFC posC b blkOC segs Aq nb X1 P) : FnP H decFC posC b blkOC segs Aq nb X1 (P ++ P') :=
  fun x hx i hi hr => hAqM i P P' (h x hx i hi hr)

/-- No entry, no block. -/
theorem fnP_none (hX : X1 = none) (P : List (QB L × Dig)) : FnP H decFC posC b blkOC segs Aq nb X1 P :=
  fun x hx => by
    rw [hX] at hx
    cases hx

/-- **At the entry no block has run.** -/
theorem exP_init (hne : ∀ j fr t, ((blkOC j fr t).run H).1 ≠ []) (x : Tr × List Op) (hx : X1 = some x)
    (P : List (QB L × Dig)) (y : Tr × List Op) (hy : y.2 = x.2) : ExP H decFC posC b blkOC segs Aq nb X1 P y :=
  fun x' hx' i _ hr hp => by
    rw [hx] at hx'
    cases hx'
    rw [hy] at hp
    exact absurd hp (sA_npfx H decFC posC b blkOC segs hne x 0 i (Nat.zero_le _) hr)

/-- **A block keeps `ExP` and adds its own fact.** -/
theorem exP_step (hne : ∀ j fr t, ((blkOC j fr t).run H).1 ≠ []) (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P'))
    (x : Tr × List Op) (hx : X1 = some x) (j : ℕ) (raw : Bytes) (q : Dig) (fr : Core × Option (List UInt8))
    (fin : Dig) (hpath : PathF decFC posC b segs H j raw q fr fin (sA H decFC posC b blkOC segs x j).1)
    (P P' : List (QB L × Dig)) (hE : ExP H decFC posC b blkOC segs Aq nb X1 P (sA H decFC posC b blkOC segs x j))
    (hA : Aq j (P ++ P')) :
    ExP H decFC posC b blkOC segs Aq nb X1 (P ++ P')
      (((blkOC j fr (sA H decFC posC b blkOC segs x j).1).run H).2,
        (sA H decFC posC b blkOC segs x j).2 ++ ((blkOC j fr (sA H decFC posC b blkOC segs x j).1).run H).1) :=
  fun x' hx' i hi hr hp => by
    rw [hx] at hx'
    cases hx'
    obtain ⟨hr0, hq0, hd0⟩ := hpath
    have hsucc := sA_succ_blk H decFC posC b blkOC segs x j raw fr fin hr0 (by rw [hq0]; exact hd0)
    have hp' : (sA H decFC posC b blkOC segs x (i + 1)).2 <+: (sA H decFC posC b blkOC segs x (j + 1)).2 := by
      rw [hsucc]
      exact hp
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hAqM i P P' (hE x hx i hi hr (sA_pfx H decFC posC b blkOC segs x (i + 1) j hij))
    · exact hA
    · exact absurd hp' (sA_npfx H decFC posC b blkOC segs hne x (j + 1) i hij hr)

/-- **At the pass's last state**, every block that ran has its fact. -/
theorem exP_fin (x : Tr × List Op) (hx : X1 = some x) (P : List (QB L × Dig))
    (h : ExP H decFC posC b blkOC segs Aq nb X1 P (sA H decFC posC b blkOC segs x nb)) :
    FnP H decFC posC b blkOC segs Aq nb X1 P :=
  fun x' hx' i hi hr => by
    rw [hx] at hx'
    cases hx'
    exact h x hx i hi hr (sA_pfx H decFC posC b blkOC segs x (i + 1) nb hi)

end Gen

/-! ## 2. The run root's triple, path-pinned -/

section Root

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {PB : Type}

/-- **THE RUN ROOT'S TRIPLE, PATH-PINNED** (module header): `Trp (2·(blocks + 2))` of the single pass with the
post-condition `RootQ ∧ FnP`, the block premise asked only at the pass's own states on block `j`'s path. -/
theorem root_trpRP (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (domain : List UInt8) (key : Option Dig)
    (hk : Ks key) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (segs : List (List UInt8)) (lr : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (Ic : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (cR : ι) (hc : (cR, hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) ∈ rep)
    (hL : (startMsg domain).length ≤ L) (hcst : st cR = (key, ⟨startMsg domain, hL⟩))
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len
      V.stmtDigest Tr.state posOC decIn decF blkOC segs blocks ∧ Link.StpOK (fun c => W (c + off key)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 (opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC
      decIn decF blkOC segs blocks), (NIt.std key t).Fits R L)
    (hI : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decIn raw b q).runLog H).2)
    (hF : ∀ P j raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decF j raw b q).runLog H).2)
    (hO : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decOut raw b q).runLog H).2)
    (Aq : ℕ → List (QB L × Dig) → Prop) (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P'))
    (hne : ∀ j fr t, ((blkOC j fr t).run H).1 ≠ [])
    (hBlk : ∀ x, x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs
        = some x →
      ∀ P j raw q fr fin, j < blocks →
      PathF decF posOC (Tr.state (t0A H domain key hdr)) segs H j raw q fr fin
        (sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).1 →
      AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P
        (sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).1
        (sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).2 →
      (opItems 0 ((sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).2
          ++ ((blkOC j fr (sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).1).run H).1)).map
          (NIt.std key)
        <+: ((hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs).flatMap
          (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1) →
      Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0
        (fun P' z => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
          (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P' z.2
          ((sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).2 ++ z.1) ∧ Aq j P') P
        (blkOC j fr (sA H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j).1))
    (P0 : List (QB L × Dig)) :
    Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep (2 * (blocks + 2))
      (fun P' _ => RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) P'
        ∧ FnP H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs Aq blocks
          (x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs) P') P0
      (vSingOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
        decF blkOC o0 blocks decOut segs) := by
  have hpf : ∀ pre, pre <+: opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC
      decIn decF blkOC segs blocks →
      (opItems 0 pre).map (NIt.std key) <+: ((hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs).flatMap
        (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1) :=
    fun pre hpre => hdsR_pfx R Ks L off W hW hW64 key hk _ pre hpre hpar hfit
  have hfin : ∀ P t, AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P t
      (opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn decF blkOC segs
        blocks) →
      RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) P :=
    fun P t h => rootQ_of_atP off W hW hW64 H rep cR key hk _ hpar hfit P t h
  refine vSingOCR_trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep domain key hdr
    (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn decF blkOC o0 blocks decOut
    segs
    (fun P t => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P t [])
    (fun P t => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P t hdr)
    (fun P y => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P y.1 y.2
      ∧ ExP H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs Aq blocks
        (x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs) P y)
    _
    (fun P P' t h => atP_mono _ H rep cR _ key P P' t hdr h)
    (fun P P' y h => ⟨atP_mono _ H rep cR _ key P P' y.1 y.2 h.1, exP_mono H decF posOC _ blkOC segs Aq blocks _ hAqM
      P P' y h.2⟩)
    (fun P P' h => ⟨rootQ_mono _ H cR _ P P' h.1, fnP_mono H decF posOC _ blkOC segs Aq blocks _ hAqM P P' h.2⟩) P0
    (trp_newP _ H rep cR _ hc domain key hL hcst P0)
    (fun P h => trp_opsP _ H rep cR _ key P _ [] hdr h (by
      rw [List.nil_append]
      exact hpf hdr (hdr_pfx_opsA H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks)))
    (fun P h hx => ⟨hfin P _ (by
      rw [opsA_none H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks hx]
      exact h), fnP_none H decF posOC _ blkOC segs Aq blocks _ hx P⟩)
    (fun P raw0 d hr hd h => by
      have hx1 := x1A_some H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn
        segs raw0 d hr hd
      obtain ⟨x, hx, hx2⟩ : ∃ x, x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state
          posOC decIn segs = some x ∧ x.2 = hdr ++ jBindOps (V.stmtDigest (Tr.state (t0A H domain key hdr))) d.2.1
            ++ inOpsJ Vi p cx0 d.1 := ⟨_, hx1, rfl⟩
      have hops := opsA_some H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn
        decF blkOC segs blocks x hx
      have hpre := sA_pfx H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x 0 blocks (Nat.zero_le _)
      rw [sA_zero, ← hops, hx2] at hpre
      rw [jcIn_fullL lr Lq hL20 Vi p (SigAd.gIn V) Ic cx0 d.1 _ _ d.2.1]
      refine trp_imp _ H rep 0 (fun P' t1 h1 => ⟨?_, ?_⟩)
        (trp_opsP _ H rep cR _ key P _ hdr _ h (hpf _ (by rw [← List.append_assoc]; exact hpre)))
      · rw [← List.append_assoc] at h1
        exact h1
      · exact exP_init H decF posOC _ blkOC segs Aq blocks _ hne x hx P' _ (by rw [hx2]))
    (fun P t => ⟨Finset.range 2, by simp, posOC_posOK _ _ H rep P t⟩)
    hI hF
    (fun x hx P j raw q fr fin hj hpath h => by
      have hpath' := hpath
      obtain ⟨hr, hq, hd⟩ := hpath'
      have hsucc := sA_succ_blk H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j raw fr fin hr
        (by rw [hq]; exact hd)
      have hpre := sA_pfx H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x (j + 1) blocks (by omega)
      rw [hsucc, ← opsA_some H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn
        decF blkOC segs blocks x hx] at hpre
      have hT := hBlk x hx P j raw q fr fin hj hpath h.1 (hpf _ hpre)
      exact ⟨hT.1, hT.2.1, exP_step H decF posOC _ blkOC segs Aq blocks _ hne hAqM x hx j raw q fr fin hpath P _ h.2
        hT.2.2⟩)
    (fun x hx P h => ⟨hfin P _ (by
      rw [opsA_some H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks x hx]
      exact h.1), exP_fin H decF posOC _ blkOC segs Aq blocks _ x hx P h.2⟩)
    hO

end Root

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `RepSRoot`'s (the one-squeeze run's listing carries its item at
`L = 64` and none at `L = 10`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RepSRoot.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RepSRoot.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTrpP
