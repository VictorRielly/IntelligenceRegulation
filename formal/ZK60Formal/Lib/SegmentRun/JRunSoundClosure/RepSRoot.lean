/-
Profile J v2 (D109), lane J7 instance, item 6 (the replay listings at S's pass), part 4: **the run root's listing
`hR_hd` and its `hposN` / `hrep` at the recording pass**, with the block computations left as ONE named fact.

The run root's listing at the oracle `H` is the lifted step heads of the run's actual operations (`RunHd.hdsR` at
`RepSRun.opsA … blocks`: the header, `bind_root`, IN-C and every block's run operations the pass takes at `H`; the
header alone on an early exit). Here, at any decoders and block computation, IN-C at the leaf rule's contract
`RtIncLJ.RtIncL lr`:

* `hdsRA` (the listing), `RootQ` (every query of the listed chain is in a log), `hdr_pfx_opsA` (the header is a prefix
  of the run's operations), `len_hdsRA`, `rootQ_of_atP` (the run-root invariant `InvR.AtP` at the run's operations
  gives `RootQ`);
* **`root_trpR`**: `Trp (2·(blocks + 2))` of the single pass with the post-condition `RootQ`, from
  `RepSRun.vSingOCR_trp` at `InvR.AtP`: `hNew`, `hHdr`, `hIn` (IN-C uncapped by `RepSInv.jcIn_fullL`), the position
  tag and every LISTING premise discharged (`RunHd.hdsR_pfx` with `RepSRun.sA_pfx` / `sA_succ_blk`: the operations of
  every state the pass reaches are a prefix of the run's);
* **`hposN_rootT`**, **`hrep_rootT`**: at the recording pass `VSingT.vOCJsTG au …` (any authenticator, decoders and
  first rung): `PosN 56` of its log after any prefix `P0`, and every query of the run root's listed chain in
  `P0 ++` its log (`J7DataTQG.hposN` / `hrep` at `q = (cR, hR_hd G)`).

Left as named premises (none carrying a conclusion): the run rule parses the run's operations and their items fit
(`hpar`, `hfit`, from the bundle's `Wf`); the decoders' `PosN 0` facts (`hI`, `hF`, `hO`); the run root listed with
the run's start (`hc`, `hcst`); and **`hBlk`**: a block computation run from a transcript meeting `AtP` at `pre`, whose
operations extend `pre` within the listing, keeps `AtP` at `pre ++` its operations with no counted position (the
block's own analysis: run-transcript replays, the terminal part, the tower, anchor and plan chains).

No bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RunHd`'s (at `L = 64` the one-squeeze run's listing carries its item;
at `L = 10` it carries none, so the fit premise is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSRun
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSInv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg NIt)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd (hdsR hdsR_items hdsR_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (posOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp vSingOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP atP_mono trp_imp trp_opsP trp_newP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv (jcIn_fullL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSPos (vOCJsTG_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun

/-! ## 1. The listing and its final fact -/

section List

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {Bytes InSeg : Type}

/-- **The header is a prefix of the run's operations.** -/
theorem hdr_pfx_opsA (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes) (n : ℕ) :
    hdr <+: opsA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs n := by
  cases hx : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs with
  | none => rw [opsA_none H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs n hx]
  | some x =>
    rw [opsA_some H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs n x hx]
    have hx2 : hdr <+: x.2 := by
      unfold x1A at hx
      revert hx
      cases segs[0]? with
      | none => intro h; cases h
      | some raw0 =>
        dsimp only
        cases (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H with
        | none => intro h; cases h
        | some d =>
          intro h
          cases h
          rw [List.append_assoc]
          exact List.prefix_append _ _
    exact hx2.trans (sA_pfx H decFC posC _ blkOC segs x 0 n (Nat.zero_le n))

variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **Every query of a listed chain is in the log `P`.** -/
def RootQ (S : Steps (ItF R Ks L)) (H : QB L → Dig) (c : ι) (hds : List (ItF R Ks L)) (P : List (QB L × Dig)) :
    Prop :=
  ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC (hds.flatMap S.items)), z ∈ P.map Prod.fst

theorem rootQ_mono (S : Steps (ItF R Ks L)) (H : QB L → Dig) (c : ι) (hds : List (ItF R Ks L))
    (P P' : List (QB L × Dig)) (h : RootQ (st := st) (hinj := hinj) (hst := hst) S H c hds P) :
    RootQ (st := st) (hinj := hinj) (hst := hst) S H c hds (P ++ P') := by
  intro z hz
  rw [List.map_append]
  exact List.mem_append_left _ (h z hz)

/-- The listing's item count is the operation count. -/
theorem len_hdsR (key : Option Dig) (hk : Ks key) (ops : List Op)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => W (c + off key)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std key t).Fits R L) :
    ((hdsR R Ks L off W key hk ops).flatMap (stepsF R Ks L off W hW hW64).items).length = ops.length := by
  have h := congrArg List.length (hdsR_items R Ks L off W hW hW64 key hk ops hpar hfit)
  rw [List.length_map, List.length_map, opItems_length] at h
  exact h

/-- **The run-root invariant at the run's operations gives `RootQ`.** -/
theorem rootQ_of_atP (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (cR : ι) (key : Option Dig)
    (hk : Ks key) (ops : List Op)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => W (c + off key)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std key t).Fits R L) (P : List (QB L × Dig)) (t : Tr)
    (h : AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR (hdsR R Ks L off W key hk ops) key P t ops) :
    RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
      (hdsR R Ks L off W key hk ops) P := by
  have hq := h.2.2.2.2
  rwa [List.take_of_length_le (le_of_eq (len_hdsR off W hW hW64 key hk ops hpar hfit))] at hq

end List

/-! ## 2. The run root's triple -/

section Root

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {PB : Type}

/-- **The run root's listing at `H`**: the lifted step heads of the run's operations the pass takes. -/
noncomputable def hdsRA (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hk : Ks key) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List (List UInt8)) :
    List (ItF R Ks L) :=
  hdsR R Ks L off W key hk (opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC
    decIn decF blkOC segs blocks)

/-- **THE RUN ROOT'S TRIPLE** (module header): `Trp (2·(blocks + 2))` of the single pass with the post-condition
`RootQ` at the run root's listing `hdsRA`. -/
theorem root_trpR (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (domain : List UInt8) (key : Option Dig)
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
    (hBlk : ∀ P j fr t pre, j < blocks →
      AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P t pre →
      (opItems 0 (pre ++ ((blkOC j fr t).run H).1)).map (NIt.std key)
        <+: ((hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs).flatMap
          (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1) →
      Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0
        (fun P' z => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
          (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P' z.2 (pre ++ z.1)) P
        (blkOC j fr t))
    (P0 : List (QB L × Dig)) :
    Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep (2 * (blocks + 2))
      (fun P' _ => RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) P') P0
      (vSingOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
        decF blkOC o0 blocks decOut segs) := by
  -- the run's operations, their listing, and the listing premises' form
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
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF blkOC segs) key P y.1 y.2)
    _
    (fun P P' t h => atP_mono _ H rep cR _ key P P' t hdr h)
    (fun P P' y h => atP_mono _ H rep cR _ key P P' y.1 y.2 h)
    (fun P P' h => rootQ_mono _ H cR _ P P' h) P0
    (trp_newP _ H rep cR _ hc domain key hL hcst P0)
    (fun P h => trp_opsP _ H rep cR _ key P _ [] hdr h (by
      rw [List.nil_append]
      exact hpf hdr (hdr_pfx_opsA H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks)))
    (fun P h hx => hfin P _ (by
      rw [opsA_none H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks hx]
      exact h))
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
      refine trp_imp _ H rep 0 (fun P' t1 h1 => ?_)
        (trp_opsP _ H rep cR _ key P _ hdr _ h (hpf _ (by rw [← List.append_assoc]; exact hpre)))
      rw [← List.append_assoc] at h1
      exact h1)
    (fun P t => ⟨Finset.range 2, by simp, posOC_posOK _ _ H rep P t⟩)
    hI hF
    (fun x hx P j raw q fr fin hj hpath h => by
      obtain ⟨hr, hq, hd⟩ := hpath
      have hsucc := sA_succ_blk H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x j raw fr fin hr
        (by rw [hq]; exact hd)
      have hpre := sA_pfx H decF posOC (Tr.state (t0A H domain key hdr)) blkOC segs x (j + 1) blocks (by omega)
      rw [hsucc, ← opsA_some H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn
        decF blkOC segs blocks x hx] at hpre
      exact hBlk P j fr _ _ hj h (hpf _ hpre))
    (fun x hx P h => hfin P _ (by
      rw [opsA_some H domain key hdr _ _ _ _ posOC decIn decF blkOC segs blocks x hx]
      exact h))
    hO

end Root

/-! ## 3. At the recording pass -/

section Pass

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {PB FPj : Type}

/-- **`hposN` and the run root's `hrep` at the recording pass** (`J7DataTQG.hposN`, and `hrep` at `q = (cR, hR_hd G)`):
`PosN 56` of `vOCJsTG au …`'s log after `P0`, and every query of the run root's listed chain in `P0 ++` that log. -/
theorem root_passT (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L) (domain : List UInt8)
    (key : Option Dig) (hk : Ks key) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) (lr : LeafRule) (Lq : ℕ)
    (hL20 : 2 ^ 20 ≤ Lq) (Ic : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p) (cR : ι)
    (hc : (cR, hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) ∈ rep)
    (hL : (startMsg domain).length ≤ L) (hcst : st cR = (key, ⟨startMsg domain, hL⟩))
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len
      V.stmtDigest Tr.state posOC decIn decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t))
      segs blocks ∧ Link.StpOK (fun c => W (c + off key)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 (opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC
      decIn decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs blocks),
      (NIt.std key t).Fits R L)
    (hI : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decIn raw b q).runLog H).2)
    (hF : ∀ P j raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decF j raw b q).runLog H).2)
    (hO : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decOut raw b q).runLog H).2)
    (hBlk : ∀ P j fr t pre, j < blocks →
      AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) key P t pre →
      (opItems 0 (pre ++ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)).run H).1)).map (NIt.std key)
        <+: ((hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs).flatMap
          (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1) →
      Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0
        (fun P' z => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
          (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
            (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) key P' z.2 (pre ++ z.1)) P
        (prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)))
    (P0 : List (QB L × Dig)) :
    PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 56 P0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2
    ∧ RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
        (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs)
      (P0 ++ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2) := by
  have h := root_trpR off W hW hW64 H rep domain key hk hdr Vi p cx0 V decIn decF decOut
    (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 segs lr Lq hL20 Ic cR hc hL hcst hpar
    hfit hI hF hO hBlk P0
  rw [vOCJsTG_log]
  exact ⟨h.1, h.2⟩

end Pass

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `RunHd`'s (the one-squeeze run's listing carries its item at
`L = 64` and none at `L = 10`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := RunHd.nonVacuitySpec.Fixture
  premises x := RunHd.nonVacuitySpec.premises x
  honestAccepts x := RunHd.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := RunHd.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot
