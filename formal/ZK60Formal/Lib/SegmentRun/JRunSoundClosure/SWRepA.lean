/-
Profile J v2 (D109), the S bundle's replay listings with the anchor and plan chains of ruling J7c-pos1 (a), part 4:
**the recording pass's path-pinned triple and the anchor and plan chains' carried fact** (generic: any authenticator,
decoders, block parameters and first rung).

* **`frmA_ran`** (a frame on block `j`'s path means block `j` runs: `SWTrpP.RanP` after the entry), **`ancP_ran`**,
  **`plnP_ran`** (a non-empty anchor or plan listing of the pass belongs to a block that runs);
* **`ancA_len`**, **`plnA_len`**, **`ancP_len`**, **`plnP_len`** (each listed anchor or plan chain carries at most its
  three absorbs' items);
* **`AqAP`** (block `k`'s anchor and plan chains' queries are in a log: the per-block fact `SWTrpP.root_trpRP` carries
  to the end of the pass), **`aqAP_mono`**;
* **`hne_JT`** (`root_trpRP`'s `hne` at `TwTerm.blkOCJT`, every authenticator: the block's operations start with the
  two stage absorbs);
* **`root_passTP`**: at the recording pass `VSingT.vOCJsTG au …`, `PosN 56` of its log after `P0`, the run root's
  `RootQ` and `FnP` (every block that runs has its fact) at `P0 ++` that log, from the path-pinned block premise
  (`RepSRoot.root_passT` with `root_trpRP` in place of `root_trpR`).

Named premises (none carries a conclusion): those of `root_trpRP` (`hpar`, `hfit`, the decoders' `PosN 0`, the run
root listed with its start, the path-pinned block premise); `hne` is discharged. No probability bound; the constant
does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RungFitJ`'s (the parent absorb fits under the empty predicate; failure
control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWAnL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSPos
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepA

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp vSingOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSPos (vOCJsTG_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcBlkOCT prj_jcBlkOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (anchorOps ctxOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTrpP
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL

/-! ## 1. A non-empty listing belongs to a block that runs -/

section Ran

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) {InSeg : Type}
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List (List UInt8))

/-- **A frame on block `j`'s path means block `j` runs** after the entry. -/
theorem frmA_ran (j : ℕ) (e : (Core × Option (List UInt8)) × Tr)
    (h : frmA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j = some e) :
    ∃ x, x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x
      ∧ RanP H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j := by
  unfold frmA at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · cases h
    · rename_i raw hr
      split at h
      · cases h
      · rename_i d hd
        exact ⟨x, hx, raw, _, d.1, d.2, hr, rfl, hd⟩

variable (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
  (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (hkO : Ks (some cfg.kOpen))

/-- **A non-empty anchor listing belongs to a block that runs.** -/
theorem ancP_ran (j : ℕ)
    (h : ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO j
      ≠ []) :
    ∃ x, x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x
      ∧ RanP H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j := by
  unfold ancP at h
  split at h
  · exact absurd rfl h
  · rename_i e he
    exact frmA_ran H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j e he

/-- **A non-empty plan listing belongs to a block that runs.** -/
theorem plnP_ran (j : ℕ)
    (h : plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO j
      ≠ []) :
    ∃ x, x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x
      ∧ RanP H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j := by
  unfold plnP at h
  split at h
  · exact absurd rfl h
  · rename_i e he
    exact frmA_ran H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j e he

end Ran

/-! ## 2. Each listed anchor or plan chain carries at most three items -/

section Len

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable (hR : RmPins R) (hL : 256 ≤ L)
variable (H : QB L → Dig) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (d0 : BlockSrc × List Fp2 × List Fp2) (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (hkO : Ks (some cfg.kOpen))

include hR hL in
theorem ancA_len (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((ancA R Ks H J bdig0 nB d0 cfg F hkO j fr t).flatMap (stepsF R Ks L off W hW hW64).items).length ≤ 3 := by
  unfold ancA
  split
  · simp
  · rename_i r _
    have h := congrArg List.length (anc_items R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO
      (((tmA H J bdig0 nB d0 j fr t).2.key).getD zeroDig) r.1)
    rw [List.length_map, List.length_map, opItems_length] at h
    rw [h]
    exact le_of_eq rfl

include hR hL in
theorem plnA_len (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((plnA R Ks H J bdig0 nB d0 cfg F hkO j fr t).flatMap (stepsF R Ks L off W hW hW64).items).length ≤ 3 := by
  unfold plnA
  split
  · simp
  · rename_i r _
    have h := congrArg List.length (ctx_items R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO cfg.later r.2.1)
    rw [List.length_map, List.length_map, opItems_length] at h
    rw [h]
    exact le_of_eq rfl

variable (domain : List UInt8) (key : Option Dig) (hdr : List Op) {InSeg : Type}
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List (List UInt8))

include hR hL in
theorem ancP_len (j : ℕ) :
    ((ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO
      j).flatMap (stepsF R Ks L off W hW hW64).items).length ≤ 3 := by
  unfold ancP
  split
  · simp
  · exact ancA_len R Ks off W hW hW64 hR hL H J bdig0 nB d0 cfg F hkO j _ _

include hR hL in
theorem plnP_len (j : ℕ) :
    ((plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO
      j).flatMap (stepsF R Ks L off W hW hW64).items).length ≤ 3 := by
  unfold plnP
  split
  · simp
  · exact plnA_len R Ks off W hW hW64 hR hL H J bdig0 nB d0 cfg F hkO j _ _

end Len

/-! ## 3. The carried fact and `hne` -/

section Aq

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)

/-- **Block `k`'s anchor and plan chains' queries are in the log `P`** (the listings `hA`, `hP`). -/
def AqAP (cA cP : ι) (hA hP : ℕ → List It) (k : ℕ) (P : List (QB L × Dig)) : Prop :=
  (∀ z ∈ OC.queries H ((C.toEnc cA).chainOC ((hA k).flatMap S.items)), z ∈ P.map Prod.fst)
  ∧ (∀ z ∈ OC.queries H ((C.toEnc cP).chainOC ((hP k).flatMap S.items)), z ∈ P.map Prod.fst)

theorem aqAP_mono (cA cP : ι) (hA hP : ℕ → List It) :
    ∀ k P P', AqAP C S H cA cP hA hP k P → AqAP C S H cA cP hA hP k (P ++ P') := by
  intro k P P' h
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [List.map_append]
    exact List.mem_append_left _ (h.1 z hz)
  · rw [List.map_append]
    exact List.mem_append_left _ (h.2 z hz)

end Aq

section Ne

variable {L : ℕ} {FP : Type}

/-- **`root_trpRP`'s `hne` at `blkOCJT`** (every authenticator): the block's operations start with the two stage
absorbs. -/
theorem hne_JT (H : QB L → Dig) (au : AuOC L) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) :
    ∀ j fr t, ((prj (blkOCJT au J bdig0 nB d0 tags cfg F j fr t)).run H).1 ≠ [] := by
  intro j fr t
  unfold blkOCJT
  rw [prj_jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB)
    (fun j fr sc t => prj (jcTermOCHT au tags cfg F nB j fr sc t)) (fun _ _ _ _ => rfl) j fr t]
  unfold jcBlkOC
  simp only [OC.run_bind]
  exact List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _

end Ne

/-! ## 4. The recording pass's path-pinned triple -/

section Pass

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {PB FPj : Type}

/-- **THE RECORDING PASS, PATH-PINNED** (module header): `PosN 56` of `vOCJsTG au …`'s log after `P0`, and `RootQ`
and `FnP` at `P0 ++` that log. -/
theorem root_passTP (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L) (domain : List UInt8)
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
    (Aq : ℕ → List (QB L × Dig) → Prop) (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P'))
    (hBlk : ∀ x, x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs
        = some x →
      ∀ P j raw q fr fin, j < blocks →
      PathF decF posOC (Tr.state (t0A H domain key hdr)) segs H j raw q fr fin
        (sA H decF posOC (Tr.state (t0A H domain key hdr))
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).1 →
      AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
        (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) key P
        (sA H decF posOC (Tr.state (t0A H domain key hdr))
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).1
        (sA H decF posOC (Tr.state (t0A H domain key hdr))
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).2 →
      (opItems 0 ((sA H decF posOC (Tr.state (t0A H domain key hdr))
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).2
          ++ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr (sA H decF posOC (Tr.state (t0A H domain key hdr))
            (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).1)).run H).1)).map
          (NIt.std key)
        <+: ((hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs).flatMap
          (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1) →
      Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0
        (fun P' z => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep cR
          (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
            (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) key P' z.2
          ((sA H decF posOC (Tr.state (t0A H domain key hdr))
            (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).2 ++ z.1) ∧ Aq j P') P
        (prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr (sA H decF posOC (Tr.state (t0A H domain key hdr))
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).1)))
    (P0 : List (QB L × Dig)) :
    PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 56 P0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2
    ∧ RootQ (st := st) (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H cR
      (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
        (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs)
      (P0 ++ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2)
    ∧ FnP H decF posOC (Tr.state (t0A H domain key hdr))
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs Aq blocks
      (x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs)
      (P0 ++ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2) := by
  have h := root_trpRP off W hW hW64 H rep domain key hk hdr Vi p cx0 V decIn decF decOut
    (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 segs lr Lq hL20 Ic cR hc hL hcst hpar
    hfit hI hF hO Aq hAqM (hne_JT H au J V.blockDigest nB d0 tags cfg F) hBlk P0
  rw [vOCJsTG_log]
  exact ⟨h.1, h.2.1, h.2.2⟩

end Pass

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RungFitJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RungFitJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepA
