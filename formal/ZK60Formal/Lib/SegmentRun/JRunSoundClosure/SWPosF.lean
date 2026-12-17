/-
Profile J v2 (D109), the S bundle's `hposN` at the pass's own listings, part 7: **the recording pass's two cases**
(generic: any chain family, decoders, block computation and first rung).

* **`posN_len`** (a log segment is `PosN` at its own length: every position counted), **`jOpsOC_log_le`** (`jOpsOC`
  asks at most one query per operation), **`t0A_eq`** (`RepSRun.t0A` is the header run from the fresh keyed
  transcript);
* **`vSingOCT_opsA`**: when IN-C decodes (`RepSRun.x1A … = some x`), the recording pass `VSingT.vSingOCT`'s final
  operations ARE `(RepSRun.sA … x nb).2` at the projected block computation (the operations `root_passTP`'s run
  listing reads);
* **`vSingOCT_posN_none`**: when segment `0` is absent or IN-C is refused (`x1A … = none`), the pass's log is the fresh
  transcript's, the header's, at most one position tag's and one decoder's: `PosN (|hdr| + 2)` from the fresh
  transcript's and the decoder's `PosN 0` and the position tag's `PosN 2` alone (no block, no OUT-C);
* **`extL_cons`**, **`extL_sub_cons`** (`SWPosR.ExtL` along an extra listed chain).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RungFitJ`'s (the parent absorb fits under the empty predicate; failure
control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWLpA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (sA t0A tnA x1A x1A_some x1A_ref x1A_none0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN posN_bind posN_mono posN_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosR (ExtL posN_ext)
open ZK60.Exec.StageV
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (Trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP trp_newP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (opsA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot (hdsRA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTrpP (FnP fnP_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepA (root_passTP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (posOC_posOK)

/-! ## 1. Counting and the header run -/

section Cnt

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)
  (rep : List (ι × List It))

/-- **A log segment is `PosN` at its own length** (every position counted). -/
theorem posN_len (P LV : List (QB L × Dig)) : PosN C S H rep LV.length P LV :=
  ⟨Finset.range LV.length, by rw [Finset.card_range], fun t e he => by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp he
    exact Or.inr (Or.inl (Finset.mem_range.mpr h))⟩

end Cnt

/-- `jOpsOC` asks at most one query per operation. -/
theorem jOpsOC_log_le {L : ℕ} (G : QB L → Dig) :
    ∀ (t : Tr) (ops : List Op), ((jOpsOC (L := L) t ops).runLog G).2.length ≤ ops.length
  | _, [] => by
    rw [ZK60.J.Run.jOpsOC.eq_1]
    exact le_of_eq rfl
  | t, .absorb l x :: ops => by
    rw [ZK60.J.Run.jOpsOC.eq_2]
    split
    · rw [RepChI.runLog_ask_snd, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (jOpsOC_log_le G _ ops)
    · exact (jOpsOC_log_le G _ ops).trans (Nat.le_succ _)
  | t, .squeeze :: ops => by
    rw [ZK60.J.Run.jOpsOC.eq_3]
    split
    · rw [RepChI.runLog_ask_snd, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (jOpsOC_log_le G _ ops)
    · exact (jOpsOC_log_le G _ ops).trans (Nat.le_succ _)

/-- `RepSRun.t0A` is the header run from the fresh keyed transcript. -/
theorem t0A_eq {L : ℕ} (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) :
    t0A H domain key hdr = runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr := by
  unfold t0A tnA
  rw [jcNewOC_run, jOpsOC_run]

/-! ## 2. The two cases of the recording pass -/

section Pass

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **WHEN IN-C DECODES, THE PASS'S FINAL OPERATIONS ARE `sA`'s** after `nb` blocks at the projected block
computation. -/
theorem vSingOCT_opsA (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (x : Tr × List Op)
    (hx : x1A G domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x) :
    ((VSingT.vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC
        segs).run G).1.2.2
      = (sA G decFC posC (st0 (t0A G domain key hdr)) (fun j fr t => prj (blkOCT j fr t)) segs x nb).2 := by
  rcases h0 : segs[0]? with _ | raw0
  · rw [x1A_none0 G domain key hdr inOps inLen stmtD0 st0 posC decInC segs h0] at hx
    cases hx
  · rcases hd : (decInC raw0 (st0 (t0A G domain key hdr)) ((posC (t0A G domain key hdr)).run G)).run G with _ | d
    · rw [x1A_ref G domain key hdr inOps inLen stmtD0 st0 posC decInC segs raw0 h0 hd] at hx
      cases hx
    · rw [x1A_some G domain key hdr inOps inLen stmtD0 st0 posC decInC segs raw0 d h0 hd] at hx
      cases hx
      have hd' := hd
      rw [t0A_eq] at hd'
      unfold VSingT.vSingOCT
      rw [SBX.inPre_eqD, OpnICg.inPreD_runE domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ G raw0 h0 d
        hd', OC.run_bind]
      unfold VSingT.outOCT VSingF.outOCF
      rw [OC.run_bind, OC.run_bind]
      rw [t0A_eq]
      exact congrArg Prod.snd (SWLpA.spLoopT_sA G decFC posC _ blkOCT bdig0 o0 segs _ nb)

variable {ι It : Type} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig) (rep : List (ι × List It))

/-- **WHEN SEGMENT `0` IS ABSENT OR IN-C IS REFUSED**, the pass asks the fresh transcript, the header, at most one
position tag and one IN-C decode: `PosN (|hdr| + 2)`. -/
theorem vSingOCT_posN_none (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (hx : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = none)
    (hNew : ∀ P, PosN C S H rep 0 P ((jcNewOC (L := L) domain key).runLog H).2)
    (hP : ∀ P t, PosN C S H rep 2 P ((posC t).runLog H).2)
    (hI : ∀ P raw b p, PosN C S H rep 0 P ((decInC raw b p).runLog H).2) (P : List (QB L × Dig)) :
    PosN C S H rep (hdr.length + 2) P
      ((VSingT.vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC
        segs).runLog H).2 := by
  unfold VSingT.vSingOCT
  rw [SBX.inPre_eqD]
  unfold SBX.inPreD
  refine posN_mono C S H rep (n := 0 + (hdr.length + 2)) (by omega) (posN_bind C S H rep _ _ (hNew P) ?_)
  dsimp only
  refine posN_bind C S H rep _ _ (posN_mono C S H rep (jOpsOC_log_le H _ hdr) (posN_len C S H rep _ _)) ?_
  have eT : (jOpsOC ((jcNewOC (L := L) domain key).run H) hdr).run H = t0A H domain key hdr := rfl
  rw [eT]
  rcases h0 : segs[0]? with _ | raw0
  · simp only
    exact posN_mono C S H rep (Nat.zero_le _) (posN_ret C S H rep 0 _ _)
  · simp only
    refine posN_mono C S H rep (n := 2 + 0) (by omega) (posN_bind C S H rep _ _ (hP _ _) ?_)
    refine posN_mono C S H rep (n := 0 + 0) (by omega) (posN_bind C S H rep _ _ (hI _ _ _ _) ?_)
    rcases hd : (decInC raw0 (st0 (t0A H domain key hdr)) ((posC (t0A H domain key hdr)).run H)).run H with _ | d
    · simp only
      exact posN_ret C S H rep 0 _ _
    · rw [x1A_some H domain key hdr inOps inLen stmtD0 st0 posC decInC segs raw0 d h0 hd] at hx
      cases hx

end Pass

/-! ## 3. Extensions along an extra listed chain -/

section Ext

variable {ι It : Type} (S : Steps It)

/-- An extra chain whose items begin a listed chain of the same root adds nothing. -/
theorem extL_cons (c : ι) (hds hds' : List It) (rep : List (ι × List It)) (hm : (c, hds') ∈ rep)
    (hp : hds.flatMap S.items <+: hds'.flatMap S.items) : ExtL S ((c, hds) :: rep) rep := by
  intro c' h' hm'
  rcases List.mem_cons.mp hm' with e | hm'
  · cases e
    exact ⟨hds', hm, hp⟩
  · exact ⟨h', hm', List.prefix_refl _⟩

/-- A listing extends to itself with one more chain. -/
theorem extL_sub_cons (a : ι × List It) (rep : List (ι × List It)) : ExtL S rep (a :: rep) :=
  fun _ h hm => ⟨h, List.mem_cons_of_mem _ hm, List.prefix_refl _⟩

end Ext

/-! ## 4. The recording pass at a target listing, both cases -/

section Pass2

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {PB FPj : Type}

/-- **The path-pinned block premise** of `SWRepA.root_passTP` (its `hBlk`), named. -/
def BlkP (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L) (domain : List UInt8)
    (key : Option Dig) (hk : Ks key) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (segs : List (List UInt8)) (cR : ι)
    (Aq : ℕ → List (QB L × Dig) → Prop) : Prop :=
  ∀ x, x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs = some x →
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
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs x j).1))

/-- **THE RECORDING PASS AT A TARGET LISTING, BOTH CASES**: `PosN 56` of `vOCJsTG au …`'s log after `P0` at a
listing `rep` that holds the run root at `hR`, and `FnP` at `P0 ++` that log. When IN-C decodes, `root_passTP` at
`(cR, hdsRA …) :: rep` and the bridge `hdsRA`'s items `<+:` `hR`'s; when segment `0` is absent or IN-C is refused,
`vSingOCT_posN_none` (`|hdr| + 2 ≤ 56`) and `FnP` holds vacuously. -/
theorem passPF (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : AuOC L) (domain : List UInt8)
    (key : Option Dig) (hk : Ks key) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) (lr : LeafRule) (Lq : ℕ)
    (hL20 : 2 ^ 20 ≤ Lq) (Ic : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p) (cR : ι)
    (hR : List (ItF R Ks L)) (hcR : (cR, hR) ∈ rep)
    (hL : (startMsg domain).length ≤ L) (hcst : st cR = (key, ⟨startMsg domain, hL⟩))
    (hpf : ∀ x, x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs
        = some x →
      (∃ Z : List Link.Stp, Link.stpsOps Z = opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len
        V.stmtDigest Tr.state posOC decIn decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t))
        segs blocks ∧ Link.StpOK (fun c => W (c + off key)) 0 Z)
      ∧ (∀ t ∈ opItems 0 (opsA H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC
        decIn decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs blocks),
        (NIt.std key t).Fits R L)
      ∧ (hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
          (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs).flatMap
          (stepsF R Ks L off W hW hW64).items <+: hR.flatMap (stepsF R Ks L off W hW hW64).items)
    (hI : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decIn raw b q).runLog H).2)
    (hF : ∀ P j raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decF j raw b q).runLog H).2)
    (hO : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0 P
      ((decOut raw b q).runLog H).2)
    (Aq : ℕ → List (QB L × Dig) → Prop) (hAqM : ∀ i P P', Aq i P → Aq i (P ++ P'))
    (hBlk : BlkP (st := st) (hinj := hinj) (hst := hst) off W hW hW64 H
      ((cR, hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
        (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) :: rep)
      au domain key hk hdr Vi p cx0 V decIn decF J nB d0 tags cfg F segs cR Aq)
    (hh : hdr.length + 2 ≤ 56) (P0 : List (QB L × Dig)) :
    PosN (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 56 P0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2
    ∧ FnP H decF posOC (Tr.state (t0A H domain key hdr))
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs Aq blocks
      (x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs)
      (P0 ++ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2) := by
  rcases hx : x1A H domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs
    with _ | x
  · refine ⟨?_, fnP_none _ _ _ _ _ _ _ _ _ rfl _⟩
    unfold vOCJsTG
    exact posN_mono _ _ _ _ hh (vSingOCT_posN_none (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep
      domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn decF
      (blkOCJT au J V.blockDigest nB d0 tags cfg F) o0 blocks decOut segs hx
      (fun P => (trp_newP (stepsF R Ks L off W hW hW64) H rep cR hR hcR domain key hL hcst P).1)
      (fun P t => ⟨Finset.range 2, by simp, posOC_posOK _ _ H rep P t⟩) hI P0)
  · obtain ⟨hpar, hfit, hext⟩ := hpf x hx
    have h := root_passTP off W hW hW64 H
      ((cR, hdsRA off W H domain key hk hdr Vi p cx0 V decIn decF
        (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) segs) :: rep)
      au domain key hk hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs lr Lq hL20 Ic cR
      List.mem_cons_self hL hcst hpar hfit
      (fun P raw b q => posN_ext _ _ H (extL_sub_cons _ _ rep) (hI P raw b q))
      (fun P j raw b q => posN_ext _ _ H (extL_sub_cons _ _ rep) (hF P j raw b q))
      (fun P raw b q => posN_ext _ _ H (extL_sub_cons _ _ rep) (hO P raw b q)) Aq hAqM hBlk P0
    rw [hx] at h
    exact ⟨posN_ext _ _ H (extL_cons _ cR _ hR rep hcR hext) h.1, h.2.2⟩

end Pass2

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RungFitJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RungFitJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosF
