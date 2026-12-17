/-
Profile J v2 (D109), lane J7 instance, item 6 (the replay listings at S's pass), part 1: **`hposN` of the recording
pass at ANY authenticator and decoders, reduced to the single pass's invariant premises**.

S checks its blocks through the recording pass `VSingT.vOCJsTG au … decIn decF decOut …` at the salted leaf's
authenticator and S's decoders (reading the statement). The v1 route (`PosJ.hposN_J`, `InvR.hposN_JR`) is stated at
`VInJ.vOCJ` with v1's block computation, and v1's `vOCJsT` reaches it only through the log equality at `jcAuthOC`
(`VSingT.vOCJsT_log`). Here, for every `au` and decoders:

* **`vOCJsTG_log`**: the log of `vOCJsTG au … decIn decF decOut …` is the log of the generic single pass
  `VSing.vSingOC` at the same decoders and the projected block computation `prj ∘ TwTerm.blkOCJT au …`
  (`VSingT.vSingOCT_proj`, `VLogF.vSingOCF_proj`; an equation of oracle computations, no whole-run `rfl`);
* **`hposN_JTG`**: `PosN 56` of that log at J's forest from `VSingG.vSingOCG_trp`'s invariant premises (`InvN`, `InvS`,
  `InvJ` with monotonicity and skip, `hNew`, `hHdr`, `hIn` on IN-C's path at `decIn`, `hB` on each block's guarded
  path at `prj ∘ blkOCJT au`), the position tag discharged (`VPos.posOC_posOK`), and the three decoders' `PosN 0`
  facts (`hI`, `hF`, `hO`) named;
* **`hposN_JT`**: the same at J's installed decoders (`vOCJsT au …`), the decoders' facts discharged under key
  separation as in `hposN_J` (`KeysQ`), for every authenticator `au`.

No premise carries a conclusion; no bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `PosJ`'s (a link query's one-entry log meets `PosN 1`; failure fixture: it
does not meet `PosN 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepSPos

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify (RtPart)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (posOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (allQ_notKs_tag posOK_allQ jDecInOC_keysQ groupReadOC_keysQ
  decFrameOC_keysQ decOutOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp vSingOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF vSingOCG_trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet vSingOCF_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT_proj vOCJsTG vOCJsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)

/-! ## 1. The recording pass's log is the single pass's -/

section Log

variable {L : ℕ} {PB FPj : Type}

/-- **THE RECORDING PASS'S LOG IS THE SINGLE PASS'S**, at every authenticator and decoders: the single pass at the
same decoders and the projected block computation `prj ∘ blkOCJT au …`. -/
theorem vOCJsTG_log (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) :
    ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog G).2
      = ((vSingOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut
          segs).runLog G).2 := by
  unfold vOCJsTG
  rw [← vSingOCF_proj, runLog_bindRet, ← vSingOCT_proj (blkOCT := blkOCJT au J V.blockDigest nB d0 tags cfg F)
    (blkOC := fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (hB := fun _ _ _ => rfl),
    runLog_bindRet]

end Log

/-! ## 2. `hposN` of the recording pass -/

section Pos

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {PB FPj : Type}

/-- **`hposN` OF THE RECORDING PASS AT ANY AUTHENTICATOR AND DECODERS** (module header): `PosN 56` of
`vOCJsTG au … decIn decF decOut …`'s log at J's forest, from the single pass's invariant premises and the decoders'
`PosN 0` facts. -/
theorem hposN_JTG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < blocks → InvJ j P y → InvJ (j + 1) P y)
    (P0 : List (QB L × Dig))
    (hNew : Trp (forestJ R Ks L st hinj hst) S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P tn, InvN P tn → Trp (forestJ R Ks L st hinj hst) S H rep 0 InvS P (jOpsOC tn hdr))
    (hIn : ∀ P t0 raw0 p0 (d : JInSeg Vi p × Dig × Dig), segs[0]? = some raw0 → (posOC t0).run H = p0 →
      (decIn raw0 (Tr.state t0) p0).run H = some d → InvS P t0 →
      Trp (forestJ R Ks L st hinj hst) S H rep 0
        (fun P' t1 => InvJ 0 P' (t1, hdr ++ jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)) P
        (jcOpsN (2 + (jIncPart p).len) t0 (jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)))
    (hI : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decIn raw b q).runLog H).2)
    (hF : ∀ P j raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decF j raw b q).runLog H).2)
    (hO : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decOut raw b q).runLog H).2)
    (hB : ∀ P b j raw q fr fin y, j < blocks →
      PathF decF posOC b segs H j raw q fr fin y.1 → InvJ j P y →
      Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P
        (prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr y.1))) :
    PosN (forestJ R Ks L st hinj hst) S H rep 56 P0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2 := by
  rw [vOCJsTG_log]
  exact vSingOCG_trp (forestJ R Ks L st hinj hst) S H rep domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len
    V.stmtDigest V.blockDigest Tr.state posOC decIn decF
    (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs InvN InvS InvJ
    hInvSM hInvM hSkip P0 hNew hHdr hIn (fun P t => ⟨Finset.range 2, by simp, posOC_posOK _ S H rep P t⟩)
    hI hF hB hO

/-- **`hposN` OF THE RECORDING PASS AT J'S INSTALLED DECODERS, AT ANY AUTHENTICATOR**: the decoders' facts discharged
under key separation (`hsep`), as in `PosJ.hposN_J`. -/
theorem hposN_JT (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (hsep : ∀ k, Ks k → KeySep V.maskTag k)
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < blocks → InvJ j P y → InvJ (j + 1) P y)
    (P0 : List (QB L × Dig))
    (hNew : Trp (forestJ R Ks L st hinj hst) S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P tn, InvN P tn → Trp (forestJ R Ks L st hinj hst) S H rep 0 InvS P (jOpsOC tn hdr))
    (hIn : ∀ P t0 raw0 p0 (d : JInSeg Vi p × Dig × Dig), segs[0]? = some raw0 → (posOC t0).run H = p0 →
      (decInJ Vi p V raw0 (Tr.state t0) p0).run H = some d → InvS P t0 →
      Trp (forestJ R Ks L st hinj hst) S H rep 0
        (fun P' t1 => InvJ 0 P' (t1, hdr ++ jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)) P
        (jcOpsN (2 + (jIncPart p).len) t0 (jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)))
    (hB : ∀ P b j raw q fr fin y, j < blocks →
      PathF (fun j r b q => decFrameOC V j r b q) posOC b segs H j raw q fr fin y.1 → InvJ j P y →
      Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P
        (prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr y.1))) :
    PosN (forestJ R Ks L st hinj hst) S H rep 56 P0
      ((vOCJsT au domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).runLog H).2 :=
  hposN_JTG S H rep au domain key hdr Vi p cx0 V (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) (decOutOC V)
    J nB d0 tags cfg F o0 segs InvN InvS InvJ hInvSM hInvM hSkip P0 hNew hHdr hIn
    (fun P raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep
      (jDecInOC_keysQ _ _ _ _ _ _ _ _ (fun i k r => groupReadOC_keysQ V.maskTag (gIn V) i k r) _ raw b q))⟩)
    (fun P j raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep (decFrameOC_keysQ V j raw b q))⟩)
    (fun P raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep (decOutOC_keysQ V raw b q))⟩) hB

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `PosJ`'s (a link query's one-entry log meets `PosN 1`; failure
fixture: it does not meet `PosN 0`, so the counted positions are load-bearing). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := PosJ.nonVacuitySpec.Fixture
  premises x := PosJ.nonVacuitySpec.premises x
  honestAccepts x := PosJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := PosJ.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepSPos
