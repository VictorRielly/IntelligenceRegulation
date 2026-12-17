/-
Profile J v2 (D109), lane J7 instance, item 6 (the replay listings at S's pass), part 2: **`hposN` of the recording
pass with the run-root invariant, at S's leaf rule's IN-C contract**.

* **`jcInC_countL`**, **`jcIn_fullL`**: `InCnt.jcInC_count` and `VInJ.jcIn_full` at the leaf rule's IN-C contract
  `RtIncLJ.RtIncL lr` (S: `lr := lrV2`, `FinalCSJ`'s `Ics`): IN-C's operation count on every decoded segment, so the
  capped IN-C replay is the plain one (the proofs read only `hgt`, `hgeomL`, `hpre`, `hpsq`, `hgA`, `hgH`, which
  `RtIncL` carries with `RtInc`'s types);
* **`hposN_JRTG`**: `InvR.hposN_JR` at the recording pass `VSingT.vOCJsTG au … decIn decF decOut …` (any
  authenticator and decoders, `RepSPos.hposN_JTG`) and the contract `RtIncL lr`: `hNew`, `hHdr`, `hIn` and the
  monotonicity / skip premises discharged at the run root's invariant `InvR.AtP`. Left as named premises (none
  carrying a conclusion): the run root's listing `hc`, `hcst`, `hlH`, `hlIn`; the decoders' `PosN 0` facts `hI`,
  `hF`, `hO`; each block on its guarded path `hB`.

No bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `InvR`'s (a transcript at counter `1` fails the invariant at the empty
prefix; the counter clause is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSPos
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InvR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InCnt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.Exec.Link (sqN sqN_append sqN_stpsOps stpsOps opsStps mStps pcsStps)
open ZK60.J
open ZK60.J.Run
open ZK60.ProtocolClassify (RtPart RtData rtPartStps rtPartStps_length rtSqs rtSqs_sum rtSqs_append
  rtSqs_opsStps rtSqs_mStps rtSqs_pcsStps rt_stagePre)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InCnt (jcPartSq)

/-! ## 1. IN-C's count at the leaf rule's contract -/

section Cnt

theorem jcInC_countL (lr : LeafRule) (Vi : IncV) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (p : RtPart) (Gs : StageGeom)
    (I : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (seg : JInSeg Vi p) :
    (stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))).length = (jIncPart p).len
      ∧ sqN (stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))) = (jIncPart p).sq := by
  have hsh := seg.2
  obtain ⟨hl, hq, -⟩ := rt_stagePre Lq hL20 (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
    (jIncFrameOps Vi) hsh.1 (I.hgt ()) (fun j hj => (I.hgeomL () cx0 j hj).2) (jIncFrameOps_fit Vi Lq hL20)
  have hp1 : 12 + incHeadDraws Vi.pub + ZK60.Exec.Link.shapeLen (Vi.bp cx0) 0 (Vi.bp cx0).geom.slots = p.pre :=
    I.hpre () cx0
  have hp2 : incHeadDraws Vi.pub + ZK60.Exec.Link.shapeSq (Vi.bp cx0) 0 (Vi.bp cx0).geom.slots = p.preSq :=
    I.hpsq () cx0
  have hlen : (jIncData Vi cx0 seg.1).pre.length = (jIncPart p).pre := by
    show (jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.1.core.slots)).length = p.pre - 3
    rw [hl]
    simp only [jIncFrameOps, List.length_cons, List.length_nil]
    omega
  have hsq : sqN (jIncData Vi cx0 seg.1).pre = (jIncPart p).preSq := by
    show sqN (jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.1.core.slots)) = p.preSq
    rw [hq, jIncFrameOps_sq]
    omega
  refine ⟨rtPartStps_length _ _ hlen (hsh.1.2.2.2.2.2.2.2.1.trans (I.hgA ()))
    (hsh.1.2.2.2.2.2.2.2.2.1.trans (I.hgH ())) hsh.2, ?_⟩
  rw [jcPartSq, hsq]
  rfl

end Cnt

section Cap

open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkFull (jcOpsN_full)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)

variable {L : ℕ}

/-- **THE IN-C CAP NEVER CUTS, AT THE LEAF RULE'S CONTRACT** (the twin of `VInJ.jcIn_full` at `RtIncL lr`). -/
theorem jcIn_fullL (lr : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (I : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (seg : JInSeg Vi p) (t : Tr) (a r : Dig) :
    jcOpsN (L := L) (2 + (jIncPart p).len) t (jBindOps a r ++ inOpsJ Vi p cx0 seg)
      = jOpsOC t (jBindOps a r ++ inOpsJ Vi p cx0 seg) := by
  refine jcOpsN_full _ t _ ?_
  have hc := (jcInC_countL lr Vi Lq hL20 p Gs I cx0 seg).1
  unfold inOpsJ
  rw [List.length_append, hc]
  simp only [jBindOps, List.length_cons, List.length_nil]
  omega

end Cap

/-! ## 2. `hposN` with the run-root invariant -/

section Pos

open ZK60 ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg NIt)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP atP_mono trp_imp trp_opsP trp_newP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSPos (hposN_JTG)

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {PB FPj : Type}

/-- **`hposN` OF THE RECORDING PASS WITH THE RUN-ROOT INVARIANT, AT ANY AUTHENTICATOR, DECODERS AND LEAF RULE** (the twin
of `InvR.hposN_JR`): `InvN := AtP … []`, `InvS := AtP … hdr`, `InvJ j P y := AtP … y.1 y.2`; IN-C's cap by
`jcIn_fullL` at the leaf rule's contract `RtIncL lr`. Left: the run root's listing (`hc`, `hcst`, `hlH`, `hlIn`), the
decoders' `PosN 0` facts and `hB`. -/
theorem hposN_JRTG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (lr : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Ic : RtIncL lr Lq (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (cR : ι) (hdsR : List (ItF R Ks L)) (hc : (cR, hdsR) ∈ rep) (hL : (startMsg domain).length ≤ L)
    (hcst : st cR = (key, ⟨startMsg domain, hL⟩))
    (hlH : (opItems 0 hdr).map (NIt.std key) <+: (hdsR.flatMap S.items).map (fun x => x.1.1))
    (hlIn : ∀ P t0 raw0 p0 (d : JInSeg Vi p × Dig × Dig), segs[0]? = some raw0 → (posOC t0).run H = p0 →
      (decIn raw0 (Tr.state t0) p0).run H = some d → AtP st hinj hst S H rep cR hdsR key P t0 hdr →
      (opItems 0 (hdr ++ (jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1))).map (NIt.std key)
        <+: (hdsR.flatMap S.items).map (fun x => x.1.1))
    (hI : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decIn raw b q).runLog H).2)
    (hF : ∀ P j raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decF j raw b q).runLog H).2)
    (hO : ∀ P raw b q, PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((decOut raw b q).runLog H).2)
    (P0 : List (QB L × Dig))
    (hB : ∀ P b j raw q fr fin (y : Tr × List Op), j < blocks →
      PathF decF posOC b segs H j raw q fr fin y.1 →
      AtP st hinj hst S H rep cR hdsR key P y.1 y.2 →
      Trp (forestJ R Ks L st hinj hst) S H rep 0
        (fun P' z => AtP st hinj hst S H rep cR hdsR key P' z.2 (y.2 ++ z.1)) P
        (prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr y.1))) :
    PosN (forestJ R Ks L st hinj hst) S H rep 56 P0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).runLog H).2 :=
  hposN_JTG S H rep au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs
    (fun P t => AtP st hinj hst S H rep cR hdsR key P t [])
    (fun P t => AtP st hinj hst S H rep cR hdsR key P t hdr)
    (fun _ P y => AtP st hinj hst S H rep cR hdsR key P y.1 y.2)
    (fun P P' t h => atP_mono S H rep cR hdsR key P P' t hdr h)
    (fun _ P P' y h => atP_mono S H rep cR hdsR key P P' y.1 y.2 h)
    (fun _ _ _ _ h => h) P0
    (trp_newP S H rep cR hdsR hc domain key hL hcst P0)
    (fun P tn h => trp_opsP S H rep cR hdsR key P tn [] hdr h (by rw [List.nil_append]; exact hlH))
    (fun P t0 raw0 p0 d hr hp hd h => by
      rw [jcIn_fullL lr Lq hL20 Vi p (gIn V) Ic cx0 d.1 t0 (V.stmtDigest (Tr.state t0)) d.2.1]
      refine trp_imp S H rep 0 (fun P' t1 h1 => ?_)
        (trp_opsP S H rep cR hdsR key P t0 hdr _ h (hlIn P t0 raw0 p0 d hr hp hd h))
      rw [← List.append_assoc] at h1
      exact h1)
    hI hF hO hB

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `InvR`'s (a transcript at counter `1` fails the invariant at the
empty prefix). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.InvR.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.InvR.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.InvR.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.InvR.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv
