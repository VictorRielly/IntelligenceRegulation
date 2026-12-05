/-
D102 step 7, lane J7 closure, session 19, item 1 (the acceptance transfer; needed under every option of the session 18
finding, coordination 2026-12-05T07:30:17Z): **the installed receipt verifier's acceptance implies the adapted
record's acceptance.**

`WireVerify.verifyReceipt H V frames = some ()` (J's real verifier, `RunPub.verifyReceipt_pub`) implies
`Accepts` at the SigAd-adapted record: entry `adaptE V.entry`, run steps `adaptR (runStepsPub H V) (jDecInI H V Ic)`
(the SHAPED IN-C decoder), block steps `jBlockSteps H V.blocksAt` (the same definition at the adapted `Sig`), stage
steps `adaptI (stageStepsPub H V)`, block tower `wireBlockTowerPub H V` (unchanged), J's tower `adaptJT
shield3bOutJointGeo (wireJointTowerPub H V)` (on the attachment's bytes). Only this direction is needed for an upper
bound on the probability of acceptance.

* `adaptB` (block steps retyped, every field the same), `adaptB_jBlockSteps` (`rfl`);
* `blockRunAd` (one accepted block stage carries over field for field);
* `accept_pre` (an accepted run with the non-legacy stack passed the statement pre-pass: the one fact
  `JRunTrace.accept_trace` drops and `RunReplay.trace_accept` needs);
* **`accept_adapt`** (generic: under `hdIn`, the shaped decoder forgets to the installed one, and `hjo`, every
  attachment the installed `decodeOut` returns decodes from its own bytes, installed acceptance implies adapted
  acceptance), proved by `accept_trace` at the installed record, the trace rebuilt at the adapted one, and
  `trace_accept`;
* **`verifyReceipt_adapt`** (the instance: both premises discharged by `SigAd.jDecInI_map` and
  `SigAd.decodeOut_joint`; no premise left).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `accept_pre`'s premise is met and its conclusion is not trivial: at the
one-block fixture `fxR` whose statement load REFUSES block `0` (`load 0 = none`), the pre-pass over one block refuses
(`fxPre_none`), so a non-legacy run of that record is never accepted (`fx_not_accept`), while over zero blocks it
passes (`fxPre_zero`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SigAd
import ZK60Formal.Lib.SegmentRun.JHonest.RunReplay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AccT

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockSrc SiteJ JointGeo decodeJoint)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JHonest.RunReplay (statementPreHeader trace_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub
  verifyReceipt_pub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptE adaptR adaptI adaptJT adaptJT_verify jDecInI gIn
  jDecInI_map decodeOut_joint)

/-! ## The statement pre-pass of an accepted run -/

/-- **An accepted run with the non-legacy stack passed the statement pre-pass** (the loop `accept` runs before the
transcript; `accept_trace` drops it). -/
theorem accept_pre {S : Sig} (E : Entry S) (R : RunSteps S) (B : BlockSteps S) (I : StageSteps S)
    (BT : ZK60.B6b.BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : ZK60.B6b.TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) (l : ℕ) (segs : List S.Bytes)
    (h : Accepts E R B I BT JT l segs) (hs : E.legacyStack = false) :
    statementPreHeader R l = some PUnit.unit := by
  unfold Accepts accept at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, jGuard_some] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  simp only [hs, Bool.not_false, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, _⟩ := h
  cases u
  unfold statementPreHeader
  simp only [Option.bind_eq_bind]
  rw [hu]
  rfl

/-! ## The adapter for block steps, and one block stage -/

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **The block steps, retyped** (every field the installed one; no block field mentions the IN-C segment or J's
proof). -/
def adaptB (B : BlockSteps (Layout PB)) : BlockSteps (SigJ PB Vi p) where
  revision2 := B.revision2
  pre := B.pre
  aRoot := B.aRoot
  hRoot := B.hRoot
  absorbA := B.absorbA
  absorbM := B.absorbM
  challenges := B.challenges
  absorbH := B.absorbH
  slots := B.slots
  maskVerify := B.maskVerify
  finishClaims := B.finishClaims
  towerDecode := B.towerDecode
  sourceClaims := B.sourceClaims

/-- At J's installed block parameters the retyped block steps ARE `jBlockSteps` at the adapted `Sig`. -/
theorem adaptB_jBlockSteps {FP : Type} (H : HIn → Dig) (J : ℕ → ZK60.J.Blk.JParams BlockSrc FP) :
    adaptB (PB := PB) (Vi := Vi) (p := p)
        (jBlockSteps (Bytes := List UInt8) (InSeg := StageSeg) (OutSeg := StageSeg) (Blk := PB)
          (WideClaims := List SiteJ) (JointProof := OutWire.DecodedOutAttachment) H J)
      = jBlockSteps (Bytes := List UInt8) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := PB)
          (WideClaims := List SiteJ) (JointProof := List UInt8) H J := rfl

/-- **One accepted block stage carries over** to the adapted records, field for field. -/
def blockRunAd {R : RunSteps (Layout PB)} {B : BlockSteps (Layout PB)}
    {BT : ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (BlockSrc × List Fp2 × List Fp2)
      (List UInt8)}
    (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    {segs : List (List UInt8)} {binding : Dig} {k : ℕ} {tr tr' : Tr} {c c' : Census}
    (q : BlockRun R B BT segs binding k tr c tr' c') :
    BlockRun (adaptR R dIn) (adaptB (Vi := Vi) (p := p) B) BT segs binding k tr c tr' c' where
  blk := q.blk
  raw := q.raw
  fr := q.fr
  fin := q.fin
  tA := q.tA
  tC := q.tC
  ch := q.ch
  tH := q.tH
  tS := q.tS
  recs := q.recs
  acc := q.acc
  tM := q.tM
  proof := q.proof
  sc := q.sc
  hload := q.hload
  hstage := q.hstage
  hlay := q.hlay
  hraw := q.hraw
  hdec := q.hdec
  hrev := q.hrev
  hpre := q.hpre
  hA := q.hA
  hch := q.hch
  hH := q.hH
  hslots := q.hslots
  hpush := q.hpush
  hmask := q.hmask
  htd := q.htd
  hsc := q.hsc
  htower := q.htower
  hleft := q.hleft
  htrail := q.htrail

/-! ## The transfer -/

/-- **Installed acceptance implies adapted acceptance** (generic in the records): `hdIn` (the shaped IN-C decoder
forgets to the installed one) and `hjo` (every attachment the installed `decodeOut` returns decodes from its own
bytes at `Jg`). -/
theorem accept_adapt (E : Entry (Layout PB)) (R : RunSteps (Layout PB)) (B : BlockSteps (Layout PB))
    (I : StageSteps (Layout PB))
    (BT : ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (BlockSrc × List Fp2 × List Fp2)
      (List UInt8))
    (JT : ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (List SiteJ) OutWire.DecodedOutAttachment)
    (Jg : JointGeo) (l : ℕ) (segs : List (List UInt8))
    (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdIn : ∀ bytes b s, (dIn bytes b s).map (fun x => (x.1.1, x.2)) = R.decodeIn bytes b s)
    (hjo : ∀ bytes b s seg att e, R.decodeOut bytes b s = some (seg, att, e) →
      decodeJoint Jg att.bytes = some (att.first, att.tail))
    (h : Accepts E R B I BT JT l segs) :
    Accepts (adaptE E) (adaptR R dIn) (adaptB B) (adaptI I) BT (adaptJT Jg JT) l segs := by
  have hpre : (adaptE (Vi := Vi) (p := p) E).legacyStack = false →
      statementPreHeader (adaptR R dIn) l = some PUnit.unit :=
    fun hs => accept_pre E R B I BT JT l segs h hs
  obtain ⟨T⟩ := accept_trace E R B I BT JT l segs h
  have hx := hdIn T.raw0 (R.state T.tr0) (R.pos T.tr0)
  rw [T.hdecIn] at hx
  obtain ⟨⟨s', r', e'⟩, hx, hxe⟩ := Option.map_eq_some_iff.mp hx
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hs1, rfl, rfl⟩ := hxe
  have hJ' := adaptJT_verify Jg JT T.root T.wc T.proof T.tr2 (hjo _ _ _ _ _ _ T.hdecOut)
  refine trace_accept
    { tr0 := T.tr0, raw0 := T.raw0, inSeg := s', root := T.root, end0 := T.end0, tr1 := T.tr1,
      inRecs := T.inRecs, pending := T.pending, c0 := T.c0, st := T.st,
      blk := fun k hk => blockRunAd dIn (T.blk k hk), rawO := T.rawO, outSeg := T.outSeg,
      proof := T.proof.bytes, endO := T.endO, tr2 := T.tr2, outRecs := T.outRecs, ic := T.ic, cO := T.cO,
      c := T.c, wc := T.wc, trF := T.trF, hentry := T.hentry, htr0 := T.htr0, hl := T.hl, hsegs := T.hsegs,
      hb0 := T.hb0, hraw0 := T.hraw0, hdecIn := hx, htowerOk := T.htowerOk, hkeyed := T.hkeyed,
      hinC := ?_, hpending := T.hpending, hpushIn := T.hpushIn, htrail0 := T.htrail0, hst0 := T.hst0,
      hwire := T.hwire, hrawO := T.hrawO, hdecOut := ?_, hbL := T.hbL, houtC := T.houtC, hic := T.hic,
      hpushOut := T.hpushOut, hfin := T.hfin, heval := T.heval, hJ := ?_, htrailF := T.htrailF } hpre
  · show I.inC s'.1 (R.bindRoot (R.state T.tr0) T.root T.tr0) = some (T.tr1, T.inRecs, T.pending, none)
    rw [hs1]
    exact T.hinC
  · show (R.decodeOut T.rawO (R.state T.tr0) (R.pos (T.st blocks).1)).map _ = _
    rw [T.hdecOut]
    rfl
  · rw [hJ']
    exact T.hJ

/-- **J's real receipt verifier accepting implies the adapted record accepting** (no premise beyond the IN-C
contract `Ic` naming the shape). -/
theorem verifyReceipt_adapt {L : ℕ} (H : HIn → Dig) (V : PublicInstance PB)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (frames : List (List UInt8))
    (h : verifyReceipt H V frames = some ()) :
    Accepts (adaptE V.entry) (adaptR (runStepsPub H V) (jDecInI H V Ic))
      (jBlockSteps (Bytes := List UInt8) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := PB)
        (WideClaims := List SiteJ) (JointProof := List UInt8) H V.blocksAt)
      (adaptI (stageStepsPub H V)) (wireBlockTowerPub H V)
      (adaptJT OutWire.shield3bOutJointGeo (wireJointTowerPub H V)) blocks frames := by
  rw [verifyReceipt_pub] at h
  rw [← adaptB_jBlockSteps]
  exact accept_adapt _ _ _ _ _ _ _ _ _ _ (jDecInI_map H V Ic)
    (fun bytes b s seg att e hd => decodeOut_joint H V bytes b s seg att e hd) h

/-! ## Non-vacuity -/

section NonVac

/-- A fixture `Sig`: every type `Unit` or `Bool`. -/
abbrev fxS : Sig where
  TS := Unit
  Dig := Unit
  Bytes := Unit
  InSeg := Unit
  OutSeg := Unit
  Frame := Unit
  Blk := Unit
  SeqClaim := Unit
  Chal := Unit
  Acc := Unit
  TowerProof := Unit
  SrcClaims := Unit
  WideClaims := Unit
  JointProof := Unit
  CS := Unit

/-- A run record whose statement load REFUSES every block. -/
def fxR : RunSteps fxS where
  state _ := ()
  pos _ := ()
  load _ := none
  passed _ := false
  stageOk _ _ := true
  boundary0 := true
  boundaryL := true
  decodeIn _ _ _ := none
  towerOk := true
  wireOk := true
  keyed _ := true
  bindRoot _ _ t := t
  layoutOk _ := true
  decodeFrame _ _ _ _ := none
  absorbStage _ t := t
  decodeOut _ _ _ := none
  evalClaims _ := none

/-- The pre-pass over ONE block of `fxR` refuses. -/
theorem fxPre_none : statementPreHeader fxR 1 = none := rfl

/-- The pre-pass over zero blocks passes. -/
theorem fxPre_zero : statementPreHeader fxR 0 = some PUnit.unit := rfl

/-- **A non-legacy run of `fxR` over one block is never accepted** (`accept_pre` at the fixture). -/
theorem fx_not_accept (E : Entry fxS) (B : BlockSteps fxS) (I : StageSteps fxS)
    (BT : ZK60.B6b.BlockTowerIface fxS.TS fxS.CS fxS.Dig fxS.SrcClaims fxS.TowerProof)
    (JT : ZK60.B6b.TowerIface fxS.TS fxS.CS fxS.Dig fxS.WideClaims fxS.JointProof) (segs : List fxS.Bytes)
    (hs : E.legacyStack = false) : ¬ Accepts E fxR B I BT JT 1 segs := fun h => by
  have := accept_pre E fxR B I BT JT 1 segs h hs
  rw [fxPre_none] at this
  cases this

/-- The component's non-vacuity (gate convention): the pre-pass fixture refuses one block and passes zero blocks, so
`accept_pre`'s conclusion separates records. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := statementPreHeader fxR 0 = some PUnit.unit ∧ statementPreHeader fxR 1 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fxPre_zero, fxPre_none⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.AccT
