/-
Profile J v2 (D109), D105's own-query route (3), step (c), OUT-C's opening part (C), piece 1 (`OpnOLg`): **the single
pass's log is OUT-C's stage prover's log** (generic), and **at S the window prover's log is the OUT-C stage prover's**.

* **`vSingOCT_log_sOutRep`**: once segment `0` decodes, the recording single pass `VSingT.vSingOCT` (IN-C, the `nb`
  blocks at `blkOCT`, OUT-C's decode at `decOC`) and OUT-C's stage prover `OutTwS.sOutRep` at the same prefix, the
  projected blocks `prjB blkOCT` and the same OUT-C decoder ask the same queries: the common prefix
  (`SBX.inPreD_split`), the loops (`RungLogJ.spLoopT_log`), and OUT-C's decode at the loop's transcript
  (`VSingTR.spLoopT_fst`, `VSingF.spLoopF_run`);
* **`logO_eqS`**: at S with the OUT-C decoder `decOutS`, once segment `0` decodes at the prover's statement, the window
  prover `(SWInCS.ApSS …).bind (ret ∘ f)` and OUT-C's stage prover at the prover's statement
  `(aProj s0 A).bind (atStmt fun s => OutTwS.sOutRepS … s s d0 pO)` (the replay of `BndOutS.bndOutS`) have the SAME
  log, so the kinds' doomed / alive facts at the replay's log are facts at the window prover's log (no cut argument).
  The block computation is statement-free (`OutTwS.blkS` at the fixed `sJ0` and at the prover's statement agree by
  `rfl`).

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an `OC` with one query has a one-entry
log (`fxOne_log`), so log equality is not trivial; failure control: it differs from the empty computation's log.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndOutS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOLg

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spLoopF spLoopF_run outOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT spLoopT outOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (prjB spLoopT_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (spLoopT_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD inPreD_split inPre_eqD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.ProtocolClassify (RtData RtPart)

section Gen

variable {L : ℕ} {Bytes InSeg O : Type}

/-- **THE SINGLE PASS ASKS OUT-C'S STAGE PROVER'S QUERIES**: once segment `0` decodes, `vSingOCT` and `sOutRep` at the
same prefix, the projected block computation and the same OUT-C decoder have the same log. -/
theorem vSingOCT_log_sOutRep (domain : List UInt8) (key : Option Dig) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart)
    (segs : List Bytes) (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOC segs).runLog G).2
      = ((sOutRep domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb (prjB blkOCT) segs).runLog
        G).2 := by
  obtain ⟨C, x, -, hsp⟩ := inPreD_split key domain hs hL h99 hdr inOps inLen stmtD0 st0 posC decInC segs G raw0 h0 d hd
  unfold vSingOCT sOutRep
  rw [inPre_eqD, (hsp _ _ _).1, (hsp _ _ _).1]
  congr 1
  rw [OC.runLog_bind, OC.runLog_bind, spLoopT_log]
  congr 1
  have h1 : ((spLoopT decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOCT bdig0 o0
      segs x nb).run G).1.1
      = (jcLoopOC decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) (prjB blkOCT) segs x
        nb).run G := by
    rw [spLoopT_fst, spLoopF_run]
  rw [← h1]
  generalize (spLoopT decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOCT bdig0 o0
    segs x nb).run G = y
  unfold outOCT outOCF outOC
  rcases segs[nb + 1]? with _ | raw
  · rw [runLog_bindRet, runLog_bindRet]
    rfl
  · rw [runLog_bindRet, runLog_bindRet, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
    dsimp only
    generalize (decOC raw (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC y.1.1.1).run G)).run G = od
    rcases od with _ | o <;> rfl

end Gen

/-! ## At S: the window prover asks OUT-C's stage prover's queries -/

section AtS

open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.B6b.TowerExec (BlockSrc)

variable {Hdr PB Θ : Type} (Lq : ℕ) (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **AT S, THE WINDOW PROVER ASKS OUT-C'S STAGE PROVER'S QUERIES**: with the OUT-C decoder `decOutS`, once segment
`0` decodes at the prover's statement, the window prover `(ApSS …).bind (ret ∘ f)` and OUT-C's stage prover at the
prover's statement (`sOutRepS … s s`, `BndOutS.bndOutS`'s replay) have the same log. -/
theorem logO_eqS (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (h99 : 99 ≤ Lq) (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
    (A : AdvS Hdr Lq) (pO : RtPart) {β' : Type} (f : OutS → β') (G : QB Lq → Dig) (raw0 : List UInt8)
    (h0 : ((aProj s0 A).run G).2[0]? = some raw0)
    (d : JInSeg (ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ.viDS cfg)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ.pDS cfg) × Dig × Dig)
    (hd : (decOS Lq cfg ((aProj s0 A).run G).1 raw0
      (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw ((aProj s0 A).run G).1)))
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (clsHdrOf cfg.hw ((aProj s0 A).run G).1))).run G)).run G = some d) :
    (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind fun a => OC.ret (f a)).runLog G).2
      = (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 pO)).runLog G).2 := by
  rw [runLog_bindRet]
  show (((aProj s0 A).bind (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0)).runLog G).2 = _
  rw [OC.runLog_bind, OC.runLog_bind]
  congr 1
  exact vSingOCT_log_sOutRep cfg.domain cfg.key hs hL h99 _ _ _ _ _ _ _ _ _ _ o0 _ _ _ pO _ G raw0 h0 d hd

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **A one-query computation's log has one entry.** -/
theorem fxOne_log : ((OC.ask (0 : ℕ) (fun _ : ℕ => (OC.ret () : OC ℕ ℕ Unit))).runLog (fun n => n + 1)).2 = [(0, 1)] :=
  rfl

/-- **Failure control**: it is not the empty computation's log. -/
theorem fxOne_ne : ((OC.ask (0 : ℕ) (fun _ : ℕ => (OC.ret () : OC ℕ ℕ Unit))).runLog (fun n => n + 1)).2
    ≠ ((OC.ret () : OC ℕ ℕ Unit).runLog (fun n => n + 1)).2 := by
  rw [fxOne_log]
  exact List.cons_ne_nil _ _

/-- Premises (failure control): a one-query log differs from the empty one, so the log identity is not trivially true;
honest: the one-query computation's log is its query with the answer. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((OC.ask (0 : ℕ) (fun _ : ℕ => (OC.ret () : OC ℕ ℕ Unit))).runLog (fun n => n + 1)).2
    ≠ ((OC.ret () : OC ℕ ℕ Unit).runLog (fun n => n + 1)).2
  honestAccepts _ := ((OC.ask (0 : ℕ) (fun _ : ℕ => (OC.ret () : OC ℕ ℕ Unit))).runLog (fun n => n + 1)).2 = [(0, 1)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), fxOne_ne, fxOne_log⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOLg
