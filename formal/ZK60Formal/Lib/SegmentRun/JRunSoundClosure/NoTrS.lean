/-
Profile J v2 (D109), the reduction lane, NoTraceC part 3 (at S's replay): **`hPre_no_trace` at the final instance's
replay `PreOC := SBX.PreOCS Lq cfg (KcS.kcS Lq cfg Xs Rp Bp)` from its components' facts**.

* `kcS_trpN` (the continuation `KcS.kcS` keeps every frame from a header transcript meeting `NoTrG.TrOK`, through
  `NoTrK.kcTailOC_trpN`);
* **`PreOCS_trpN`** (the whole replay at every `(statement, frames)`, through `NoTrK.inPreD_trpN`);
* **`noTrace_PreOCS`**: `CenFirstASG.hFirstJ_ASG`'s `hPre_no_trace` at `PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp)`.

The named inputs (none carries a conclusion; each is a fact of a component's queries, of its output transcript, or of
an operation list):
* `hs`, `hL` (the run domain decodes as no link and fits; public, as in `KcS.kcS_hPreM`), `hkey` (the run key is not
  the joint key `kJ`);
* `hhdr` (the header's operations meet `NoTrG.OpOK`: they fit `Lq`, no absorb label ends a bind segment), `hin` (so do
  `bind_root`'s and IN-C's operations on every decoded segment);
* `hdec` (S's IN-C decoder `FarDepSJ.decOS` keeps every frame: its queries are `NoTrG.NoSq`, e.g. none is `47` bytes);
* `hX` (`NoTrK.NTX` of the hashing steps `Xs s` at the invariant `TrOK kJ`, every statement).

No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `NoTrK`'s fixture (a fresh transcript and a squeeze meet the triple from
the empty log) and its failure control (`NoTrG.fx_ntq_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrK
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS kcProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrK
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 noCollB traceBindAbs traceFirstFromSq)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (kJ : Dig)

/-- **The continuation `kcS` keeps every frame** from a header transcript meeting `TrOK`. -/
theorem kcS_trpN (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hX : ∀ s, NTX kJ (TrOK kJ) (Xs s)) (F : Lg Lq → Prop) (hF : AppM F) (b : ClsStmt Hdr × JFrames) (t0 : Tr)
    (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig) (x : Tr × List Op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t0) (kcS Lq cfg Xs Rp Bp b t0 d x) (fun lg _ => F lg) := by
  unfold kcS
  refine trpN_bind (kcTailOC_trpN (Rp b.1) (Bp b.1) (hX b.1) (fun lg l' t h => trOK_mono h l') F hF b.2 t0 d)
    fun o => trpN_ret _ (fun _ h => h)

/-- **THE WHOLE REPLAY `PreOCS (kcS ..)` KEEPS EVERY FRAME**, its queries meeting `NTq`. -/
theorem PreOCS_trpN (hL64 : Lq < 2 ^ 64) (h47 : 47 ≤ Lq)
    (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hkey : ∀ k, cfg.key = some k → k ≠ kJ)
    (hhdr : ∀ s : ClsStmt Hdr, ∀ op ∈ clsHdrOf cfg.hw s, OpOK Lq op)
    (hin : ∀ (sd r : Dig) (seg : JInSeg (viDS cfg) (pDS cfg)),
      ∀ op ∈ jBindOps sd r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 seg, OpOK Lq op)
    (hdec : ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg _ => F lg))
    (hX : ∀ s, NTX kJ (TrOK kJ) (Xs s)) (b : ClsStmt Hdr × JFrames) :
    TrpN kJ (fun _ => True) (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) b) (fun _ _ => True) := by
  unfold PreOCS
  refine inPreD_trpN hL64 h47 (fun _ => True) (fun _ _ h => h) cfg.domain cfg.key hs hL hkey _ (hhdr b.1) _ _ _ _
    (fun sd r seg => hin _ r seg) posOC (fun F' hF' t ht => posOC_trp h47 hF' t ht) (decOS Lq cfg b.1)
    (hdec b.1) b.2 none _ ?_
  intro t0 d x
  refine trpN_bind (trpN_mono (kcS_trpN Lq cfg kJ Xs Rp Bp hX (fun _ => True) (fun _ _ h => h) b t0 d x)
    (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)) fun z => trpN_ret _ (fun _ h => h)

/-- **`hPre_no_trace` AT THE FINAL INSTANCE'S REPLAY** (`CenFirstASG.hFirstJ_ASG`'s exact premise at
`PreOC := PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp)`). -/
theorem noTrace_PreOCS (hL64 : Lq < 2 ^ 64) (h47 : 47 ≤ Lq) (hLJ : (startMsg (ascii jointOpening)).length ≤ Lq)
    (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hkey : ∀ k, cfg.key = some k → k ≠ kJ)
    (hhdr : ∀ s : ClsStmt Hdr, ∀ op ∈ clsHdrOf cfg.hw s, OpOK Lq op)
    (hin : ∀ (sd r : Dig) (seg : JInSeg (viDS cfg) (pDS cfg)),
      ∀ op ∈ jBindOps sd r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 seg, OpOK Lq op)
    (hdec : ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg _ => F lg))
    (hX : ∀ s, NTX kJ (TrOK kJ) (Xs s)) :
    ∀ o G t (ht : t < ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.length) (P : List (QB Lq × Dig)),
      noCollB (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t) = true →
      ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 ∉
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := Lq) kJ hLJ) (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 = none ∧
      traceFirstFromSq kJ (forestJ1 (L := Lq) kJ hLJ)
        (P ++ ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2.take t)
        ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) o).runLog G).2[t].1 = none :=
  noTrace_inPreD hLJ (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp))
    (fun o => PreOCS_trpN Lq cfg kJ hL64 h47 Xs Rp Bp hs hL hkey hhdr hin hdec hX o)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: `NoTrK`'s fixture meets `NTAfter` from the empty log at every oracle; control: the squeeze shape from a
state that is the answer of no logged query fails `NTq`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := True
  honestAccepts kJ := (∀ G : QB 64 → Dig, NTAfter kJ [] (fxNS.runLog G).2) ∧ ¬ NTq kJ [] fxSqN

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, trivial, fun G => (fx_trp zeroDig G [] trivial).1, fx_ntq_fail zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrS
