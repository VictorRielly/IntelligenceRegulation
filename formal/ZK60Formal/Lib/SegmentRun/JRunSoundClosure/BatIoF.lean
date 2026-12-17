/-
D108, the S bundle's window system (the J7 instance lane), coordinator ruling M2 (type-level check): **`BatIo.hwIO_BJ`
discharges the IO window premise `hw` of `SWIoE.hcIO_SE2F`** (the IO field at the FINAL window prover `ApSE2`, whose
log extends the block provers').

* **`hw_SE2F`**: the premise `hw` of `hcIO_SE2F`, copied verbatim, at the window system `Wd := HdisJ.wdB gS (BatWB.gBJS
  … (BatIo.wIOS … sx) gT) hi`, the schedule `sx k := SWIoS.ioSqS … k`, the window prover `Ap := ApSE2 …`, the output
  map `fk k := fOutT o0 k`, the skeletons `sk k := fun _ => sqSk (sx k)` and the bound `εmax k := scEps 1`; proved by
  `hwIO_BJ` at those objects (the elaborator checks the two types are the same).

No new premise beyond `hwIO_BJ`'s (`hc`, the IO root's start message); no premise carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatIo`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatIo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatIoF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWB (gBJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatIo (wIOS hwIO_BJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoS (ioSqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (sJ : ClsStmt Hdr)
  (Lq : ℕ) (h64 : 64 ≤ Lq)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
  (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  {ι : Type} (c : ι)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (Alk : Fin blocks → List (QB Lq × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : Fin blocks → TbIxU1 → Tup K)
  (mlk : Fin blocks → List (QB Lq × Dig) → TbIxU1 → K)
  (F4 : (k : Fin blocks) → Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
    (Fin ((slotShape (jpS cfg sJ k.1).P j).1 + (slotShape (jpS cfg sJ k.1).P j).2.1) → K) → K)
  (DS : (k : Fin blocks) → ℕ → DefSched K Lq (jpS cfg sJ k.1).P)
  (gT : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig OutS)
  (gS : JStW4 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig OutS) (hi : ℕ → ℕ)
  (st : ι → QB Lq)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ιr : Type} [Fintype μ] [DecidableEq μ] [Fintype ιr] (RD : JcRD Lq kr μ ιr)
  (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- The final window prover. -/
local notation "ApF" => ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A

/-- S's IO schedule at block `k`. -/
local notation "sxS" => fun k : Fin blocks => ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2

/-- **`hcIO_SE2F`'s `hw` FROM `hwIO_BJ`** (module header): the premise's type copied verbatim, at S's window system. -/
theorem hw_SE2F (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩)) :
    ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW
      hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
        + 1) (eI k) st cfg.domain hL 1
      (fun _ => sqAt U (ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2) ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (fOutT o0 k.1 a))))
      ((fun k : Fin blocks => fun _ : ℕ => sqSk ((sxS) k)) k) ((fun _ : Fin blocks => scEps 1) k)
      (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c (fun k => fOutT o0 k.1) ApF hs hL Alk
        T mlk F4 DS (wIOS cfg sJ Lq U Rw Ks hk' off o Wf hW hW64 Zh sH eI c (fun k => fOutT o0 k.1) ApF (sxS)) gT) hi)
      (fOutT o0 k.1) (.inr (k, .io)) :=
  hwIO_BJ cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c (fun k => fOutT o0 k.1) ApF hs hL Alk T mlk F4
    DS gT (sxS) gS hi st hc

end AtS

/-! ## Non-vacuity -/

/-- `BatIo`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatIo.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatIo.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatIoF
