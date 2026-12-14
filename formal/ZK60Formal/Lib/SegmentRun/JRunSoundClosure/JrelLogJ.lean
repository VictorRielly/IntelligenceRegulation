/-
Profile J (`w16b6j-dev-v1`): **J's relation read from the prover's log** (the `hJrel` bridge of
`AdaptDataJR.JAdaptDeployedDataR`).

* `xLog`: the census table `X` computed from the prover's log `log`, its output `o` and `G` (the replay `PreOC o` is
  re-run at `G` after the log); `xJ_bind_eq_xLog`: at the prover's own run, `CenFirstA.xJ … (A.bind PreOC) G` is
  `xLog … (A.runLog G).2 (A.run G) G`.
* `JrelJ`: `RelInst.JRelD` at the statement and frames `o` with `X` read from `log`; every other input (`U`, `ev`,
  `bi`, `InSat`, `OutSat`, `π`, `ix`) is a parameter, fixed before the prover.
* **`jrelD_to_jrelJ`**: `JRelD` at the adaptive families with `X = xJ … (A.bind PreOC)` gives `JrelJ` at the prover's
  log and output. `JRelD` reads the families only at `G` (`CensusOK`, `JChainD`), so the proof is a rewrite of `X`.
* `aProj_runLog_snd`, **`hJrel_deployed`**: the same at the deployed prover projection `aProj s0 A`, in the form of
  `JAdaptDeployedDataR.hJrel` with `Jrel log so rc G := JrelJ … log (stmtFrames s0 (so, rc)) G`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFirstA`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointSrcV jointSrcFlat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA (rootX xJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj aProj_run)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)

section Log

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **The census table read from the prover's log** `log`, its output `o` and `G`. -/
noncomputable def xLog (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) {σ : Type}
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (log : List (QB L × Dig)) (o : σ × List (List UInt8)) (G : QB L → Dig) : ℕ → K :=
  jointSrcFlat U (jointSrcV tags L h64 U (cutAt absAny (rootX ((PreOC o).run G)) (log ++ ((PreOC o).runLog G).2))
    (rootX ((PreOC o).run G)))

theorem xJ_bind_eq_xLog (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) {σ : Type}
    (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) :
    xJ U tags h64 (A.bind PreOC) G = xLog U tags h64 PreOC (A.runLog G).2 (A.run G) G := by
  unfold xJ xLog
  rw [OC.run_bind, OC.runLog_bind]

/-- **J's relation at the statement and frames `o`, with `X` read from `log`.** -/
def JrelJ (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (log : List (QB L × Dig)) (o : ClsStmt Hdr × List (List UInt8)) (G : QB L → Dig) : Prop :=
  JRelD U key domain hs hL (fun G' => iEH (Vi := Vi) (p := p) (entryAt base domain key hw o.1) G')
    (fun G' => iR (Vs o.1) (Ics o.1) G') (fun G' => iB (Vi := Vi) (p := p) (Vs o.1) G')
    (fun G' => iI (Vi := Vi) (p := p) (Vs o.1) G') (fun G' => iBT (Vi := Vi) (p := p) (Vs o.1) G')
    (fun G' => iJT (Vi := Vi) (p := p) (Vs o.1) G') blocks (fun _ => o.2) ev
    (fun G' => xLog U tags h64 PreOC log o G') bi InSat OutSat π ix G

/-- **THE BRIDGE**: J's relation at the adaptive families gives `JrelJ` at the prover's log and output. -/
theorem jrelD_to_jrelJ (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB L → Dig)
    (h : JRelD U key domain hs hL (aE (fun s => entryAt base domain key hw s) A) (aR Vs Ics A) (aB Vs A)
      (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) ev (xJ U tags h64 (A.bind PreOC)) bi InSat OutSat π ix G) :
    JrelJ U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi InSat OutSat π ix (A.runLog G).2 (A.run G) G := by
  obtain ⟨hc, hi, ho, hb, hj⟩ := h
  refine ⟨fun T => ?_, hi, ho, hb, fun k hk => ?_⟩
  · have h1 := hc T
    rw [xJ_bind_eq_xLog] at h1
    exact h1
  · have h1 := hj k hk
    rw [xJ_bind_eq_xLog] at h1
    exact h1

/-- The statement projection adds no query. -/
theorem aProj_runLog_snd (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit
    ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw.JFrames)) (G : QB L → Dig) :
    ((aProj s0 A).runLog G).2 = (A.runLog G).2 := by
  unfold aProj
  rw [OC.runLog_bind]
  exact List.append_nil _

/-- **`hJrel` at the deployed prover projection**, with `Jrel log so rc G := JrelJ … log (stmtFrames s0 (so, rc)) G`. -/
theorem hJrel_deployed (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (s0 : ClsStmt Hdr)
    (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw.JFrames))
    (G : QB L → Dig)
    (h : JRelD U key domain hs hL (aE (fun s => entryAt base domain key hw s) (aProj s0 A)) (aR Vs Ics (aProj s0 A))
      (aB Vs (aProj s0 A)) (aI Vs (aProj s0 A)) (aBT Vs (aProj s0 A)) (aJT Vs (aProj s0 A)) blocks
      (aSegs (aProj s0 A)) ev (xJ U tags h64 ((aProj s0 A).bind PreOC)) bi InSat OutSat π ix G) :
    JrelJ U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi InSat OutSat π ix (A.runLog G).2
      (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G := by
  have h1 := jrelD_to_jrelJ U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi InSat OutSat π ix
    (aProj s0 A) G h
  rw [aProj_runLog_snd, aProj_run, ← OC.runLog_fst] at h1
  exact h1

end Log

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `CenFirstA`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFirstA.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFirstA.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogJ
