/-
Profile J (`w16b6j-dev-v1`): **J's relation read from the prover's log, with the stage relations read from the log
too** (the `hJrel` bridge of `AdaptDataJR.JAdaptDeployedDataR` in a form J can meet).

`JrelLogJ.JrelJ` takes IN-C's and OUT-C's relations `InSat`, `OutSat` as predicates on the oracle, fixed before the
prover. At J they cannot be fixed: IN-C's relation `Stages.jcsInRel` reads J's census table `X` (per prover:
`xJ … (A.bind PreOC)`) and the input endpoint's token words, and OUT-C's `Stages.jcsOutRel` reads the statement's
verdict, which the prover chooses. Here both are read from the prover's log `log` and output `o`, as `X` already is:

* `JrelJL`: `JrelJ` with `InSat := InSatL log o`, `OutSat := OutSatL log o` (each a function of the log, the output
  and the oracle, fixed before the prover).
* **`hJrel_deployedL`**: `JRelD` at the adaptive families with per-prover `InSat`, `OutSat` gives `JrelJL` at the
  prover's log and statement-and-frames, given that the per-prover relations imply the log-read ones at `G`.
* At J: `jInSatL` (`jcsInRel` at token words `tokL log o` and `X := xLog … log o`), `jOutSatL` (`jcsOutRel` at the
  verdict `o.1.verdict` and the same `X`); **`jInSat_toL`**, **`jOutSat_toL`**: the per-prover relations at
  `xJ … ((aProj s0 A).bind PreOC)` (the census table of the projected prover, `CenA.J7CensusA`'s) and the prover's
  statement imply them, given the per-prover token words are the log-read ones at `G` (`htok`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Stages`' (each stage relation accepts a fixture and refuses another),
so `jInSatL` and `jOutSatL` are neither `True` nor `False`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.JrelLogJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogLJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA (xJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj aProj_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogJ (xLog xJ_bind_eq_xLog JrelJ hJrel_deployed aProj_runLog_snd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)

section Log

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's relation at the statement and frames `o`, with `X`, IN-C's and OUT-C's relations read from `log`.** -/
def JrelJL (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
    (InSatL OutSatL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (log : List (QB L × Dig)) (o : ClsStmt Hdr × List (List UInt8)) (G : QB L → Dig) : Prop :=
  JrelJ U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi (fun G' => InSatL log o G')
    (fun G' => OutSatL log o G') π ix log o G

/-- **THE BRIDGE AT THE DEPLOYED PROJECTION**: `JRelD` at the adaptive families with per-prover `InSat`, `OutSat`
gives `JrelJL` at the prover's log and statement-and-frames, when the per-prover relations at `G` imply the log-read
ones. -/
theorem hJrel_deployedL (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat OutSat : (QB L → Dig) → Prop)
    (InSatL OutSatL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB L → Dig)
    (hI : InSat G → InSatL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G)
    (hO : OutSat G → OutSatL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G)
    (h : JRelD U key domain hs hL (aE (fun s => entryAt base domain key hw s) (aProj s0 A)) (aR Vs Ics (aProj s0 A))
      (aB Vs (aProj s0 A)) (aI Vs (aProj s0 A)) (aBT Vs (aProj s0 A)) (aJT Vs (aProj s0 A)) blocks
      (aSegs (aProj s0 A)) ev (xJ U tags h64 ((aProj s0 A).bind PreOC)) bi InSat OutSat π ix G) :
    JrelJL U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi InSatL OutSatL π ix (A.runLog G).2
      (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G := by
  obtain ⟨hc, hi, ho, hb, hj⟩ :=
    hJrel_deployed U key domain hs hL Vs base hw Ics ev tags h64 PreOC bi InSat OutSat π ix s0 A G h
  exact ⟨hc, hI hi, hO ho, hb, hj⟩

end Log

/-! ## At J: the stages' relations read from the log -/

section AtJ

variable {L : ℕ} {Hdr : Type} {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  {S0 : ZK60.Block.BlockShape}

/-- **IN-C's relation read from the log**: `jcsInRel` at the token words `tokL log o` and J's table read from the
log. -/
def jInSatL (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF) (pix0 : S0.Pos → ℕ) (U : K)
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tokL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → S0.Tok → GF)
    (log : List (QB L × Dig)) (o : ClsStmt Hdr × List (List UInt8)) (G : QB L → Dig) : Prop :=
  jcsInRel Rp π pix0 (fun _ => tokL log o) (fun G' => xLog U tags h64 PreOC log o G') G

/-- **OUT-C's relation read from the log**: `jcsOutRel` at the statement's verdict `o.1.verdict` and J's table read
from the log. -/
def jOutSatL (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF) (pix0 : S0.Pos → ℕ) (U : K)
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (log : List (QB L × Dig)) (o : ClsStmt Hdr × List (List UInt8)) (G : QB L → Dig) : Prop :=
  jcsOutRel Rp π pix0 o.1.verdict (fun G' => xLog U tags h64 PreOC log o G') G

/-- The projected prover's census table at `G` is the log-read one at its log and statement-and-frames. -/
theorem xJ_aProj_eq (U : K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (G : QB L → Dig) :
    xJ U tags h64 ((aProj s0 A).bind PreOC) G
      = xLog U tags h64 PreOC (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G := by
  rw [xJ_bind_eq_xLog, aProj_runLog_snd, aProj_run, ← OC.runLog_fst]

/-- **IN-C's per-prover relation gives the log-read one** (token words `tokA G`, the log-read ones at `G`). -/
theorem jInSat_toL (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF) (pix0 : S0.Pos → ℕ) (U : K)
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tokL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → S0.Tok → GF)
    (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (tokA : (QB L → Dig) → S0.Tok → GF) (G : QB L → Dig)
    (htok : tokA G = tokL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)))
    (h : jcsInRel Rp π pix0 tokA (xJ U tags h64 ((aProj s0 A).bind PreOC)) G) :
    jInSatL Rp π pix0 U tags h64 PreOC tokL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2))
      G := by
  unfold jInSatL jcsInRel
  unfold jcsInRel at h
  rw [xJ_aProj_eq, htok] at h
  exact h

/-- **OUT-C's per-prover relation, at the projected prover's statement, gives the log-read one.** -/
theorem jOutSat_toL (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF) (pix0 : S0.Pos → ℕ) (U : K)
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (G : QB L → Dig)
    (h : jcsOutRel Rp π pix0 ((aProj s0 A).run G).1.verdict (xJ U tags h64 ((aProj s0 A).bind PreOC)) G) :
    jOutSatL Rp π pix0 U tags h64 PreOC (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G := by
  unfold jOutSatL jcsOutRel
  unfold jcsOutRel at h
  rw [xJ_aProj_eq, aProj_run, ← OC.runLog_fst] at h
  exact h

end AtJ

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `Stages`' (each stage relation accepts a fixture and refuses another). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := Stages.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := Stages.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogLJ
