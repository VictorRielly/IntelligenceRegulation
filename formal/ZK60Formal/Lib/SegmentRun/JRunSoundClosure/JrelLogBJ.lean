/-
Profile J (`w16b6j-dev-v1`): **the block instances read from the transcript, with the log-replay block prover**
(coordinator ruling, option (a), on the J7 instance lane's finding that `BlkInst4.A` cannot be fixed before the
prover).

Every block cover needs, at the bundle's `bi := jb4At … d.b4 G k`, `bi.A.run G = f (Ap.run G)` and
`(bi.A.runLog G).2 = (Ap.runLog G).2` for the run prover `Ap`, and `RelInst.JRelD` reads `bi.A` (through `bcu`, `brt`).
So `b4` is split into a part fixed before the prover, `b4F` (every field; its `A` is overwritten), and the block
prover, which is built per prover for the bundle and per run from the log for `Jrel`:

* `jLogReplay qs out`: asks `qs` in order, then returns `out`; `jLogReplay_runLog`.
* `b4SetA b A'`: `b` with its block prover replaced by `A'`.
* **`b4Prv b4F V fOut A k`** (the bundle's, per prover): block prover `(A.bind V).bind (ret ∘ fOut k)`, i.e. the run
  prover `AsmInst.runP A V` followed by the block's output map `fOut k`; **`b4Prv_run`**:
  `(b4Prv … k).A.run G = fOut k ((A.bind V).run G)`; **`b4Prv_log`**: `((b4Prv … k).A.runLog G).2 =
  ((A.bind V).runLog G).2` (the covers' `hrun`, `hlog`).
* **`b4Log b4F V fOut log o G k`** (`Jrel`'s, from the transcript): block prover `jLogReplay` of the run log
  `log ++ ((V o).runLog G).2` returning `fOut k ((V o).run G)`. **`b4Log_runLog`**: at the prover's own log and output
  it has the same run and log at `G` as `b4Prv` (the prover's log answers are `G`'s, `OC.runLog_answer`).
* `bcu_brt_congr`, **`jrelD_congrA`**: `JRelD` reads a block prover only through its run and log at `G`.
* **`JrelJB`**: `JrelLogLJ.JrelJL` at `bi := jb4Base (b4Log b4F V fOut log o G)`; everything else (`K`, `U`, `ev`,
  `InSatL`, `OutSatL`, `π`, `ix`, `b4F`, `V`, `fOut`) fixed before the prover.
* **`hJrel_deployedB`**: `JRelD` at the adaptive families with `bi := jb4Base (b4Prv b4F V fOut (aProj s0 A))` gives
  `JrelJB` at the prover's log and statement-and-frames.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the replay's log is the questions paired with `G`'s answers at every
oracle (`jLogReplay_runLog` at one question), and a log entry with a wrong answer is not reproduced (failure fixture:
a one-entry log `(q, d)` with `d ≠ G q` differs from the replay's log).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.JrelLogLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogJ (aProj_runLog_snd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogLJ (JrelJL hJrel_deployedL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)

/-! ## 1. The log-replay prover -/

section Replay

variable {L : ℕ}

/-- **The log-replay prover**: asks the questions `qs` in order, then returns `out`. -/
def jLogReplay {α : Type} : List (QB L) → α → OC (QB L) Dig α
  | [], out => .ret out
  | q :: qs, out => .ask q (fun _ => jLogReplay qs out)

/-- **Its run and log at `G`**: the output, and the questions paired with `G`'s answers. -/
theorem jLogReplay_runLog {α : Type} (G : QB L → Dig) (qs : List (QB L)) (out : α) :
    (jLogReplay qs out).runLog G = (out, qs.map (fun q => (q, G q))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    show ((OC.runLog G (jLogReplay qs out)).1, (q, G q) :: (OC.runLog G (jLogReplay qs out)).2)
      = (out, (q, G q) :: qs.map (fun q => (q, G q)))
    rw [ih]

/-- A log whose answers are `G`'s is its questions paired with `G`'s answers. -/
theorem map_answer_eq (G : QB L → Dig) (lg : List (QB L × Dig)) (h : ∀ e ∈ lg, e.2 = G e.1) :
    (lg.map Prod.fst).map (fun q => (q, G q)) = lg := by
  induction lg with
  | nil => rfl
  | cons e lg ih =>
    rw [List.map_cons, List.map_cons, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have he : e.2 = G e.1 := h e (by simp)
    rw [← he]

end Replay

/-! ## 2. The per-prover and the transcript block instances -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- A block instance with its block prover replaced by `A'`. -/
def b4SetA {S1 : ZK60.Block.BlockShape} {Lay1 : ZK60.Layout.W16Layout S1 Ct Cw Cg Cj Cd Cf}
    (b : BlkInst4 K L SrcC FP S1 Lay1) (A' : OC (QB L) Dig JOut) : BlkInst4 K L SrcC FP S1 Lay1 :=
  { b with A := A' }

/-- **The bundle's block instances, per prover**: `b4F`'s fields, block prover the run prover `A.bind V` followed by
the block's output map `fOut k`. -/
def b4Prv {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (A : OC (QB L) Dig σ) : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k) :=
  fun k => b4SetA (b4F k) ((A.bind V).bind (fun x => OC.ret (fOut k x)))

/-- **The covers' `hrun`**: the block prover's output is the block's output map of the run prover's. -/
theorem b4Prv_run {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (A : OC (QB L) Dig σ) (G : QB L → Dig) (k : ℕ) :
    (b4Prv b4F V fOut A k).A.run G = fOut k ((A.bind V).run G) := by
  show ((A.bind V).bind (fun x => OC.ret (fOut k x))).run G = fOut k ((A.bind V).run G)
  rw [OC.run_bind]
  rfl

/-- **The covers' `hlog`**: the block prover's log is the run prover's. -/
theorem b4Prv_log {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (A : OC (QB L) Dig σ) (G : QB L → Dig) (k : ℕ) :
    ((b4Prv b4F V fOut A k).A.runLog G).2 = ((A.bind V).runLog G).2 := by
  show (((A.bind V).bind (fun x => OC.ret (fOut k x))).runLog G).2 = ((A.bind V).runLog G).2
  rw [OC.runLog_bind]
  exact List.append_nil _

/-- **`Jrel`'s block instances, from the transcript** (`log`, the prover's output `o`) at `G`: `b4F`'s fields, block
prover the replay of the run log `log ++ ((V o).runLog G).2` returning the block's output `fOut k ((V o).run G)`. -/
def b4Log {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (log : List (QB L × Dig)) (o : σ) (G : QB L → Dig) :
    (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k) :=
  fun k => b4SetA (b4F k) (jLogReplay ((log ++ ((V o).runLog G).2).map Prod.fst) (fOut k ((V o).run G)))

/-- **At the prover's own log and output, the transcript block prover has the per-prover one's run and log at
`G`.** -/
theorem b4Log_runLog {σ β : Type} (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : σ → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (A : OC (QB L) Dig σ) (G : QB L → Dig) (k : ℕ) :
    (b4Log b4F V fOut (A.runLog G).2 (A.run G) G k).A.runLog G = (b4Prv b4F V fOut A k).A.runLog G := by
  show (jLogReplay (((A.runLog G).2 ++ ((V (A.run G)).runLog G).2).map Prod.fst)
      (fOut k ((V (A.run G)).run G))).runLog G
    = ((A.bind V).bind (fun x => OC.ret (fOut k x))).runLog G
  have hans : ∀ e ∈ (A.runLog G).2 ++ ((V (A.run G)).runLog G).2, e.2 = G e.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact OC.runLog_answer G A e he
    · exact OC.runLog_answer G (V (A.run G)) e he
  rw [jLogReplay_runLog, map_answer_eq G _ hans]
  refine Prod.ext ?_ ?_
  · show fOut k ((V (A.run G)).run G) = (((A.bind V).bind (fun x => OC.ret (fOut k x))).runLog G).1
    rw [OC.runLog_fst, OC.run_bind, OC.run_bind]
    rfl
  · show (A.runLog G).2 ++ ((V (A.run G)).runLog G).2
      = (((A.bind V).bind (fun x => OC.ret (fOut k x))).runLog G).2
    rw [OC.runLog_bind, OC.runLog_bind]
    exact (List.append_nil _).symm

end Inst

/-! ## 3. `JRelD` reads a block prover only through its run and log at `G` -/

section Congr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- The extraction's cuts and roots depend on the block prover only through its run and log at `G`. -/
theorem bcu_brt_congr (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {S1 : ZK60.Block.BlockShape}
    {Lay1 : ZK60.Layout.W16Layout S1 Ct Cw Cg Cj Cd Cf} (bi₁ bi₂ : BlkInst K L SrcC FP S1 Lay1) (G : QB L → Dig)
    (h : bi₁.A.runLog G = bi₂.A.runLog G) :
    bcu key domain hs hL bi₁ G = bcu key domain hs hL bi₂ G ∧ brt bi₁ G = brt bi₂ G := by
  have hr : bi₁.A.run G = bi₂.A.run G := by
    rw [← OC.runLog_fst, h, OC.runLog_fst]
  refine ⟨?_, ?_⟩
  · show cutsOf key domain hs hL bi₁.A G = cutsOf key domain hs hL bi₂.A G
    unfold cutsOf
    rw [h, hr]
  · show rootsOf (bi₁.A.run G).2 = rootsOf (bi₂.A.run G).2
    rw [hr]

/-- **`JRelD` at two families that differ only in their block provers, with the same run and log at `G`.** -/
theorem jrelD_congrA {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (A₁ A₂ : ℕ → OC (QB L) Dig JOut)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (G : QB L → Dig)
    (h : ∀ k, (A₁ k).runLog G = (A₂ k).runLog G)
    (hJ : JRelD U key domain hs hL E R B I BT JT l segs ev X (jb4Base (fun k => b4SetA (b4F k) (A₁ k))) InSat OutSat
      π ix G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X (jb4Base (fun k => b4SetA (b4F k) (A₂ k))) InSat OutSat
      π ix G := by
  obtain ⟨hc, hi, ho, hb, hj⟩ := hJ
  refine ⟨hc, hi, ho, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨e1, e2⟩ := bcu_brt_congr key domain hs hL (jb4Base (fun k => b4SetA (b4F k) (A₁ k)) k)
      (jb4Base (fun k => b4SetA (b4F k) (A₂ k)) k) G (h k)
    have hb' := hb k hk
    unfold BSat at hb' ⊢
    rw [e1, e2] at hb'
    exact hb'
  · obtain ⟨e1, e2⟩ := bcu_brt_congr key domain hs hL (jb4Base (fun k => b4SetA (b4F k) (A₁ k)) k)
      (jb4Base (fun k => b4SetA (b4F k) (A₂ k)) k) G (h k)
    have hj' := hj k hk
    unfold BIO at hj' ⊢
    rw [e1, e2] at hj'
    exact hj'

end Congr

/-! ## 4. `Jrel` with the transcript block instances, and the bridge -/

section Log

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's relation from the transcript**: `JrelJL` with the block instances `b4Log b4F V fOut log o G` (block prover
the log replay); every other input is fixed before the prover. -/
def JrelJB {β : Type} (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut)
    (InSatL OutSatL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (log : List (QB L × Dig)) (o : ClsStmt Hdr × List (List UInt8)) (G : QB L → Dig) : Prop :=
  JrelJL U key domain hs hL Vs base hw Ics ev tags h64 PreOC (jb4Base (b4Log b4F V fOut log o G)) InSatL OutSatL π ix
    log o G

/-- **THE BRIDGE AT THE DEPLOYED PROJECTION, WITH THE LOG-REPLAY BLOCK PROVER**: `JRelD` at the adaptive families with
the bundle's block instances `b4Prv b4F V fOut (aProj s0 A)` gives `JrelJB` at the prover's log and
statement-and-frames, when the per-prover stage relations imply the log-read ones at `G`. -/
theorem hJrel_deployedB {β : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (b4F : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (V : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig β)
    (fOut : ℕ → β → JOut) (InSat OutSat : (QB L → Dig) → Prop)
    (InSatL OutSatL : List (QB L × Dig) → ClsStmt Hdr × List (List UInt8) → (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (s0 : ClsStmt Hdr) (A : OC (QB L) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (G : QB L → Dig)
    (hI : InSat G → InSatL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G)
    (hO : OutSat G → OutSatL (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G)
    (h : JRelD U key domain hs hL (aE (fun s => entryAt base domain key hw s) (aProj s0 A)) (aR Vs Ics (aProj s0 A))
      (aB Vs (aProj s0 A)) (aI Vs (aProj s0 A)) (aBT Vs (aProj s0 A)) (aJT Vs (aProj s0 A)) blocks
      (aSegs (aProj s0 A)) ev (xJ U tags h64 ((aProj s0 A).bind PreOC)) (jb4Base (b4Prv b4F V fOut (aProj s0 A)))
      InSat OutSat π ix G) :
    JrelJB U key domain hs hL Vs base hw Ics ev tags h64 PreOC b4F V fOut InSatL OutSatL π ix (A.runLog G).2
      (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G := by
  have hrl : ∀ k, (b4Prv b4F V fOut (aProj s0 A) k).A.runLog G
      = (b4Log b4F V fOut (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G k).A.runLog G := by
    intro k
    have h1 := (b4Log_runLog b4F V fOut (aProj s0 A) G k).symm
    rw [aProj_runLog_snd, aProj_run, ← OC.runLog_fst] at h1
    exact h1
  have h2 := jrelD_congrA U key domain hs hL _ _ _ _ _ _ blocks _ ev _ b4F
    (fun k => (b4Prv b4F V fOut (aProj s0 A) k).A)
    (fun k => (b4Log b4F V fOut (A.runLog G).2 (stmtFrames s0 ((A.runLog G).1.1, (A.runLog G).1.2)) G k).A)
    InSat OutSat π ix G hrl h
  exact hJrel_deployedL U key domain hs hL Vs base hw Ics ev tags h64 PreOC _ InSat OutSat InSatL OutSatL π ix s0 A G
    hI hO h2

end Log

/-! ## Non-vacuity -/

/-- The replay's log at one question is that question with `G`'s answer; failure fixture: a one-entry log whose
answer is not `G`'s is not the replay's log. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (QB 1 → Dig) × QB 1 × Dig
  premises x := x.2.2 ≠ x.1 x.2.1
  honestAccepts x := (jLogReplay [x.2.1] ()).runLog x.1 = ((), [(x.2.1, x.1 x.2.1)])
    ∧ ((jLogReplay [x.2.1] ()).runLog x.1).2 ≠ [(x.2.1, x.2.2)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hzo : (List.Vector.replicate 32 (1 : UInt8) : Dig) ≠ List.Vector.replicate 32 (0 : UInt8) := by decide
  refine ⟨(fun _ => List.Vector.replicate 32 (0 : UInt8), (none, ⟨[], by simp⟩), List.Vector.replicate 32 (1 : UInt8)),
    hzo, rfl, ?_⟩
  intro h
  rw [jLogReplay_runLog] at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
  have h3 : (List.Vector.replicate 32 (0 : UInt8) : Dig) = List.Vector.replicate 32 (1 : UInt8) := by
    simpa using h
  exact hzo h3.symm

end ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ
