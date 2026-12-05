/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 5: **a replay twin that outputs IN-C's decoded
segment, with the same queries and log as IN-C's stage prover.**

The Merkle extraction at IN-C's roots (`Ext.JsoEvX`, L22's `EvXB`) is an event about a prover whose OUTPUT carries the
opened columns. IN-C's stage prover in the composition, `jcProver Adv (jcRep … 0)`, outputs `JOut` (the operations,
block `0`'s frame and core), which does not carry IN-C's segment. The twin `jsoRepI` replays exactly what `jcRep … 0`
queries (the fresh keyed transcript, the run header, `bind_root` and IN-C's operations capped at `2 + inLen`) and
outputs IN-C's operations and its decoded segment instead; nothing after IN-C asks a query in `jcRep … 0` (the block
loop at `0` and the frame decode are query-free).

* `jsoRepI`; **`jso_repI_log`**: its log is `jcRep … 0`'s, for every segment list and oracle; **`jso_pvI_log`**: so is
  the log of the prover `jcProver Adv (jsoRepI …)` the log of `jcProver Adv (jcRep … 0)`;
* **`jso_repI_bounded`**: it asks at most `1 + (|hdr| + (2 + inLen))` queries (`jcRep_bounded` at `k = 0`);
* **`jso_repI_run`**: on every trace of an accepted run (`JTrace`, with the run's binding digest, position tag and IN-C
  decoder oracle-independent, three of `jcRep_run`'s component equations), it outputs the run's operations through IN-C
  and `some T.inSeg`.

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on an empty segment list the twin outputs no segment and
asks only the fresh transcript's and the header's queries (`jso_repI_nil`), and the log equality holds there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The twin -/

section Rep

variable {L : ℕ} {Bytes InSeg : Type}

/-- **The replay twin of IN-C's stage prover**: `jcRep … 0`'s queries (fresh transcript, header, `bind_root` and IN-C
capped at `2 + inLen`), outputting IN-C's operations and the decoded IN-C segment (none where a segment or the decode
is missing). -/
def jsoRepI (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (segs : List Bytes) : OC (QB L) Dig (List Op × Option InSeg) :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret ([], none)
    | some raw0 =>
      match decIn0 raw0 (st0 t0) (pos0 t0) with
      | none => .ret ([], none)
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun _ =>
          .ret (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1, some d.1)

/-- A returned value's log is empty. -/
theorem jso_runLog_ret {β : Type} (b : β) (G : QB L → Dig) : ((OC.ret b : OC (QB L) Dig β).runLog G).2 = [] := rfl

/-- **The twin's log is `jcRep … 0`'s.** -/
theorem jso_repI_log (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (segs : List Bytes)
    (G : QB L → Dig) :
    ((jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 segs).runLog G).2
      = ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0 segs).runLog G).2 := by
  unfold jsoRepI jcRep
  rw [OC.runLog_bind, OC.runLog_bind]
  rw [OC.runLog_bind, OC.runLog_bind]
  congr 1
  cases h0 : segs[0]? with
  | none => rfl
  | some raw0 =>
    dsimp only
    cases h1 : decIn0 raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
        (pos0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)) with
    | none => rfl
    | some d =>
      dsimp only
      rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
      simp only [jcLoop, jso_runLog_ret, List.append_nil]
      split
      · simp only [jso_runLog_ret, List.append_nil]
      · split <;> simp only [jso_runLog_ret, List.append_nil]

/-- **The twin's prover has the log of IN-C's stage prover.** -/
theorem jso_pvI_log (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).runLog G).2
      = ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 := by
  rw [jcProver_log, jcProver_log, jso_repI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0]

/-- **The twin's query budget**: `1 + (|hdr| + (2 + inLen))`, `jcRep`'s at `k = 0`. -/
theorem jso_repI_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (segs : List Bytes) :
    (jsoRepI (L := L) domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 segs).Bounded
      (1 + (hdr.length + (2 + inLen))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  split
  · trivial
  · split
    · trivial
    · rw [← Nat.add_zero (2 + inLen)]
      exact OC.Bounded.bind (jcOpsN_bounded _ _ _) fun _ => trivial

/-- On an empty segment list the twin outputs no segment. -/
theorem jso_repI_nil (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (G : QB L → Dig) :
    ((jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 []).run G).2 = none := by
  unfold jsoRepI
  rw [OC.run_bind, OC.run_bind]
  rfl

end Rep

/-! ## 2. The twin on a trace -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **ON EVERY TRACE THE TWIN OUTPUTS THE RUN'S IN-C SEGMENT AND IN-C'S OPERATIONS**: with the run's binding digest,
position tag and IN-C decoder oracle-independent (`jcRep_run`'s component equations `hst`, `hpos`, `hdi`), the twin
outputs the run's operations through IN-C (`Rt.hdr ++ bind_root ++ inOps T.inSeg`) and `some T.inSeg`. -/
theorem jso_repI_run (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig)
    (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l segs G) :
    (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 (segs G)).run G
      = (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg, some T.inSeg) := by
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  have hdin := T.hdecIn
  rw [hdi G, hst G, hpos G] at hdin
  rw [jsoRepI, OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  dsimp only
  rw [T.hraw0]
  dsimp only
  rw [hdin]
  dsimp only
  rw [OC.run_bind]
  rfl

end Trace

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): on an empty segment list the twin outputs no segment
(`jso_repI_nil`) and its log is `jcRep … 0`'s (`jso_repI_log`), at `L = 64`, an empty header and IN-C, every decoder. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts G :=
    ((jsoRepI (L := 64) (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0 id (fun _ => zeroDig)
        (fun _ => zeroDig) (fun _ _ _ => none) []).run G).2 = none
      ∧ ((jsoRepI (L := 64) (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0 id (fun _ => zeroDig)
        (fun _ => zeroDig) (fun _ _ _ => none) []).runLog G).2
        = ((jcRep (L := 64) (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0 id (fun _ => zeroDig)
          (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ t => .ret ([], t))
          (([], none), ⟨zeroDig, zeroDig, zeroDig, [], ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩) 0 []).runLog G).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((fun _ => zeroDig) : QB 64 → Dig), trivial, jso_repI_nil _ _ _ _ _ _ _ _ _ _, jso_repI_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
