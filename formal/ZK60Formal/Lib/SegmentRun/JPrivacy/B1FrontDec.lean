/-
Route (b1), D110: the block tower verifier re-run's decode part (`hD` of `B1TOCBlock.honest_towerVerifyT`).

The decode (`jcDecTowerOC` with `QLFirstW.firstDecodeOC`) reads the tower wire's first rung (pure), then expands the
A and the H frontier (asked), then reads the tail (pure). Here:

* **`jcDecTowerOC_reaskOk`**: the tower decode's list is its first-rung decode's list;
* **`firstDecodeOC_reaskOk`**: the first-rung decode's list is the A expansion's list then the H expansion's (the A
  list as long as the A expansion's log when it completes);
* **`decode_reaskOk`**: on the honest compact wires (`B1Front.hcW` for the A and the H tree at the same positions),
  the decode re-asks `expPs` of the A tree then `expPs` of the H tree: this is `hD` of `honest_towerVerifyT`, with
  `psD` the two lists joined. Its wire premises (the tower framing, the header, the two payload blocks equal to
  `hcW`) are byte facts of the prover's own encoding, discharged at assembly.

Fixture: a decode that asks nothing fits the empty list; failure control: a list naming a position past the log does
not fit a computation that asks.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Front
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1FrontDec

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstDecodeOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (reaskOk_bind_or reaskOk_bind_nil hcW expPs expandOCR_reaskOk
  expandOCR_len)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private geometry decodeHeader from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable {L : ℕ}

/-! ## 1. The tower framing -/

/-- **The tower decode's list is its first-rung decode's list** (the framing and the tail are pure). -/
theorem jcDecTowerOC_reaskOk {FP : Type} (G : QB L → Dig) (Gm : LaterGeo)
    (fdec : List UInt8 → OC (QB L) Dig (Option FP)) (b : List UInt8) (ps : List ℕ) (log : List (QB L))
    (m r : List UInt8) (n : ℕ) (r1 first r2 : List UInt8)
    (h8 : rdTake 8 b = some (m, r)) (hm : m = towerMagic) (hn : ZK60.B6b.TowerExec.rdU32 r = some (n, r1))
    (hf : rdTake n r1 = some (first, r2)) (h : ReaskOk G ps (fdec first) log) :
    ReaskOk G ps (jcDecTowerOC Gm fdec b) log := by
  unfold jcDecTowerOC
  rw [h8]
  dsimp only
  rw [if_pos hm, hn]
  dsimp only
  rw [hf]
  dsimp only
  refine reaskOk_bind_nil G _ _ _ log h ?_
  cases (fdec first).run G with
  | none => rfl
  | some fp =>
    dsimp only
    split <;> rfl

/-! ## 2. The first-rung decode -/

section First

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The first-rung decode's list**: the A expansion's, then the H expansion's. -/
theorem firstDecodeOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) (w2 : Dig) (f : FoldP) (header : List UInt8) (ps : List ℕ) (pA pH : List UInt8)
    (hdr : decodeHeader Gf bytes = some (w2, f, header, ps, pA, pH)) (psA psH : List ℕ) (log : List (QB L))
    (hA : ReaskOk G psA (expandOCR lo (tags Gf.a.role) (geometry Gf.a) aRoot (header ++ pA)) log)
    (hAl : (OC.queries G (expandOCR lo (tags Gf.a.role) (geometry Gf.a) aRoot (header ++ pA))).length ≤ psA.length)
    (hAe : ∀ y, (expandOCR lo (tags Gf.a.role) (geometry Gf.a) aRoot (header ++ pA)).run G = .ok y →
      (OC.queries G (expandOCR lo (tags Gf.a.role) (geometry Gf.a) aRoot (header ++ pA))).length = psA.length)
    (hH : ReaskOk G psH (expandOCR lo (tags Gf.h.role) (geometry Gf.h) hRoot (header ++ pH)) log) :
    ReaskOk G (psA ++ psH) (firstDecodeOC lo tags Gf aRoot hRoot bytes) log := by
  unfold firstDecodeOC
  rw [hdr]
  dsimp only
  refine reaskOk_bind_or G _ _ _ _ log hA ?_
  cases hr : (expandOCR lo (tags Gf.a.role) (geometry Gf.a) aRoot (header ++ pA)).run G with
  | error e => exact Or.inr ⟨hAl, rfl⟩
  | ok a =>
    refine Or.inl ⟨hAe a hr, ?_⟩
    refine reaskOk_bind_nil G _ _ _ log hH ?_
    cases (expandOCR lo (tags Gf.h.role) (geometry Gf.h) hRoot (header ++ pH)).run G <;> rfl

/-- **The decode part of the block verifier re-run is honest** (`hD` of `B1TOCBlock.honest_towerVerifyT`): on the
honest compact wires of the A and the H tree at the same opened positions, the decode re-asks the A tree's leaves and
nodes (`expPs`, at the A commitment's log offset), then the H tree's. -/
theorem decode_reaskOk (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (Gm : LaterGeo) (aRoot hRoot : Dig)
    (b : List UInt8) (m r : List UInt8) (n : ℕ) (r1 first r2 : List UInt8)
    (h8 : rdTake 8 b = some (m, r)) (hm : m = towerMagic) (hn : ZK60.B6b.TowerExec.rdU32 r = some (n, r1))
    (hf : rdTake n r1 = some (first, r2))
    (w2 : Dig) (f : FoldP) (header : List UInt8) (ps : List ℕ) (pA pH : List UInt8)
    (hdr : decodeHeader Gf first = some (w2, f, header, ps, pA, pH))
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (c : ℕ)
    (hcA : ∀ i < Gf.a.domain, (OC.queries G (leafF lo (tags Gf.a.role) encA saltsA i)).length = c)
    (hcH : ∀ i < Gf.h.domain, (OC.queries G (leafF lo (tags Gf.h.role) encH saltsH i)).length = c) (h64 : 64 ≤ L)
    (offA offH : ℕ) (log : List (QB L))
    (hlogA : ∀ x q, (OC.queries G (treeOC lo (tags Gf.a.role) Gf.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (treeOC lo (tags Gf.h.role) Gf.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q)
    (positions : List ℕ) (hlenA : positions.length = Gf.a.checks) (hlenH : positions.length = Gf.h.checks)
    (hBA : ∀ i ∈ positions, i < Gf.a.domain) (hBH : ∀ i ∈ positions, i < Gf.h.domain)
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes)
    (hcanA : ∀ i ∈ positions, ∀ row ∈ encA, (vget row i).Canon)
    (hcanH : ∀ i ∈ positions, ∀ row ∈ encH, (vget row i).Canon)
    (hwA : header ++ pA = hcW (geometry Gf.a) positions encA saltsA
      ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G))
    (hwH : header ++ pH = hcW (geometry Gf.h) positions encH saltsH
      ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G)) :
    ReaskOk G (expPs c Gf.a.domain offA ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G) positions Gf.a.codeLog
        ++ expPs c Gf.h.domain offH ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G) positions Gf.h.codeLog)
      (jcDecTowerOC Gm (firstDecodeOC lo tags Gf aRoot hRoot) b) log := by
  refine jcDecTowerOC_reaskOk G Gm _ b _ log m r n r1 first r2 h8 hm hn hf ?_
  have hlA := expandOCR_len lo G (tags Gf.a.role) Gf.a encA saltsA c hcA h64 offA log hlogA (geometry Gf.a) rfl hrA
    positions hlenA hBA hcanA aRoot
  rw [← hwA] at hlA
  refine firstDecodeOC_reaskOk lo G tags Gf aRoot hRoot first w2 f header ps pA pH hdr _ _ log ?_ hlA.1 hlA.2 ?_
  · rw [hwA]
    exact expandOCR_reaskOk lo G (tags Gf.a.role) Gf.a encA saltsA c hcA h64 offA log hlogA (geometry Gf.a) rfl hrA
      positions hlenA hBA hcanA aRoot
  · rw [hwH]
    exact expandOCR_reaskOk lo G (tags Gf.h.role) Gf.h encH saltsH c hcH h64 offH log hlogH (geometry Gf.h) rfl hrH
      positions hlenH hBH hcanH hRoot

end First

/-! ## 3. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: a computation that asks nothing fits the empty list. -/
theorem nv_nil (G : QB 64 → Dig) : ReaskOk G [] (OC.ret () : OC (QB 64) Dig Unit) [] :=
  reaskOk_of_queries_nil G _ _ _ rfl

/-- **Failure control**: a list naming position `0` of an empty log does not fit a computation that asks one query. -/
theorem nv_fail (G : QB 64 → Dig) (q : QB 64) :
    ¬ ReaskOk G [0] (OC.ask q fun _ => OC.ret () : OC (QB 64) Dig Unit) [] := by
  intro h
  have := (h 0 (by decide) (by simp [OC.queries_ask])).1
  simp at this

/-- **Non-vacuity**: the empty list fits a decode that asks nothing; the failure control: a list naming a position past
the log does not fit a computation that asks. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = []
  honestAccepts ps := ∀ (G : QB 64 → Dig) (q : QB 64), ReaskOk G ps (OC.ret () : OC (QB 64) Dig Unit) [] ∧
    ¬ ReaskOk G [0] (OC.ask q fun _ => OC.ret () : OC (QB 64) Dig Unit) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, fun G q => ⟨nv_nil G, nv_fail G q⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1FrontDec
