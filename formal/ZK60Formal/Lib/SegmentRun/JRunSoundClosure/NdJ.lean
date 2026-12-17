/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the replay charges, part 4: **the two stage slot-and-define
counts at J, closed: `NdI = 267` (IN-C), `NdO = 666` (OUT-C)**.

A stage slot-and-define window's skeleton (`WinStL.sdSx` / `sdSc`) has two schedules: the stage slots' sumchecks
(`stgN k` rounds at degree `d_k` each) and the define draws (`draws k` squeezes at escape count `dg k`, over the slots
that draw). So its count is `Σ_{k < slots} stgN k·d_k + Σ_{k drawing} draws k·dg k` (`ndSD_eq`).

* IN-C (`incSched` at J: `clog2 inEpWords = 8`, `tiLog = 12`, `vocLog = 17`, `lt = 12`; `incDraws`, `sshDgI`):
  slots `9·3 + 13·4 + 18·4 + 13·2 = 177`, defines `8·2 + 17·2 + 20·2 = 90`: **`ndI_J`: `267`**;
* OUT-C (`outcSched` at J: `dBits = llo = ldo = ltab = lt = 12`, `toLog = 1`; `outcDraws`, `sshDgO`): slots
  `26 + 52 + 6 + 26 + 52 + 65 + 39 + 26 = 292`, defines `12·2 + 7·2 + 15·2 + 23·12 + 15·2 = 374`: **`ndO_J`: `666`**;
* **`hRbudJ_J`**: `RbudJ.hRbudJ` at `NdI = 267`, `NdO = 666` (both `≤ 1048000`): every window's closed potential
  within `budNC`;
* `ndI_J_le`: IN-C's slots-and-define count is at most `2^20` (the reduction lane's zero-event cost assumption).

Premises: the stage parameters' sameness `StgSame P0 (Vi.bp cx)` / `StgSame P0 Vo.bp` and J's public stage numbers,
exactly the facts `CBStg.cbInSd_cover` and `CBOut`'s OUT-C cover already take (`hP`, `hlw8`, `hti`, `hvoc`, `hlt12`;
`hdB`, `hllo`, `hldo`, `hltab`, `hlt12`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ndI_J`'s closed sum; failure fixture `fxNd_fail`: at `vocLog = 18`
(one more) the IN-C count is `267 + 4 + 2 = 273`, not `267` (the public numbers are load-bearing). No new probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RbudJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NdJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.StageV
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw StgSame stgDrawing stgDefsV stgSchedV stgN sshDgI sshDgO sshDegI sshDegO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (sdSx sdSc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ budNC hRbudJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open scoped ENNReal

/-! ## 1. The count of a stage slot-and-define window -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
  (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- **The two schedules' count**: the slots' degree-weighted rounds plus the define draws' escape counts. -/
theorem ndSD_eq :
    ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
      = ((List.range P0.geom.slots.length).map (fun k => stgN P0 k * (Block.slotShape P0 k).2.2)).sum
        + ((stgDrawing P0).map (fun k => P0.draws k * dg k)).sum := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [sdSx, sdSc, sqND, slotsND, stgDefsV, stgSchedV, List.map_map, List.map_nil, List.sum_nil, zero_add,
    add_zero]
  rfl

end Gen

/-! ## 2. IN-C at J -/

/-- IN-C's slot geometry (`incSched`'s `(main, ext, degree)`). -/
theorem incBp_slots (Vi : IncV) (cx : IncCtx) : (Vi.bp cx).geom.slots
    = [(clog2 Vi.pub.inEpWords, 1, 3), (Vi.pub.tiLog, 1, 4), (Vi.pub.vocLog, 1, 4), (Vi.pub.lt, 1, 2)] := rfl

theorem incBp_draws (Vi : IncV) (cx : IncCtx) : (Vi.bp cx).draws = incDraws Vi.pub := rfl

/-- IN-C's draws at J. -/
def drIJ : ℕ → ℕ
  | 0 => 8
  | 1 => 17
  | 2 => 20
  | _ => 0

section InC

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
  (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- **IN-C's slots-and-define count at J is `267`** (slots `177`, defines `90`). -/
theorem ndI_J (Vi : IncV) (cx : IncCtx) (hP : StgSame P0 (Vi.bp cx)) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hlt : Vi.pub.lt = 12) :
    ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ sshDgI i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i)) = 267 := by
  have hsl : P0.geom.slots = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] := by
    rw [hP.2, incBp_slots, hlw8, hti, hvoc, hlt]
  have hdr : P0.draws = drIJ := by
    rw [hP.1, incBp_draws]
    funext k
    rcases k with _ | _ | _ | k
    · exact hlw8
    · show Vi.pub.tiLog + 4 + 1 = 17
      rw [hti]
    · show Vi.pub.vocLog + 2 + 1 = 20
      rw [hvoc]
    · rfl
  rw [ndSD_eq]
  simp only [stgDrawing, stgN, Block.slotShape, hsl, hdr]
  decide

/-- **IN-C's slots-and-define count is at most `2^20`** (the reduction lane's zero-event cost assumption). -/
theorem ndI_J_le (Vi : IncV) (cx : IncCtx) (hP : StgSame P0 (Vi.bp cx)) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hlt : Vi.pub.lt = 12) :
    ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ sshDgI i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i)) ≤ 2 ^ 20 := by
  rw [ndI_J kS domain hs hL P0 m hdrLen hostOf Φ F Vi cx hP hlw8 hti hvoc hlt]
  norm_num

end InC

/-! ## 3. OUT-C at J -/

/-- OUT-C's slot geometry (`outcSched`'s `(main, ext, degree)`). -/
theorem outcBp_slots (Vo : OutcV) : Vo.bp.geom.slots
    = [(Vo.pub.dBits, 1, 2), (Vo.pub.ldo, 1, 4), (OutcPub.toLog, 1, 3), (Vo.pub.dBits, 1, 2), (Vo.pub.llo, 1, 4),
      (Vo.pub.ldo, 1, 5), (Vo.pub.ltab, 1, 3), (Vo.pub.lt, 1, 2)] := rfl

theorem outcBp_draws (Vo : OutcV) : Vo.bp.draws = outcDraws Vo.pub := rfl

/-- OUT-C's draws at J. -/
def drOJ : ℕ → ℕ
  | 0 => 12
  | 2 => 7
  | 4 => 15
  | 5 => 23
  | 6 => 15
  | _ => 0

section OutC

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
  (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- **OUT-C's slots-and-define count at J is `666`** (slots `292`, defines `374`). -/
theorem ndO_J (Vo : OutcV) (hP : StgSame P0 Vo.bp) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hlt : Vo.pub.lt = 12) :
    ∑ i ∈ Finset.range 2, (sqND (sdSx kS domain hs hL P0 m hdrLen Φ sshDgO i)
      + slotsND (sdSc kS domain hs hL P0 m hdrLen hostOf F i)) = 666 := by
  have hsl : P0.geom.slots
      = [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] := by
    rw [hP.2, outcBp_slots, hdB, hllo, hldo, hltab, hlt]
    rfl
  have hdr : P0.draws = drOJ := by
    rw [hP.1, outcBp_draws]
    funext k
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · exact hdB
    · rfl
    · rfl
    · rfl
    · show Vo.pub.llo + 2 + 1 = 15
      rw [hllo]
    · show Vo.pub.ldo + 10 + 1 = 23
      rw [hldo]
    · show Vo.pub.ltab + 2 + 1 = 15
      rw [hltab]
    · rfl
  rw [ndSD_eq]
  simp only [stgDrawing, stgN, Block.slotShape, hsl, hdr]
  decide

end OutC

/-! ## 4. `hRbud` at J's counts -/

/-- **`hRbud` at J**: every window's closed potential, at the stage counts `267` and `666`, within `budNC`. -/
theorem hRbudJ_J : ∀ w, bRJ 267 666 w ≤ (budNC w : ℝ≥0∞) * uJ :=
  hRbudJ 267 666 (by norm_num) (by norm_num)

/-! ## Non-vacuity -/

/-- A stage's count from its slot triples, draws and escape counts (the right side of `ndSD_eq`). -/
def ndOf (sl : List (ℕ × ℕ × ℕ)) (dr dg : ℕ → ℕ) : ℕ :=
  ((List.range sl.length).map (fun k =>
    ((sl.getD k (0, 0, 0)).1 + (sl.getD k (0, 0, 0)).2.1) * (sl.getD k (0, 0, 0)).2.2)).sum
  + (((List.range sl.length).filter (fun k => decide (0 < dr k))).map (fun k => dr k * dg k)).sum

/-- IN-C's draws at `vocLog = 18`. -/
def drI18 : ℕ → ℕ
  | 0 => 8
  | 1 => 17
  | 2 => 21
  | _ => 0

/-- The IN-C count's closed form at J's numbers. -/
theorem fxNd : ndOf [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] drIJ sshDgI = 267 := by decide

/-- **Failure fixture**: at `vocLog = 18` the IN-C count is `273`, not `267`. -/
theorem fxNd_fail : ¬ (ndOf [(8, 1, 3), (12, 1, 4), (18, 1, 4), (12, 1, 2)] drI18 sshDgI = 267) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ndOf [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] drIJ sshDgI = 267
  honestAccepts _ := ¬ (ndOf [(8, 1, 3), (12, 1, 4), (18, 1, 4), (12, 1, 2)] drI18 sshDgI = 267)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxNd, fxNd_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.NdJ
