import CpuNttStageStep

set_option maxHeartbeats 70000
set_option Elab.async false

namespace CpuNttAllStages

open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (evalRadix)
open ZK60.Lib.SegmentRun.JHonest.TowerNtt (evalRadix_spec rootGF_half twoAdicRoot_toGF)
open private vget canonicalArray from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open CpuNttScatter (reverseIndex reverseIndex_lt reverseIndex_involutive)
open CpuNttStageStep (StageInvariant groupCoefficients nextGroups stage_step)
open Finset

/-- Dense bit-reversed row. A natural-order coefficient at index `i` goes to
    index `reverseIndex log i`. -/
def scatterDense (source : List Fp) (log : Nat) : List Fp :=
  (List.range (2 ^ log)).map (fun i => source[reverseIndex log i]!)

private theorem scatterDense_read (source : List Fp) (log i : Nat) (hi : i < 2 ^ log) :
    (scatterDense source log)[i]! = source[reverseIndex log i]! := by
  simp [scatterDense, getElem!_def, List.getElem?_map, List.getElem?_range hi]

theorem scatterDense_at (source : List Fp) (log i : Nat) (hi : i < 2 ^ log) :
    (scatterDense source log)[reverseIndex log i]! = source[i]! := by
  rw [scatterDense_read source log _ (reverseIndex_lt log i), reverseIndex_involutive log i hi]

/-- The dense scattered row is the width-one base case of the stage invariant. -/
theorem invariant_base (source : List Fp) (log : Nat) :
    StageInvariant source 0 log (fun b => [(scatterDense source log)[b]!]) := by
  intro b hb
  change [(scatterDense source log)[b]!] = _
  rw [scatterDense_read source log b hb]
  rfl

/-- Run the increasing-width forward passes on an already scattered row. -/
def passes (scattered tw : List Fp) (maxLog : Nat) : Nat → Nat → List Fp
  | 0 => fun b => [scattered[b]!]
  | s + 1 => nextGroups (passes scattered tw maxLog s) tw (2 ^ maxLog / 2 ^ (s + 1))

/-- Forward transform of dense natural-order coefficients to natural-order evaluations. -/
def forward (source tw : List Fp) (log maxLog : Nat) : List Fp :=
  passes (scatterDense source log) tw maxLog log 0

private theorem invariant_at (source tw : List Fp) (log maxLog : Nat)
    (rowFits : log ≤ maxLog) (maxFits : maxLog ≤ 32)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j))
    (s : Nat) (within : s ≤ log) :
    StageInvariant source s (log - s) (passes (scatterDense source log) tw maxLog s) := by
  induction s with
  | zero => simpa only [Nat.sub_zero, passes] using invariant_base source log
  | succ s ih =>
    let d := log - (s + 1)
    have prev : log - s = d + 1 := by omega
    have before := ih (by omega : s ≤ log)
    rw [prev] at before
    exact stage_step source _ s d maxLog (by omega) maxFits tw contents before

private theorem final_coefficients (source : List Fp) (log : Nat) (len : source.length = 2 ^ log) :
    groupCoefficients source log 0 0 = source.toArray := by
  apply Array.toList_inj.mp
  change ((List.range (2 ^ log)).map (fun j => source[reverseIndex 0 0 + 2 ^ 0 * j]!)) = source
  have zeroRev : reverseIndex 0 0 = 0 := by decide
  simp only [zeroRev, pow_zero, Nat.one_mul, Nat.zero_add]
  apply List.ext_getElem?
  intro j
  by_cases bounded : j < source.length
  · rw [List.getElem?_map, List.getElem?_range (by rwa [len] at bounded)]
    simp [getElem!_def, List.getElem?_eq_getElem bounded]
  · have rangeBound : (List.range (2 ^ log)).length ≤ j := by simp; omega
    rw [List.getElem?_map, List.getElem?_eq_none rangeBound, Option.map_none,
      List.getElem?_eq_none (Nat.le_of_not_gt bounded)]

private theorem forward_words (source tw : List Fp) (log maxLog : Nat)
    (len : source.length = 2 ^ log) (rowFits : log ≤ maxLog) (maxFits : maxLog ≤ 32)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j)) :
    forward source tw log maxLog = (evalRadix log (twoAdicRoot log) source.toArray).toList := by
  have final := invariant_at source tw log maxLog rowFits maxFits contents log le_rfl
  rw [Nat.sub_self] at final
  exact (final 0 (by decide)).trans (by rw [final_coefficients source log len])

private theorem read_toList (row : Array Fp) (j : Nat) :
    row.toList[j]! = vget row j := by
  simp [vget, getElem!_def, Array.getElem?_toList]
  rfl

private theorem radix_size (log : Nat) (root : Fp) (row : Array Fp) :
    (evalRadix log root row).size = 2 ^ log := by
  cases log with
  | zero => rfl
  | succ s =>
    rw [ZK60.Lib.SegmentRun.JHonest.TowerNtt.evalRadix_succ, pow_succ]
    simp
    omega

/-- A dense row of canonical coefficients yields all its polynomial evaluations, in order. -/
theorem forward_evaluates (source tw : List Fp) (log maxLog : Nat)
    (len : source.length = 2 ^ log) (rowFits : log ≤ maxLog) (maxFits : maxLog ≤ 32)
    (canonical : ∀ coefficient ∈ source, coefficient.Canon)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j)) :
    (forward source tw log maxLog).length = 2 ^ log ∧
      ∀ i < 2 ^ log, (forward source tw log maxLog)[i]!.toGF =
        ∑ j ∈ Finset.range (2 ^ log), source[j]!.toGF * (rootGF log ^ i) ^ j := by
  rw [forward_words source tw log maxLog len rowFits maxFits contents]
  refine ⟨by simp only [Array.length_toList, radix_size], ?_⟩
  intro i hi
  have logFits : log ≤ 32 := le_trans rowFits maxFits
  have arrayCanonical : canonicalArray source.toArray := by
    intro coefficient mem
    exact canonical coefficient (List.mem_toArray.mp mem)
  have halfRoot (hl : 1 ≤ log) : (twoAdicRoot log).toGF ^ (2 ^ (log - 1)) = -1 := by
    rw [twoAdicRoot_toGF logFits]
    exact rootGF_half hl logFits
  rw [read_toList, evalRadix_spec log (twoAdicRoot log) source.toArray arrayCanonical halfRoot i hi,
    twoAdicRoot_toGF logFits]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← pow_mul]
  have jBound : j < source.length := by rw [len]; exact Finset.mem_range.mp hj
  simp only [vget, getElem!_def, List.getElem?_toArray, List.getElem?_eq_getElem jBound]
  rfl

/-- The forward table for a four-point transform. -/
private def twiddlesFour : List Fp := [⟨1⟩, ⟨281474976710656⟩]

/-- The forward table for an eight-point transform. -/
private def twiddlesEight : List Fp :=
  [⟨1⟩, ⟨18446744069397807105⟩, ⟨281474976710656⟩, ⟨18446742969902956801⟩]

set_option maxRecDepth 4096 in
theorem row_four_evaluations :
    forward [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] twiddlesFour 2 2 =
      [⟨10⟩, ⟨18446181119461163007⟩, ⟨18446744069414584319⟩, ⟨562949953421310⟩] := by
  decide

set_option maxRecDepth 4096 in
theorem row_eight_evaluations :
    forward [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩] twiddlesEight 3 3 =
      [⟨36⟩, ⟨18445622567621360637⟩, ⟨18445618169507741693⟩, ⟨1130298020461564⟩,
        ⟨18446744069414584317⟩, ⟨18445613771394122749⟩, ⟨1125899906842620⟩, ⟨1121501793223676⟩] := by
  decide

#print axioms scatterDense_at
#print axioms invariant_base
#print axioms forward_evaluates
#print axioms row_four_evaluations
#print axioms row_eight_evaluations

end CpuNttAllStages
