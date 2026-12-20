import ZK60Formal.Lib.SegmentRun.JHonest.TowerNtt
import CpuNttTwiddlesBridge
import CpuNttWidthPassBridge
import CpuNttScatterBridge

set_option maxHeartbeats 70000
set_option Elab.async false

namespace CpuNttStageStep

open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (evalRadix)
open ZK60.Lib.SegmentRun.JHonest.TowerNtt (evalRadix_succ powPushRun powPushRun_spec twoAdicRoot_toGF)
open CpuNttScatter (reverseIndex)
open private vget canonicalArray from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private reverseIndex_succ from CpuNttScatterBridge

/-- A width-`2^s` group reads coefficients with one fixed reversed low-bit suffix.
    The full row has log `s + d`. -/
def groupCoefficients (source : List Fp) (s d group : Nat) : Array Fp :=
  ((List.range (2 ^ s)).map (fun j => source[reverseIndex d group + 2 ^ d * j]!)).toArray

/-- After the width-`2^s` stage, the groups are natural-order radix transforms
    of the subsequences selected by the `d` remaining row bits. -/
def StageInvariant (source : List Fp) (s d : Nat) (groups : Nat → List Fp) : Prop :=
  ∀ group < 2 ^ d,
    groups group = (evalRadix s (twoAdicRoot s) (groupCoefficients source s d group)).toList

/-- Apply the checked butterfly model to adjacent complete groups. Local offset is zero. -/
def nextGroups (groups : Nat → List Fp) (twiddles : List Fp) (stride group : Nat) : List Fp :=
  let pass := CpuNttWidthPass.passSpec (groups (2 * group)) (groups (2 * group + 1)) twiddles stride 0
  pass.1 ++ pass.2

private theorem read_range (f : Nat → Fp) (n j : Nat) (hj : j < n) :
    vget ((List.range n).map f).toArray j = f j := by
  unfold vget
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem read_toList (row : Array Fp) (j : Nat) :
    row.toList[j]! = vget row j := by
  simp [vget, getElem!_def, Array.getElem?_toList]
  rfl

private theorem child_address (d b e : Nat) (he : e < 2) :
    reverseIndex (d + 1) (2 * b + e) = e * 2 ^ d + reverseIndex d b := by
  rw [reverseIndex_succ, show (2 * b + e) % 2 = e by omega,
    show (2 * b + e) / 2 = b by omega]

private theorem group_split (source : List Fp) (s d b e : Nat) (he : e < 2) :
    ((List.range (2 ^ s)).map
      (fun j => vget (groupCoefficients source (s + 1) d b) (2 * j + e))).toArray =
      groupCoefficients source s (d + 1) (2 * b + e) := by
  unfold groupCoefficients
  congr 1
  apply List.map_congr_left
  intro j hj
  have bound : j < 2 ^ s := List.mem_range.mp hj
  have childBound : 2 * j + e < 2 ^ (s + 1) := by rw [pow_succ]; omega
  rw [read_range _ _ _ childBound, child_address d b e he, pow_succ]
  congr 1
  ring

private theorem root_power {small big : Nat} (within : small ≤ big) (bounded : big ≤ 32) :
    rootGF big ^ (2 ^ (big - small)) = rootGF small := by
  unfold rootGF
  rw [← pow_mul, gP_div_two_pow bounded, gP_div_two_pow (le_trans within bounded)]
  congr 1
  calc
    (2 ^ (32 - big) * 4294967295) * 2 ^ (big - small) =
        (2 ^ (32 - big) * 2 ^ (big - small)) * 4294967295 := by ac_rfl
    _ = 2 ^ (32 - small) * 4294967295 := by
      rw [← pow_add, show 32 - big + (big - small) = 32 - small by omega]

private theorem stage_root_square (s : Nat) (bounded : s + 1 ≤ 32) :
    (twoAdicRoot (s + 1)).mul (twoAdicRoot (s + 1)) = twoAdicRoot s := by
  apply Fp.toGF_injective (Fp.mul_canon _ _) (Fp.pow_canon _ _)
  change ((twoAdicRoot (s + 1)).mul (twoAdicRoot (s + 1))).toGF = (twoAdicRoot s).toGF
  rw [Fp.toGF_mul, twoAdicRoot_toGF bounded, twoAdicRoot_toGF (by omega : s ≤ 32), ← sq]
  simpa using root_power (small := s) (big := s + 1) (by omega) bounded

private theorem radix_size (s : Nat) (root : Fp) (row : Array Fp) :
    (evalRadix s root row).size = 2 ^ s := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [evalRadix_succ, pow_succ]
    simp
    omega

private theorem stage_domain (maxLog s : Nat) (within : s + 1 ≤ maxLog) :
    2 ^ maxLog = 2 ^ (s + 1) * 2 ^ (maxLog - (s + 1)) := by
  rw [← pow_add, show s + 1 + (maxLog - (s + 1)) = maxLog by omega]

private theorem stride_div (maxLog s : Nat) (within : s + 1 ≤ maxLog) :
    2 ^ (maxLog - (s + 1)) = 2 ^ maxLog / 2 ^ (s + 1) := by
  have h := stage_domain maxLog s within
  conv_rhs => rw [h]
  rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem twiddle_at (tw : List Fp) (maxLog index : Nat)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j))
    (bound : index < max 1 (2 ^ maxLog / 2)) :
    tw[index]!.toGF = rootGF maxLog ^ index := by
  have len : tw.length = max 1 (2 ^ maxLog / 2) := by
    simpa using congrArg List.length contents
  have inTw : index < tw.length := by simpa only [len] using bound
  have entry := congrArg (fun xs : List GF => xs[index]?) contents
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem inTw,
    List.getElem?_range bound] at entry
  simpa [getElem!_def, List.getElem?_eq_getElem inTw] using entry

private theorem strided_twiddle (tw : List Fp) (s maxLog j : Nat) (within : s + 1 ≤ maxLog)
    (bounded : maxLog ≤ 32) (hj : j < 2 ^ s)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun i => rootGF maxLog ^ i)) :
    tw[j * 2 ^ (maxLog - (s + 1))]!.toGF = (twoAdicRoot (s + 1)).toGF ^ j := by
  let stride := 2 ^ (maxLog - (s + 1))
  have geometry : 2 ^ maxLog / 2 = 2 ^ s * stride := by
    have h := stage_domain maxLog s within
    rw [h, pow_succ, show (2 ^ s * 2) * 2 ^ (maxLog - (s + 1)) = (2 ^ s * stride) * 2 by
      unfold stride; ring]
    simp
  have address : j * stride < max 1 (2 ^ maxLog / 2) := by
    rw [geometry]
    have window := CpuNttWidthPass.twiddle_window_fits (2 ^ s) stride 0 (2 ^ s)
      (Nat.two_pow_pos _) (by simp) j hj
    exact lt_of_lt_of_le (by simpa only [Nat.zero_add] using window) (Nat.le_max_right _ _)
  change tw[j * stride]!.toGF = _
  rw [twiddle_at tw maxLog _ contents address, twoAdicRoot_toGF (by omega : s + 1 ≤ 32),
    Nat.mul_comm j stride, pow_mul]
  change (rootGF maxLog ^ (2 ^ (maxLog - (s + 1)))) ^ j = _
  rw [root_power within bounded]

private theorem weighted_terms (s : Nat) (w : Fp) (hi : Array Fp)
    (j : Nat) (hj : j < 2 ^ s) (twiddle : Fp) (twiddleVal : twiddle.toGF = w.toGF ^ j) :
    (vget hi j).mul twiddle = vget (powPushRun w (vget hi) (2 ^ s)).2 j := by
  let terms := (powPushRun w (vget hi) (2 ^ s)).2
  obtain ⟨_, nTerms, canonical, termGF⟩ := powPushRun_spec w (vget hi) (2 ^ s)
  have termBound : j < terms.size := by
    change j < (powPushRun w (vget hi) (2 ^ s)).2.size
    rwa [nTerms]
  have termCanon : (vget terms j).Canon := by
    change (terms[j]?.getD Fp.zero).Canon
    rw [Array.getElem?_eq_getElem termBound]
    exact canonical _ (Array.getElem_mem _)
  change (vget hi j).mul twiddle = vget terms j
  apply Fp.toGF_injective (Fp.mul_canon _ _) termCanon
  rw [Fp.toGF_mul, twiddleVal]
  exact (termGF j hj).symm

private theorem pass_merges (s maxLog : Nat) (within : s + 1 ≤ maxLog) (bounded : maxLog ≤ 32)
    (lo hi : Array Fp) (loSize : lo.size = 2 ^ s) (hiSize : hi.size = 2 ^ s)
    (tw : List Fp)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j)) :
    let pass := CpuNttWidthPass.passSpec lo.toList hi.toList tw (2 ^ maxLog / 2 ^ (s + 1)) 0
    pass.1 ++ pass.2 =
      (List.range (2 ^ s)).map (fun j =>
        (vget lo j).add (vget (powPushRun (twoAdicRoot (s + 1)) (vget hi) (2 ^ s)).2 j)) ++
      (List.range (2 ^ s)).map (fun j =>
        (vget lo j).sub (vget (powPushRun (twoAdicRoot (s + 1)) (vget hi) (2 ^ s)).2 j)) := by
  let stride := 2 ^ (maxLog - (s + 1))
  have weighted (j : Nat) (hj : j < 2 ^ s) :
      (vget hi j).mul tw[j * stride]! =
        vget (powPushRun (twoAdicRoot (s + 1)) (vget hi) (2 ^ s)).2 j :=
    weighted_terms s (twoAdicRoot (s + 1)) hi j hj _ (strided_twiddle tw s maxLog j within bounded hj contents)
  let weightedRow := (powPushRun (twoAdicRoot (s + 1)) (vget hi) (2 ^ s)).2
  have atPair : ∀ j ∈ List.range (2 ^ s),
      CpuNttWidthPass.butterflyAt lo.toList hi.toList tw stride 0 j =
        ((vget lo j).add (vget weightedRow j), (vget lo j).sub (vget weightedRow j)) := by
    intro j hj
    simp only [CpuNttWidthPass.butterflyAt, Nat.zero_add, BatCpuFirstPass.butterfly, read_toList,
      weighted j (List.mem_range.mp hj), weightedRow]
  have lowResult :
      (List.range (2 ^ s)).map (fun j =>
        (CpuNttWidthPass.butterflyAt lo.toList hi.toList tw stride 0 j).1) =
      (List.range (2 ^ s)).map (fun j => (vget lo j).add (vget weightedRow j)) :=
    List.map_congr_left (fun j hj => congrArg Prod.fst (atPair j hj))
  have highResult :
      (List.range (2 ^ s)).map (fun j =>
        (CpuNttWidthPass.butterflyAt lo.toList hi.toList tw stride 0 j).2) =
      (List.range (2 ^ s)).map (fun j => (vget lo j).sub (vget weightedRow j)) :=
    List.map_congr_left (fun j hj => congrArg Prod.snd (atPair j hj))
  have strideEq : stride = 2 ^ maxLog / 2 ^ (s + 1) := stride_div maxLog s within
  rw [← strideEq]
  simp only [CpuNttWidthPass.passSpec, Array.length_toList, loSize, hiSize, min_self, List.map_map]
  exact congrArg₂ List.append lowResult highResult

/-- Lift the named invariant by one serial forward stage. The table can be
    larger than this row, in which case the butterfly uses the shipped stride. -/
theorem stage_step (source : List Fp) (groups : Nat → List Fp) (s d maxLog : Nat)
    (rowFits : s + 1 + d ≤ maxLog) (maxFits : maxLog ≤ 32)
    (tw : List Fp)
    (contents : tw.map Fp.toGF =
      (List.range (max 1 (2 ^ maxLog / 2))).map (fun j => rootGF maxLog ^ j))
    (before : StageInvariant source s (d + 1) groups) :
    StageInvariant source (s + 1) d (nextGroups groups tw (2 ^ maxLog / 2 ^ (s + 1))) := by
  intro b hb
  have blo : 2 * b < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have bhi : 2 * b + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
  unfold nextGroups
  rw [before (2 * b) blo, before (2 * b + 1) bhi]
  have evenSplit :
      ((List.range (2 ^ s)).map (fun j => vget (groupCoefficients source (s + 1) d b) (2 * j))).toArray =
      groupCoefficients source s (d + 1) (2 * b) := by
    simpa only [Nat.add_zero] using group_split source s d b 0 (by decide)
  rw [evalRadix_succ, evenSplit, group_split source s d b 1 (by decide),
    stage_root_square s (by omega)]
  exact pass_merges s maxLog (by omega) maxFits _ _ (radix_size ..) (radix_size ..) tw contents

/-- The extracted twiddle-table result supplies the table condition in `stage_step`. -/
theorem stage_step_with_extracted_twiddles (source : List Fp) (groups : Nat → List Fp)
    (s d : Nat) (maxLog : Aeneas.Std.U32) (rowFits : s + 1 + d ≤ maxLog.val)
    (maxFits : maxLog.val ≤ 32) (platform : maxLog.val < System.Platform.numBits)
    (out : Aeneas.Std.alloc.vec.Vec cpu_ntt_twiddles.Fp)
    (table : cpu_ntt_twiddles.proposed_forward_twiddles maxLog = Aeneas.Std.Result.ok out)
    (before : StageInvariant source s (d + 1) groups) :
    StageInvariant source (s + 1) d
      (nextGroups groups (out.val.map D102.FieldBridge.toExecFp)
        (2 ^ maxLog.val / 2 ^ (s + 1))) := by
  have checked := CpuNttTwiddles.proposed_forward_twiddles_refines maxLog maxFits platform
  rw [table] at checked
  have contents :
      (out.val.map D102.FieldBridge.toExecFp).map Fp.toGF =
        (List.range (max 1 (2 ^ maxLog.val / 2))).map (fun j => rootGF maxLog.val ^ j) := by
    simpa [List.map_map, Function.comp_def, List.range_eq_range'] using checked
  exact stage_step source groups s d maxLog.val rowFits maxFits _ contents before

#print axioms stage_step
#print axioms stage_step_with_extracted_twiddles

private def rowFour : List Fp := [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
private def fourGroups (b : Nat) : List Fp := [[⟨1⟩], [⟨3⟩], [⟨2⟩], [⟨4⟩]][b]!

/-- Row log two with a nonzero input. This checks all groups before and after the stage. -/
theorem width_four_check :
    StageInvariant rowFour 0 2 fourGroups ∧
      StageInvariant rowFour 1 1 (nextGroups fourGroups [Fp.one] 2) ∧
      nextGroups fourGroups [Fp.one] 2 1 = [⟨6⟩, ⟨18446744069414584319⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · intro b bound
    interval_cases b <;> decide
  · intro b bound
    interval_cases b <;> decide
  · decide

private def rowEight : List Fp := [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩]
private def eightGroups (b : Nat) : List Fp :=
  [[⟨1⟩], [⟨5⟩], [⟨3⟩], [⟨7⟩], [⟨2⟩], [⟨6⟩], [⟨4⟩], [⟨8⟩]][b]!

/-- Row log three. The second checked output uses a different bit-reversed suffix. -/
theorem width_eight_check :
    StageInvariant rowEight 0 3 eightGroups ∧
      StageInvariant rowEight 1 2 (nextGroups eightGroups [Fp.one] 4) ∧
      nextGroups eightGroups [Fp.one] 4 2 = [⟨8⟩, ⟨18446744069414584317⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · intro b bound
    interval_cases b <;> decide
  · intro b bound
    interval_cases b <;> decide
  · decide

#print axioms width_four_check
#print axioms width_eight_check

end CpuNttStageStep
