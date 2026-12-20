import SlotCaptureGeometry
import SlotAccumulator

set_option autoImplicit false

namespace SlotVerify.Capture

open Aeneas.Std slot_ir_eval
open ZK60.Exec.Block (BlockParams SlotKind slotShape)
open SlotVerify.Accumulate (ClaimTablesFit FunctionalFits ScheduleFits WeightBounds nativeRowLog)

structure ClaimExtent where
  endpoint : Bool
  offsets : List Nat
  logSize : Nat
  coords : List (Option Nat)
  maskRow : Nat
  extensionRound : Nat
  deriving DecidableEq, Repr

def claimExtent (t : accumulator.PrivateTable) : ClaimExtent :=
  ⟨match t.commitment with
    | .Input | .Output => true
    | .A | .H => false,
   t.slices.val.map fun p => p.1.val, t.log_size.val, t.point.val.map (fun
     | .Challenge i | .Complement i => some i.val
     | .Fixed _ => none), t.mask_row.val, t.extension_round.val⟩

def claimRowLog (claim : ClaimExtent) (columns endpoint : Nat) : Nat :=
  if claim.endpoint then endpoint else columns

def claimOffset (claim : ClaimExtent) (rowLog : Nat) : Nat :=
  if claim.logSize < rowLog then claim.offsets.headD 0 % 2 ^ rowLog else 0

def coordinateOk (main : Nat) : Option Nat → Prop
  | some i => i < main
  | none => True

instance (main : Nat) (coord : Option Nat) : Decidable (coordinateOk main coord) := by
  cases coord <;> unfold coordinateOk <;> infer_instance

def ClaimExtent.valid (claim : ClaimExtent) (main extension columns endpoint : Nat) : Prop :=
  let rowLog := claimRowLog claim columns endpoint
  claim.coords.length = claim.logSize ∧
  (∀ coord ∈ claim.coords, coordinateOk main coord) ∧
  claim.extensionRound < extension ∧
  rowLog < 32 ∧
  (claim.logSize < rowLog → 0 < claim.offsets.length) ∧
  claim.offsets.length + 2 ≤ sizeFloor ∧
  (claim.maskRow + 1) * 2 ^ rowLog + claimOffset claim rowLog ≤ sizeFloor

instance (c : ClaimExtent) (n e col ep : Nat) : Decidable (c.valid n e col ep) := by
  unfold ClaimExtent.valid
  infer_instance

def claimExtents (xs : Slice accumulator.PrivateTable) : List ClaimExtent := xs.val.map claimExtent

def AccBounds (g : Geometry) (claims : List ClaimExtent) (columns endpoint : Nat) : Prop :=
  claims.length = privateCount g ∧
  (∀ c ∈ claims, c.valid g.main g.extension columns endpoint) ∧
  (g.main + g.extension) * g.degree + 2 ≤ sizeFloor ∧
  1 ≤ g.main + g.extension ∧ g.main + g.extension < 64 ∧
  g.hosts.length + 1 ≤ sizeFloor

instance (g : Geometry) (cs : List ClaimExtent) (col ep : Nat) : Decidable (AccBounds g cs col ep) := by
  unfold AccBounds
  infer_instance

private theorem coordinate_refines (rho : Slice field.Fp2) (c : accumulator.Coordinate) (main : Nat)
    (rhoSize : rho.length = main)
    (h : coordinateOk main (match c with | .Challenge i | .Complement i => some i.val | .Fixed _ => none)) :
    SlotVerify.Accumulate.CoordinateFits rho c := by
  cases c <;> simpa [coordinateOk, SlotVerify.Accumulate.CoordinateFits, rhoSize] using h

theorem claimTablesFit_of_capture (P : BlockParams) (schedule : accumulator.Schedule)
    (tables : Slice accumulator.PrivateTable) (rho es terms : Slice field.Fp2)
    (g : Geometry) (cs : List ClaimExtent) (columns endpoint : Nat)
    (captures : claimExtents tables = cs) (valid : AccBounds g cs columns endpoint)
    (rowColumns : schedule.log_columns.val = columns) (rowEndpoint : schedule.endpoint_log.val = endpoint)
    (modelColumns : P.logCols = columns) (modelEndpoint : P.endpointLogN = endpoint)
    (rhoSize : rho.length = g.main) (esSize : es.length = g.extension)
    (termSize : terms.length = privateCount g) :
    ClaimTablesFit P schedule tables rho es terms := by
  have count : tables.length = privateCount g := by
    rw [← valid.1, ← captures]
    simp [claimExtents, Slice.length]
  have forTable : ∀ t ∈ tables.val, (claimExtent t).valid g.main g.extension columns endpoint := by
    intro t ht
    exact valid.2.1 _ (captures ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine ⟨termSize.trans count.symm, rowColumns.trans modelColumns.symm, rowEndpoint.trans modelEndpoint.symm,
    ?_, ?_, ?_⟩
  · intro t ht
    have hh := (forTable t ht)
    refine ⟨?_, ?_⟩
    · simpa only [claimExtent, List.length_map, alloc.vec.Vec.length] using hh.1
    · intro coord hc
      exact coordinate_refines rho coord _ rhoSize (hh.2.1 _ (List.mem_map.mpr ⟨coord, hc, rfl⟩))
  · intro t ht
    rw [esSize]
    exact (forTable t ht).2.2.1
  · intro t ht
    have h := (forTable t ht).2.2.2
    have row : (nativeRowLog schedule t.commitment).val = claimRowLog (claimExtent t) columns endpoint := by
      cases h : t.commitment <;> simp [nativeRowLog, claimExtent, claimRowLog, h, rowColumns, rowEndpoint]
    have width : 32 ≤ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    refine ⟨by rw [row]; exact h.1.trans_le width, ?_, ?_, ?_⟩
    · intro lt
      rw [row] at lt
      simpa only [claimExtent, List.length_map, alloc.vec.Vec.length] using h.2.1 lt
    · simpa only [claimExtent, List.length_map, alloc.vec.Vec.length] using h.2.2.1.trans sizeFloor_le
    · have offs : (claimExtent t).offsets.headD 0 =
          (t.slices.val.headD (0#usize, field.Fp2.ZERO)).1.val := by
        cases hs : t.slices.val <;> simp [claimExtent, hs]
      let native := (nativeRowLog schedule t.commitment).val
      change (t.mask_row.val + 1) * 2 ^ native +
        (if t.log_size.val < native then
          (t.slices.val.headD (0#usize, field.Fp2.ZERO)).1.val % 2 ^ native else 0) ≤ Usize.max
      have nativeRow : native = _ := row
      rw [nativeRow]
      have offset := h.2.2.2
      rw [claimOffset, offs] at offset
      exact offset.trans sizeFloor_le

theorem captured_weight_bound (g : Geometry) (cs : List ClaimExtent) (columns endpoint : Nat)
    (native : accumulator.SlotShape)
    (snapshot : SlotVerify.Accumulate.modelShape native = (g.main, g.extension, g.degree))
    (valid : AccBounds g cs columns endpoint) : WeightBounds native := by
  have hn := congrArg Prod.fst snapshot
  have he := congrArg (fun t : Nat × Nat × Nat => t.2.1) snapshot
  have hd := congrArg (fun t : Nat × Nat × Nat => t.2.2) snapshot
  simp only [SlotVerify.Accumulate.modelShape] at hn he hd
  exact ⟨by rw [hn, he]; exact valid.2.2.2.1,
    by rw [hn, he]; exact valid.2.2.2.2.1,
    by rw [hn, he, hd]; exact valid.2.2.1.trans sizeFloor_le⟩

theorem functionalFits_of_capture (P : BlockParams) (schedule : accumulator.Schedule)
    (acc : accumulator.Accumulator) (slot : Usize) (hosts : Slice (Usize × field.Fp2)) (full : Slice field.Fp2)
    (g : Geometry) (cs : List ClaimExtent) (columns endpoint : Nat)
    (verified : g.valid slot.val) (accBounds : AccBounds g cs columns endpoint)
    (scheduleFits : ScheduleFits P schedule) (scheduled : slot.val < schedule.shape.length)
    (shape : slotShape P slot.val = (g.main, g.extension, g.degree))
    (observedHosts : hosts.val.map (fun h => h.1.val) = g.hosts)
    (priorCount : acc.challenges.length = slot.val) (fullLength : full.length = g.main + g.extension)
    (ordinaryRoom : acc.functionals.length + 2 ≤ Usize.max)
    (hostRoom : acc.host_functionals.length + 1 ≤ Usize.max) :
    FunctionalFits P schedule acc slot hosts full := by
  refine ⟨scheduleFits, scheduled, ?_, ?_, ?_, ordinaryRoom, hostRoom⟩
  · intro host mem
    have hmem : host.1.val ∈ g.hosts := by rw [← observedHosts]; exact List.mem_map.mpr ⟨host, mem, rfl⟩
    have earlier := verified.2.2.2.2.1 _ hmem
    exact ⟨earlier.trans scheduled, by simpa only [priorCount] using earlier⟩
  · have hf := congrArg List.length observedHosts
    simp only [List.length_map] at hf
    change hosts.val.length + 1 ≤ Usize.max
    rw [hf]
    exact accBounds.2.2.2.2.2.trans sizeFloor_le
  · rw [shape, fullLength]
    exact accBounds.2.2.1.trans sizeFloor_le

end SlotVerify.Capture
