import TowerWireFirstDecodeFactor
import TowerWireSuffix
import TowerWireLength

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

def towerOf (tower : tower_first.First × tower_wire.Tail) : FirstRungP × LaterTail :=
  (firstOf tower.1, tailOf tower.2)

def envelopeEndNative (first : tower_first.First) (tail : tower_wire.Tail) (rest : Slice U8) :
    Result (core.result.Result (tower_first.First × tower_wire.Tail) frontier_read.Refusal) := do
  let empty ← core.slice.Slice.is_empty rest
  if empty then ok (.Ok (first, tail)) else ok (.Err .PayloadExtent)

theorem envelope_end_refines (first : tower_first.First) (tail : tower_wire.Tail) (rest : Slice U8) :
    ValueRefines (envelopeEndNative first tail rest) towerOf
      (if toExecBytes rest.val = [] then some (firstOf first, tailOf tail) else none) := by
  by_cases empty : toExecBytes rest.val = []
  · simp only [envelopeEndNative, FrontierPayload.slice_empty_refines, empty,
      List.isEmpty_nil, bind_ok, ↓reduceIte]
    exact value_pure (first, tail) towerOf
  · have test := List.isEmpty_eq_false_iff.mpr empty
    simp only [envelopeEndNative, FrontierPayload.slice_empty_refines, test, bind_ok,
      Bool.false_eq_true, empty, ↓reduceIte]
    exact value_refused .PayloadExtent towerOf

def envelopeNative
    (firstDecode : Slice U8 → Result (core.result.Result tower_first.First frontier_read.Refusal))
    (g : tower_wire.LaterGeometry) (wire : Slice U8) :=
  bindValue (tower_read.magic wire (Array.make 8#usize
    [72#u8, 76#u8, 66#u8, 54#u8, 66#u8, 84#u8, 48#u8, 49#u8])) fun rest =>
    bindValue (tower_read.u32_length rest) fun lengthCut =>
      bindValue (frontier_read.take lengthCut.2 lengthCut.1) fun firstCut =>
        bindValue (firstDecode firstCut.1) fun first =>
          bindValue (tower_wire.tail g firstCut.2) fun tailCut =>
            envelopeEndNative first tailCut.1 tailCut.2

def envelopeModel (G : LaterGeo) (firstDecode : List UInt8 → Option FirstRungP)
    (bytes : List UInt8) : Option (FirstRungP × LaterTail) := do
  let rest ← magicModel towerMagic bytes
  let (count, rest) ← rdU32 rest
  let (firstBytes, rest) ← rdTake count rest
  let first ← firstDecode firstBytes
  let (tail, rest) ← rdTail G rest
  if rest = [] then some (first, tail) else none

theorem envelope_model_eq (G : LaterGeo) (firstDecode : List UInt8 → Option FirstRungP)
    (bytes : List UInt8) : envelopeModel G firstDecode bytes = decodeTower G firstDecode bytes := by
  unfold envelopeModel decodeTower magicModel
  simp only [Bind.bind, Option.bind]
  cases versionCut : rdTake 8 bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨version, rest⟩
    by_cases same : version = towerMagic
    · simp only [same, ↓reduceIte, Option.bind_some]
      cases lengthCut : rdU32 rest with
      | none => rfl
      | some pair =>
        rcases pair with ⟨count, rest⟩
        dsimp only
        cases firstCut : rdTake count rest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨firstBytes, rest⟩
          dsimp only
          cases firstRun : firstDecode firstBytes with
          | none => rfl
          | some first =>
            dsimp only
            cases tailCut : rdTail G rest with
            | none => rfl
            | some pair =>
              rcases pair with ⟨tail, rest⟩
              cases rest <;> simp
    · simp only [same, ↓reduceIte, Option.bind_none]

theorem envelope_refines
    (firstDecode : Slice U8 → Result (core.result.Result tower_first.First frontier_read.Refusal))
    (modelFirst : List UInt8 → Option FirstRungP)
    (firstLaw : ∀ wire, ValueRefines (firstDecode wire) firstOf (modelFirst (toExecBytes wire.val)))
    (g : tower_wire.LaterGeometry) (G : LaterGeo)
    (tailLaw : ReaderRefines (tower_wire.tail g) tailOf (rdTail G)) (wire : Slice U8) :
    ValueRefines (envelopeNative firstDecode g wire) towerOf
      (decodeTower G modelFirst (toExecBytes wire.val)) := by
  rw [← envelope_model_eq]
  unfold envelopeNative envelopeModel
  refine bind_value_refines _ _ (fun bytes : Slice U8 => toExecBytes bytes.val) towerOf _
    (fun rest => do
      let (count, rest) ← rdU32 rest
      let (firstBytes, rest) ← rdTake count rest
      let first ← modelFirst firstBytes
      let (tail, rest) ← rdTail G rest
      if rest = [] then some (first, tail) else none) ?_ ?_
  · let expected : Array U8 8#usize := Array.make 8#usize
      [72#u8, 76#u8, 66#u8, 54#u8, 66#u8, 84#u8, 48#u8, 49#u8]
    have expectedValue : toExecBytes expected.val = towerMagic := by decide +kernel
    obtain ⟨out, ran, same⟩ := magic_refines wire expected
    refine ⟨out, ?_, ?_⟩
    · simpa only [expected] using ran
    · simpa only [expectedValue] using same
  · intro rest
    refine bind_value_refines _ _
      (fun pair : Usize × Slice U8 => (pair.1.val, toExecBytes pair.2.val)) towerOf _
      (fun lengthCut => do
        let (firstBytes, rest) ← rdTake lengthCut.1 lengthCut.2
        let first ← modelFirst firstBytes
        let (tail, rest) ← rdTail G rest
        if rest = [] then some (first, tail) else none) (u32_length_refines rest) ?_
    intro lengthCut
    rcases lengthCut with ⟨count, rest⟩
    refine bind_value_refines _ _
      (fun pair : Slice U8 × Slice U8 => (toExecBytes pair.1.val, toExecBytes pair.2.val)) towerOf _
      (fun firstCut => do
        let first ← modelFirst firstCut.1
        let (tail, rest) ← rdTail G firstCut.2
        if rest = [] then some (first, tail) else none) (take_refines rest count) ?_
    intro firstCut
    rcases firstCut with ⟨firstBytes, rest⟩
    refine bind_value_refines _ _ firstOf towerOf _ (fun first => do
      let (tail, rest) ← rdTail G (toExecBytes rest.val)
      if rest = [] then some (first, tail) else none) (firstLaw firstBytes) ?_
    intro first
    refine bind_value_refines _ _
      (fun pair : tower_wire.Tail × Slice U8 => (tailOf pair.1, toExecBytes pair.2.val)) towerOf _
      (fun tailCut => if tailCut.2 = [] then some (firstOf first, tailCut.1) else none)
      (tailLaw rest) ?_
    intro tailCut
    exact envelope_end_refines first tailCut.1 tailCut.2

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.envelope_end_refines
#print axioms SlotVerify.TowerWire.envelope_model_eq
#print axioms SlotVerify.TowerWire.envelope_refines
