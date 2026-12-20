import TowerBatchAdmissible
import TowerFirstWeightModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 128

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp WTerm Batch generatorWeights eqW addTerms addPrefix maskTargetAdd)
open SlotVerify (modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

def outgoingView (r : core.result.Result first_bat.OutgoingBatch first_bat.Refusal) : Option Batch :=
  match r with
  | .Err _ => none
  | .Ok b => some ⟨b.rows.val, b.width.val, b.weights.val.map toWord, toWord b.target, modelTr b.tr, b.allow_zero⟩

def scaledTerms (point : List Fp2) (scale : Fp2) (weighted : List WTerm) : List WTerm :=
  weighted.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1,
    (scale.mul t.2.2.2.2).mul (eqW point t.1))

def weightSuffix (source next : Shp) (maskWords maxLog : Nat) (samples : List Draw)
    (point : List Fp2) (weighted : List WTerm) (scalar epsilon target : Fp2) (t : Tr) (allow : Bool) :
    Option Batch :=
  (generatorWeights maxLog source maskWords next samples).map fun w =>
    let amounts := scaledTerms point (scalar.mul epsilon) weighted
    let data := addTerms (w.take source.width) amounts ++ w.drop source.width
    ⟨next.rows, next.width, data.take (source.width + source.pads) ++
      addPrefix (data.drop (source.width + source.pads)) (maskTargetAdd point scalar), target, t, allow⟩


end TowerBatch
