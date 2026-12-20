import TowerWirePayloadCuts

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (MTag)

def firstHeaderNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (wire : Slice U8) :
    Result (core.result.Result tower_first.First frontier_read.Refusal) := do
  let headerLength ← g.a.count * 8#usize
  bindValue (frontier_read.take wire headerLength) fun headerCut =>
    bindValue (tower_read.many
      tower_read.IndexReader.Insts.Slot_ir_evalTower_readReaderUsize
      ⟨g.a.depth⟩ headerCut.1 g.a.count) fun positionsCut => do
        let empty ← core.slice.Slice.is_empty positionsCut.2
        if empty then
          firstPayloadNative step hash g aTag hTag aRoot hRoot root
            fold positionsCut.1 headerCut.1 headerCut.2
        else ok (.Err .PayloadExtent)

def firstReadNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot : Array U8 32#usize)
    (wire : Slice U8) : Result (core.result.Result tower_first.First frontier_read.Refusal) :=
  if g.a.count != g.h.count then ok (.Err .Geometry) else
    bindValue (tower_read.magic wire (Array.make 8#usize
      [72#u8, 76#u8, 66#u8, 54#u8, 66#u8, 70#u8, 48#u8, 49#u8])) fun rest =>
      bindValue (frontier_read.digest rest) fun rootCut =>
        bindValue (tower_read.fold rootCut.2 g.rounds) fun foldCut =>
          firstHeaderNative step hash g aTag hTag aRoot hRoot rootCut.1 foldCut.1 foldCut.2

theorem first_decode_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot : Array U8 32#usize)
    (wire : Slice U8) :
    tower_first.decode step hash g (aTag.leaf.map ofExecDig) (aTag.node.map ofExecDig)
      (hTag.leaf.map ofExecDig) (hTag.node.map ofExecDig) aRoot hRoot wire =
      firstReadNative step hash g aTag hTag aRoot hRoot wire := by
  simp only [tower_first.decode, firstReadNative, firstHeaderNative, firstPayloadNative, firstPayloadEndNative,
    firstExpandedNative, firstFinishNative, firstEndNative,
    bindValue, ← try_result_eq, uncurry_project]
  split
  · rfl
  ·
    first
    | rfl
    |
      congr 1
      funext version
      cases version with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok value =>
        rename_i rest
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        try
          first
          | rfl
          |
            congr 1
            funext digest
            cases digest with
            | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
            | Ok value =>
              rcases value with ⟨root,rest⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              try
                first
                | rfl
                |
                  congr 1
                  funext fold
                  cases fold with
                  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                  | Ok value =>
                    rcases value with ⟨fold,rest⟩
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    try
                      first
                      | rfl
                      |
                        congr 1
                        funext headerLength
                        first
                        | rfl
                        |
                          congr 1
                          funext header
                          cases header with
                          | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                          | Ok value =>
                            rcases value with ⟨header,rest⟩
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                            try
                              first
                              | rfl
                              |
                                congr 1
                                funext positions
                                cases positions with
                                | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                | Ok value =>
                                  rcases value with ⟨positions,left⟩
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                  try
                                    first
                                    | rfl
                                    |
                                      congr 1
                                      funext indicesEmpty
                                      cases indicesEmpty with
                                      | false => simp only [Bool.false_eq_true, ↓reduceIte]
                                      | true =>
                                        simp only [↓reduceIte]
                                        try
                                          first
                                          | rfl
                                          |
                                            congr 1
                                            funext aLengthResult
                                            cases aLengthResult with
                                            | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                            | Ok value =>
                                              rename_i aLength
                                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                              try
                                                first
                                                | rfl
                                                |
                                                  congr 1
                                                  funext aPayload
                                                  cases aPayload with
                                                  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                  | Ok value =>
                                                    rcases value with ⟨aPayload,rest⟩
                                                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                    try
                                                      first
                                                      | rfl
                                                      |
                                                        congr 1
                                                        funext hLengthResult
                                                        cases hLengthResult with
                                                        | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                        | Ok value =>
                                                          rename_i hLength
                                                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                          try
                                                            first
                                                            | rfl
                                                            |
                                                              congr 1
                                                              funext hPayload
                                                              cases hPayload with
                                                              | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                              | Ok value =>
                                                                rcases value with ⟨hPayload,rest⟩
                                                                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                                try
                                                                  first
                                                                  | rfl
                                                                  |
                                                                    congr 1
                                                                    funext payloadEmpty
                                                                    cases payloadEmpty with
                                                                    | false => simp only [Bool.false_eq_true, ↓reduceIte]
                                                                    | true =>
                                                                      simp only [↓reduceIte]
                                                                      try
                                                                        first
                                                                        | rfl
                                                                        |
                                                                          congr 1
                                                                          funext base
                                                                          first
                                                                          | rfl
                                                                          |
                                                                            congr 1
                                                                            funext aWire
                                                                            first
                                                                            | rfl
                                                                            |
                                                                              congr 1
                                                                              funext hWire
                                                                              first
                                                                              | rfl
                                                                              |
                                                                                congr 1
                                                                                funext expandedA
                                                                                cases expandedA with
                                                                                | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                                                | Ok value =>
                                                                                  rename_i aPlain
                                                                                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                                                  try
                                                                                    first
                                                                                    | rfl
                                                                                    |
                                                                                      congr 1
                                                                                      funext expandedH
                                                                                      cases expandedH with
                                                                                      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                                                      | Ok value =>
                                                                                        rename_i hPlain
                                                                                        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                                                        try
                                                                                          first
                                                                                          | rfl
                                                                                          |
                                                                                            congr 1
                                                                                            funext paired
                                                                                            cases paired with
                                                                                            | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
                                                                                            | Ok value =>
                                                                                              rcases value with ⟨columns,aRest,hRest⟩
                                                                                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                                                                              try
                                                                                                rfl

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_decode_normalized
