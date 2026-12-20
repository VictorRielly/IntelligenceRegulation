import TowerWireRungs

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.B6b.TowerExec

def tailOf (tail : tower_wire.Tail) : LaterTail :=
  ⟨laterOf tail.second, laterOf tail.third, baseOf tail.base⟩

def tailNative (g : tower_wire.LaterGeometry) :=
  bindReader (fun wire => tower_read.later wire g.w2 g.rounds2) fun second =>
    bindReader (fun wire => tower_read.later wire g.w3 g.rounds3) fun third =>
      bindReader (fun wire => tower_read.base wire g.w4 g.message_words g.pad_words) fun base wire =>
        ok (.Ok ((⟨second, third, base⟩ : tower_wire.Tail), wire))

theorem tail_normalized (g : tower_wire.LaterGeometry) : tower_wire.tail g = tailNative g := by
  funext wire
  simp only [tower_wire.tail, tailNative, bindReader, ← try_result_eq, uncurry_project]
  congr 1
  funext secondResult
  cases secondResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨second, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext thirdResult
    cases thirdResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨third, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext baseResult
      cases baseResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok pair =>
        rcases pair with ⟨base, rest⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem tail_refines (g : tower_wire.LaterGeometry) (G : LaterGeo)
    (w2 : colsOf g.w2 = G.w2.cols) (w3 : colsOf g.w3 = G.w3.cols) (w4 : colsOf g.w4 = G.w4.cols)
    (rounds2 : g.rounds2.val = G.w2.rowVars) (rounds3 : g.rounds3.val = G.w3.rowVars)
    (message : g.message_words.val = G.w4.width) (pads : g.pad_words.val = G.w4.pads)
    (depth2 : g.w2.depth.val ≤ 30) (depth3 : g.w3.depth.val ≤ 30) (depth4 : g.w4.depth.val ≤ 30) :
    ReaderRefines (tower_wire.tail g) tailOf (rdTail G) := by
  rw [tail_normalized]
  have composed : ReaderRefines (tailNative g) tailOf (fun bytes => do
      let (second, rest) ← rdLater (colsOf g.w2) g.rounds2.val bytes
      let (third, rest) ← rdLater (colsOf g.w3) g.rounds3.val rest
      let (base, rest) ← rdBase (colsOf g.w4) g.message_words.val g.pad_words.val rest
      some ((⟨second, third, base⟩ : LaterTail), rest)) := by
    unfold tailNative
    refine bind_reader_refines _ _ _ tailOf _ (fun second bytes => do
      let (third, rest) ← rdLater (colsOf g.w3) g.rounds3.val bytes
      let (base, rest) ← rdBase (colsOf g.w4) g.message_words.val g.pad_words.val rest
      some ((⟨second, third, base⟩ : LaterTail), rest)) (later_refines g.w2 g.rounds2 depth2) ?_
    intro second
    refine bind_reader_refines _ _ _ tailOf _ (fun third bytes => do
      let (base, rest) ← rdBase (colsOf g.w4) g.message_words.val g.pad_words.val bytes
      some ((⟨laterOf second, third, base⟩ : LaterTail), rest)) (later_refines g.w3 g.rounds3 depth3) ?_
    intro third
    refine bind_reader_refines _ _ _ tailOf _ (fun base bytes => some ((⟨laterOf second, laterOf third, base⟩ : LaterTail), bytes)) (base_refines g.w4 g.message_words g.pad_words depth4) ?_
    intro base
    exact pure_reader_refines (⟨second, third, base⟩ : tower_wire.Tail) tailOf
  rw [w2, w3, w4, rounds2, rounds3, message, pads] at composed
  convert composed using 1
  funext bytes
  simp only [rdTail, Bind.bind, Option.bind, Option.map]
  cases secondRead : rdLater G.w2.cols G.w2.rowVars bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨second, rest⟩
    dsimp only
    cases thirdRead : rdLater G.w3.cols G.w3.rowVars rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨third, rest⟩
      dsimp only
      cases baseRead : rdBase G.w4.cols G.w4.width G.w4.pads rest with
      | none => rfl
      | some pair =>
        rcases pair with ⟨base, rest⟩
        dsimp only

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.tail_normalized
#print axioms SlotVerify.TowerWire.tail_refines
