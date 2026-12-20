import TowerBaseBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase.Labels

open Aeneas Aeneas.Std
open D102.TranscriptBridge (toExecBytes)
open ZK60.Exec (ascii)

def geometry : Slice U8 := (Array.make 17#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 103#u8, 101#u8, 111#u8, 109#u8, 101#u8, 116#u8, 114#u8, 121#u8]).to_slice
@[simp] theorem geometry_length : geometry.length = 17 := rfl
@[simp] theorem geometry_view : toExecBytes geometry.val = ascii "b6b-base-geometry" := by
  unfold ascii
  decide +kernel

def dataRoot : Slice U8 := (Array.make 18#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 100#u8, 97#u8, 116#u8, 97#u8, 45#u8, 114#u8, 111#u8, 111#u8, 116#u8]).to_slice
@[simp] theorem dataRoot_length : dataRoot.length = 18 := rfl
@[simp] theorem dataRoot_view : toExecBytes dataRoot.val = ascii "b6b-base-data-root" := by
  unfold ascii
  decide +kernel

def maskRoot : Slice U8 := (Array.make 30#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 105#u8, 110#u8, 100#u8, 101#u8, 112#u8, 101#u8, 110#u8, 100#u8, 101#u8, 110#u8, 116#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 45#u8, 114#u8, 111#u8, 111#u8, 116#u8]).to_slice
@[simp] theorem maskRoot_length : maskRoot.length = 30 := rfl
@[simp] theorem maskRoot_view : toExecBytes maskRoot.val = ascii "b6b-base-independent-mask-root" := by
  unfold ascii
  decide +kernel

def targets : Slice U8 := (Array.make 16#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8, 115#u8]).to_slice
@[simp] theorem targets_length : targets.length = 16 := rfl
@[simp] theorem targets_view : toExecBytes targets.val = ascii "b6b-base-targets" := by
  unfold ascii
  decide +kernel

def message : Slice U8 := (Array.make 23#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 45#u8, 109#u8, 101#u8, 115#u8, 115#u8, 97#u8, 103#u8, 101#u8]).to_slice
@[simp] theorem message_length : message.length = 23 := rfl
@[simp] theorem message_view : toExecBytes message.val = ascii "b6b-base-masked-message" := by
  unfold ascii
  decide +kernel

def pads : Slice U8 := (Array.make 20#usize [98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 97#u8, 115#u8, 101#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 45#u8, 112#u8, 97#u8, 100#u8, 115#u8]).to_slice
@[simp] theorem pads_length : pads.length = 20 := rfl
@[simp] theorem pads_view : toExecBytes pads.val = ascii "b6b-base-masked-pads" := by
  unfold ascii
  decide +kernel

end SlotVerify.TowerBase.Labels
