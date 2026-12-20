import SlotConstCodec

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec.Block DefW16

private theorem rawTabs_same (a m s : Nat) :
    (rawSlot (cfgShieldU1 a m) s).tabs = (rawSlot (cfgShieldU1 0 0) s).tabs := by
  by_cases h : s = 14
  · subst s
    rw [rawSlot_shieldU1_14_eq a m]
  · rw [rawSlot_shieldU1_ne14 a m s h]

private def sitesBefore (cm : Cm) (f : Nat → SlotS) (slots : List Nat) (k base : Nat) : Nat :=
  (slots.take k).foldl (fun count i => count + cmCountS cm (f i).tabs) base

private theorem numProg_getD_map (aBase hBase ioIn ioOut : Nat) (f : Nat → SlotS)
    (slots : List Nat) (k ak hk : Nat) :
    (numProg aBase hBase ioIn ioOut ak hk (slots.map f)).getD k SlotS.empty =
      (slots[k]?.map (fun s => numSlot aBase hBase ioIn ioOut (sitesBefore .a f slots k ak)
        (sitesBefore .h f slots k hk) (f s))).getD SlotS.empty := by
  induction slots generalizing k ak hk with
  | nil =>
    cases k <;> rfl
  | cons i rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa only [List.map_cons, numProg, List.getD_cons_succ, List.getElem?_cons_succ,
        sitesBefore, List.take_succ_cons, List.foldl_cons] using
        ih k (ak + cmCountS .a (f i).tabs) (hk + cmCountS .h (f i).tabs)

private theorem sitesBefore_calibration (cm : Cm) (a m : Nat) (slots : List Nat) (k base : Nat) :
    sitesBefore cm (rawSlot (cfgShieldU1 a m)) slots k base =
      sitesBefore cm (rawSlot (cfgShieldU1 0 0)) slots k base := by
  simp only [sitesBefore, rawTabs_same]

/-- Number only the requested slot, using the calibration-independent site's counts up to it. -/
theorem shieldSlot_numbered (stage : StageInputs) (s : Nat) (scheduled : s < 23) :
    shieldSlot stage s =
      numSlot 2280 2516 stage.ioIn stage.ioOut
        (sitesBefore .a (rawSlot (cfgShieldU1 0 0)) (List.range 23) s 0)
        (sitesBefore .h (rawSlot (cfgShieldU1 0 0)) (List.range 23) s 0)
        (rawSlot (cfgShieldU1 stage.calibration.cnA stage.calibration.cnM) s) := by
  unfold shieldSlot progW16 rawProg
  obtain ⟨a, h⟩ := dataRows_shieldU1 stage.calibration.cnA stage.calibration.cnM
  rw [a, h, numProg_getD_map, List.getElem?_range (n := 23) scheduled]
  simp only [Option.map_some, Option.getD_some, sitesBefore_calibration]

theorem shieldSlot_fixed (stage : StageInputs) (s : Nat) (scheduled : s < 23) (fixed : s ≠ 14) :
    shieldSlot stage s =
      numSlot 2280 2516 stage.ioIn stage.ioOut
        (sitesBefore .a (rawSlot (cfgShieldU1 0 0)) (List.range 23) s 0)
        (sitesBefore .h (rawSlot (cfgShieldU1 0 0)) (List.range 23) s 0)
        (rawSlot (cfgShieldU1 0 0) s) := by
  rw [shieldSlot_numbered stage s scheduled, rawSlot_shieldU1_ne14 _ _ s fixed]

end SlotVerify.TableBuilder
