/-
Profile J v2 (D109), lane J7b, the later-facts provider (`SBXm.LaterFactsESG`), part 2 (core): **the window chain's
reading IS the executable trace of the recorded operations**, generic in the forest, the root and the operations
(the recording verification's record at the census, the pass's own later chain at the block).

* `liftN_of_items`: forest items whose nest items are the `std` items of a list of transcript items ARE that list's
  nest lift;
* **`forest_trace`**: at a root whose start query is a keyed transcript's start `(key, startMsg domain)`, the forest
  chain over items whose nest items are `(opItems 0 ops).map (NIt.std key)`, read through `toTFK`, is
  `opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops` read through `keyE key off`: `LaterChainFactsG.hτC`'s
  right-hand side for every recorded operation list;
* **`forest_trace_split`**: the same trace cut at an operation prefix: the prefix's trace, then the trace of the
  rest from the transcript the prefix reaches (`opTrace_append`), the shape of `hτR`.

Premises: the root's start (`hc`) and the items' identity (`hits`); at the census both hold by `SBNs.stC` and
`SBPe.hdC_items`. None carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the trace of an empty operation list is empty and of a one-absorb list
has one entry; failure control: the two lengths differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtHp
import ZK60Formal.Lib.SegmentRun.JTowerSound.NestPre
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBTc

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.B6b.TowerExec (nestEncB NIt NItB)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ chainFrom_map)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **Forest items carrying the `std` items of `ts` are `ts`'s nest lift.** -/
theorem liftN_of_items (key : Option Dig) : ∀ (its : List (ItF R Ks L)) (ts : List TItem),
    its.map (fun y => y.1.1) = ts.map (NIt.std key) → its.map Subtype.val = liftN R L key ts
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: its, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hF : NIt.Fits R L (.std key t) := h1 ▸ y.1.2
    rw [List.map_cons, liftN_cons_fit R L key t ts hF, liftN_of_items key its ts h2]
    congr 1
    exact Subtype.ext h1

/-- **THE WINDOW CHAIN'S READING IS THE TRACE OF THE RECORDED OPERATIONS**: at a root whose start query is the keyed
transcript start `(key, startMsg domain)`, the forest chain over items whose nest items are the `std` items of
`ops`, read through `toTFK`, is the executable trace of `ops` from `Tr.newKeyed` read through `keyE key off`. -/
theorem forest_trace (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (key, ⟨startMsg domain, hL⟩)) (G : QB L → Dig)
    (its : List (ItF R Ks L)) (ops : List Op)
    (hits : its.map (fun y => y.1.1) = (opItems 0 ops).map (NIt.std key)) :
    (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] its).map (toTE (toTFK R Ks L off))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops).map (keyE key off) := by
  have hm := chainFrom_map ((forestJ R Ks L st hinj hst).toEnc c) (nestEncB R key domain hs L hL) Subtype.val
    (by show (key, (⟨startMsg domain, hL⟩ : {m : List UInt8 // m.length ≤ L})) = st c; exact hc.symm) G
    its (fun _ _ _ => rfl) []
  rw [List.map_nil, liftN_of_items R Ks L key its (opItems 0 ops) hits] at hm
  have hfit : ∀ it ∈ opItems 0 ops, NIt.Fits R L (.std key it) := by
    intro it hit
    have hmem : NIt.std key it ∈ its.map (fun y => y.1.1) := by
      rw [hits]
      exact List.mem_map_of_mem hit
    obtain ⟨y, -, hy⟩ := List.mem_map.mp hmem
    exact hy ▸ y.1.2
  have hn := (runOps_nest R L off key domain hs hL G ops (Tr.newKeyed (liftH G) domain key) key 0 [] rfl rfl hfit
    (newKeyed_nest R L key domain hs hL G)).2
  rw [List.length_nil, List.drop_zero, hm, List.map_map] at hn
  rw [← hn]
  rfl

/-- **The trace cut at an operation prefix** (`hτR`'s shape): the prefix's trace, then the rest's trace from the
transcript the prefix reaches. -/
theorem forest_trace_split (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (key, ⟨startMsg domain, hL⟩)) (G : QB L → Dig)
    (its : List (ItF R Ks L)) (ops1 ops2 : List Op)
    (hits : its.map (fun y => y.1.1) = (opItems 0 (ops1 ++ ops2)).map (NIt.std key)) :
    (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] its).map (toTE (toTFK R Ks L off))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops1).map (keyE key off)
        ++ (opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ops1) ops2).map (keyE key off) := by
  rw [forest_trace R Ks L off st hinj hst key domain hs hL c hc G its (ops1 ++ ops2) hits, opTrace_append,
    List.map_append]

end Forest

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at the all-zero oracle the trace of the empty operation list is empty and that of a
one-absorb list has one entry; failure control: the two lengths differ. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ops = [Op.absorb [1] [2]]
  honestAccepts ops := (opTrace (fun _ => zeroDig) (Tr.newKeyed (fun _ => zeroDig) [] none) ops).length = 1
    ∧ (opTrace (fun _ => zeroDig) (Tr.newKeyed (fun _ => zeroDig) [] none) []).length = 0
    ∧ (1 : ℕ) ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.absorb [1] [2]], rfl, by rw [opTrace_length]; rfl, by rw [opTrace_length]; rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBTc
