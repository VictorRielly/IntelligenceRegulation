/-
The W16 block program at two endpoint mask rows (item 2 of the J8 lane record, session 16): `progW16 c ioIn ioOut`
differs from `progW16 c ioIn' ioOut'` only in the mask rows of its `.inp` / `.out` private tables, so an accepted
definition at one pair is accepted at the other with those rows moved (`defineS_re`). The block IO slots read the
legacy instance at the ghost boundary row `32` through this.

* `reRowS`, `reTabS`, `reSlot`, `reRow`, `reTab`: move the `.inp` / `.out` mask rows.
* `setRow_re`, `numTabs_re`, `numProg_re`, **`progW16_getD_re`**: the numbered program at two endpoint rows.
* `eval_re`, **`defineS_re`**: `defineS` at two endpoint rows.

Non-vacuity: `reTab` moves an `.inp` table's row and keeps an `.a` table's; failure control: the moved row differs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.BlockW16U1Base
import ZK60Formal.BlockDefinePoly

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkIoProgJ

open ZK60 ZK60.Exec ZK60.Exec.Block
open ZK60.Exec.Block.DefW16 (W16Cfg setRow numTabs numSlot numProg progW16 aDataRows hDataRows)

/-! ## 1. Moving the endpoint rows -/

/-- Move a symbolic private table's endpoint row. -/
def reRowS (i o : ℕ) (p : PrivS) : PrivS :=
  { p with maskRow := match p.cm with
      | .inp => i
      | .out => o
      | _ => p.maskRow }

def reTabS (i o : ℕ) : TabS → TabS
  | .priv p => .priv (reRowS i o p)
  | t => t

def reSlot (i o : ℕ) (s : SlotS) : SlotS := ⟨s.tabs.map (reTabS i o), s.ir, s.hosted, s.nonzero⟩

/-- Move an evaluated private table's endpoint row. -/
def reRow (i o : ℕ) (p : Priv) : Priv :=
  { p with maskRow := match p.cm with
      | .inp => i
      | .out => o
      | _ => p.maskRow }

def reTab (i o : ℕ) : Tab → Tab
  | .priv p => .priv (reRow i o p)
  | t => t

/-! ## 2. The numbered program -/

section Prog

variable (aB hB i o i' o' : ℕ)

theorem setRow_re (ak hk : ℕ) (p : PrivS) :
    setRow aB hB i o ak hk p = reRowS i o (setRow aB hB i' o' ak hk p) := by
  rcases p with ⟨cm, sl, lg, co, mr, er⟩
  cases cm <;> rfl

theorem numTabs_re : ∀ (ts : List TabS) (ak hk pk : ℕ),
    numTabs aB hB i o ak hk pk ts = (numTabs aB hB i' o' ak hk pk ts).map (reTabS i o)
  | [], _, _, _ => rfl
  | .priv p :: ts, ak, hk, pk => by
    simp only [numTabs, List.map_cons]
    rw [setRow_re aB hB i o i' o' ak hk p, numTabs_re ts]
    rfl
  | .pub _ :: ts, ak, hk, pk => by
    simp only [numTabs, List.map_cons]
    rw [numTabs_re ts]
    rfl
  | .eq _ _ :: ts, ak, hk, pk => by
    simp only [numTabs, List.map_cons]
    rw [numTabs_re ts]
    rfl

theorem numProg_re : ∀ (ss : List SlotS) (ak hk : ℕ),
    numProg aB hB i o ak hk ss = (numProg aB hB i' o' ak hk ss).map (reSlot i o)
  | [], _, _ => rfl
  | s :: ss, ak, hk => by
    simp only [numProg, List.map_cons]
    rw [numProg_re ss]
    congr 1
    show (⟨numTabs aB hB i o ak hk 0 s.tabs, s.ir, s.hosted, s.nonzero⟩ : SlotS) =
      ⟨(numTabs aB hB i' o' ak hk 0 s.tabs).map (reTabS i o), s.ir, s.hosted, s.nonzero⟩
    rw [numTabs_re aB hB i o i' o' s.tabs ak hk 0]

end Prog

/-- **Slot `k` of the W16 program at two endpoint rows.** -/
theorem progW16_getD_re (c : W16Cfg) (i o i' o' k : ℕ) :
    (progW16 c i o).getD k SlotS.empty = reSlot i o ((progW16 c i' o').getD k SlotS.empty) := by
  unfold progW16
  rw [numProg_re _ _ i o i' o', ← getD_map_dflt (reSlot i o) SlotS.empty]
  rfl

/-! ## 3. `defineS` at two endpoint rows -/

theorem eval_re (i o : ℕ) (ev : Sym → Fp2) (pub : ℕ → List Fp2) (t : TabS) :
    TabS.eval ev pub (reTabS i o t) = reTab i o (TabS.eval ev pub t) := by
  rcases t with ⟨pt, st⟩ | j | ⟨cm, sl, lg, co, mr, er⟩
  · rfl
  · rfl
  · cases cm <;> rfl

/-- **An accepted definition at one pair of endpoint rows is accepted at any other**, with the `.inp` / `.out` rows
moved. -/
theorem defineS_re (c : W16Cfg) (i o i' o' : ℕ) (pubs : PubTabs) (k : ℕ) (hist : Hist) (dr : List Fp2)
    (df : SlotDef) (h : defineS (progW16 c i' o') pubs k hist dr = .ok df) :
    defineS (progW16 c i o) pubs k hist dr = .ok ⟨df.tabs.map (reTab i o), df.poly, df.hosted⟩ := by
  obtain ⟨hc, hdf⟩ := defineS_ok h
  have hz : ¬ ((progW16 c i' o').getD k SlotS.empty).nonzero.any (fun s => (s.eval hist k dr).isZero) = true := by
    intro hz
    unfold defineS at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
    cases h
  have hz' : ((reSlot i o ((progW16 c i' o').getD k SlotS.empty)).nonzero.any
      (fun s => (s.eval hist k dr).isZero) = true) = False := eq_false hz
  subst hdf
  unfold defineS
  rw [progW16_getD_re c i o i' o' k, ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_right_of_eq_false _ _ hz']
  dsimp only [reSlot]
  rw [List.map_map, List.map_map]
  congr 2
  exact congrArg (fun f => List.map f _) (funext fun t => eval_re i o _ _ t)

/-! ## Non-vacuity -/

/-- Witness: `reTab 32 32` moves an `.inp` table's row to `32` and keeps an `.a` table's row; failure control: the
`.inp` row was not `32`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises m := m = 130
  honestAccepts m := (reRow 32 32 ⟨.inp, [], 19, [], m, 0⟩).maskRow = 32 ∧
    (reRow 32 32 ⟨.a, [], 19, [], m, 0⟩).maskRow = m ∧ m ≠ 32

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(130 : ℕ), rfl, rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.BlkIoProgJ
