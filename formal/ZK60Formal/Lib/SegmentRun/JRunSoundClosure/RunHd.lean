/-
D102 step 7, lane J7 closure, item (C), first piece: **the item-level twin of `CBHdr.parseR_ops`**. The run chain's
heads are the lifted step heads of the run's parse (`WinSt.liftF` of `Link.stpHeads 0 (CBHdr.parseR W ops)`); read
through the forest's steps `WinSt.stepsF`, their items ARE the run's operation items under the run key.

* `itemsF_ab`, **`itemsF_sq`** (the items of one lifted head: an absorb is one item, a squeeze at counter `c` is the
  `W (c + off k)` squeezes `c, c + 1, …`);
* **`heads_items`**: for a step list `Z` well stepped under the run rule `fun c => W (c + off k)` from counter `c`,
  every operation item fitting under `std k`, the lifted heads' items, mapped to nest items, are
  `(opItems c (stpsOps Z)).map (NIt.std k)`;
* `hdsR` (the run chain's heads at the operations `ops`), **`hdsR_items`** (its items are the run's operation items when
  a parse exists), **`hdsR_pfx`** (`InvR.hposN_JR`'s listing premises' form: the items of any prefix `pre` of `ops`
  are a prefix of the run chain's listed items).

Added premises (named, none carrying a conclusion): a parse of `ops` under the run rule exists (`hpar`, closure B's
`CBHdrJ.zhJ_parse` / `CBHdr.hdr_parse` give it at J), and every operation item of `ops` fits the nest under the run key
(`hfit`, `NIt.Fits`: lengths within `L`, no absorb rekey-shaped).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the unit rule and `L = 64` the one-squeeze run's heads carry the item
`std none (squeeze 0)` (`fxHd_ok`, through `heads_items`); failure fixture `fxHd_fail`: at `L = 10` the squeeze does
not fit, the lift stops and the heads carry no item, so `hfit` is load-bearing. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_ops parseR_ok)

section Twin

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

theorem u64_one_add (c : UInt64) (j : ℕ) : c + 1 + UInt64.ofNat j = c + UInt64.ofNat (j + 1) := by
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, Link.u64_add_add, Nat.add_comm 1 j]

/-- The items of a lifted absorb head: the absorb. -/
theorem itemsF_ab (k : Option Dig) (hk : Ks k) (l x : List UInt8) (hF : (NIt.std k (.absorb l x)).Fits R L) :
    ((stepsF R Ks L off W hW hW64).items ⟨⟨.std k (.absorb l x), hF⟩, hk⟩).map (fun y => y.1.1)
      = [NIt.std k (.absorb l x)] := rfl

/-- **The items of a lifted squeeze head**: the `W (c + off k)` squeezes from `c`. -/
theorem itemsF_sq (k : Option Dig) (hk : Ks k) (c : UInt64) (hF : (NIt.std k (.squeeze c)).Fits R L) :
    ((stepsF R Ks L off W hW hW64).items ⟨⟨.std k (.squeeze c), hF⟩, hk⟩).map (fun y => y.1.1)
      = (List.range (W (c + off k))).map (fun j => NIt.std k (.squeeze (c + UInt64.ofNat j))) := by
  unfold Steps.items
  rw [List.map_map]
  refine List.map_congr_left (fun j _ => ?_)
  cases j with
  | zero => exact congrArg (fun d => NIt.std k (.squeeze d)) (Link.u64_add_ofNat_zero c).symm
  | succ j => exact congrArg (fun d => NIt.std k (.squeeze d)) (u64_one_add c j)

/-- **THE ITEM-LEVEL TWIN OF `parseR_ops`**: the lifted heads of a well-stepped list carry, through the forest's
steps, exactly the operations' items under the run key. -/
theorem heads_items (k : Option Dig) (hk : Ks k) : ∀ (c : UInt64) (Z : List Link.Stp),
    Link.StpOK (fun c => W (c + off k)) c Z →
    (∀ t ∈ opItems c (Link.stpsOps Z), (NIt.std k t).Fits R L) →
    ((liftF R Ks L k hk (Link.stpHeads c Z)).flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1)
      = (opItems c (Link.stpsOps Z)).map (NIt.std k)
  | _, [], _, _ => rfl
  | c, .ab l x :: Z, hok, hf => by
    have hops : Link.stpsOps (.ab l x :: Z) = .absorb l x :: Link.stpsOps Z := by
      rw [Link.stpsOps_cons]
      rfl
    rw [hops] at hf ⊢
    have hF : (NIt.std k (.absorb l x)).Fits R L := hf _ List.mem_cons_self
    rw [Link.stpHeads, liftF, dite_eq_left_of_eq_true (eq_true hF), List.flatMap_cons, List.map_append,
      itemsF_ab R Ks L off W hW hW64 k hk l x hF,
      heads_items k hk c Z hok (fun t ht => hf t (List.mem_cons_of_mem _ ht))]
    rfl
  | c, .sq n :: Z, hok, hf => by
    obtain ⟨hn, hpos, hok⟩ := hok
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hops : Link.stpsOps (.sq (m + 1) :: Z) = List.replicate (m + 1) Op.squeeze ++ Link.stpsOps Z := by
      rw [Link.stpsOps_cons]
      rfl
    rw [hops, opItems_append, Link.opsCtr_replicate] at hf ⊢
    have hF : (NIt.std k (.squeeze c)).Fits R L := hf _ (List.mem_append_left _ (by
      rw [Link.opItems_replicate, List.range_succ_eq_map, List.map_cons, Link.u64_add_ofNat_zero]
      exact List.mem_cons_self))
    have hn' : W (c + off k) = m + 1 := hn
    rw [Link.stpHeads, liftF, dite_eq_left_of_eq_true (eq_true hF), List.flatMap_cons, List.map_append,
      itemsF_sq R Ks L off W hW hW64 k hk c hF, hn',
      heads_items k hk _ Z hok (fun t ht => hf t (List.mem_append_right _ ht)), List.map_append,
      Link.opItems_replicate, List.map_map]
    rfl

/-- **The run chain's heads at the operations `ops`**: the lifted step heads of their parse under the run rule. -/
noncomputable def hdsR (k : Option Dig) (hk : Ks k) (ops : List Op) : List (ItF R Ks L) :=
  liftF R Ks L k hk (Link.stpHeads 0 (parseR (fun c => W (c + off k)) ops))

/-- **The run chain's items are the run's operation items** when a parse exists and every item fits. -/
theorem hdsR_items (k : Option Dig) (hk : Ks k) (ops : List Op)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => W (c + off k)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std k t).Fits R L) :
    ((hdsR R Ks L off W k hk ops).flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1)
      = (opItems 0 ops).map (NIt.std k) := by
  obtain ⟨Z, hZ, hok⟩ := hpar
  have h := heads_items R Ks L off W hW hW64 k hk 0 (parseR (fun c => W (c + off k)) ops)
    (parseR_ok _ ops Z hZ hok) (by rw [parseR_ops]; exact hfit)
  rw [parseR_ops] at h
  exact h

/-- **The listing premises' form**: the items of a prefix `pre` of the run's operations are a prefix of the run
chain's listed items (`InvR.hposN_JR`'s `hlH`, `hlIn`, `hB`). -/
theorem hdsR_pfx (k : Option Dig) (hk : Ks k) (ops pre : List Op) (hpre : pre <+: ops)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => W (c + off k)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std k t).Fits R L) :
    (opItems 0 pre).map (NIt.std k)
      <+: ((hdsR R Ks L off W k hk ops).flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1) := by
  rw [hdsR_items R Ks L off W hW hW64 k hk ops hpar hfit]
  obtain ⟨r, rfl⟩ := hpre
  rw [opItems_append, List.map_append]
  exact List.prefix_append _ _

end Twin

/-! ## Non-vacuity -/

section NonVac

theorem fxW_pos : ∀ _ : UInt64, 0 < (1 : ℕ) := fun _ => Nat.one_pos

theorem fxW_le : ∀ _ : UInt64, (1 : ℕ) ≤ 2 ^ 64 := fun _ => Nat.one_le_two_pow

theorem fxHd_par :
    ∃ Z : List Link.Stp, Link.stpsOps Z = [Op.squeeze] ∧ Link.StpOK (fun _ => (1 : ℕ)) 0 Z :=
  ⟨[Link.Stp.sq 1], rfl, ⟨rfl, Nat.one_pos, trivial⟩⟩

theorem fxHd_fit :
    ∀ t ∈ opItems 0 [Op.squeeze], (NIt.std none t).Fits (fun _ => false) 64 := by
  intro t ht
  have ht' : t = .squeeze 0 := by simpa [Exec.opItems] using ht
  subst ht'
  exact ⟨trivial, by decide, fun h => h⟩

/-- **Witness**: at the unit rule and `L = 64`, the one-squeeze run's heads (`hdsR`) carry `std none (squeeze 0)`. -/
theorem fxHd_ok :
    ((hdsR (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) none rfl [Op.squeeze]).flatMap
      (stepsF (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le).items).map (fun y => y.1.1)
      = [NIt.std none (.squeeze 0)] :=
  hdsR_items (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le
    none rfl [Op.squeeze] fxHd_par fxHd_fit

/-- **Failure fixture**: at `L = 10` the squeeze does not fit; the lift stops and `hdsR` carries no item. -/
theorem fxHd_fail :
    ((hdsR (fun _ => false) (· = none) 10 (fun _ => 0) (fun _ => 1) none rfl [Op.squeeze]).flatMap
      (stepsF (fun _ => false) (· = none) 10 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le).items).map (fun y => y.1.1)
      ≠ [NIt.std none (.squeeze 0)] := by
  have hF : ¬ (NIt.std none (.squeeze 0)).Fits (fun _ => false) 10 := fun h => absurd h.2.1 (by decide)
  have hp : parseR (fun _ => (1 : ℕ)) [Op.squeeze] = [Link.Stp.sq 1] :=
    CBHdr.parseR_eq (fun _ => 1) [Op.squeeze] [Link.Stp.sq 1] rfl ⟨rfl, Nat.one_pos, trivial⟩
  change ((liftF (fun _ => false) (· = none) 10 none rfl
      (Link.stpHeads 0 (parseR (fun _ => 1) [Op.squeeze]))).flatMap _).map _ ≠ _
  rw [hp, Link.stpHeads, liftF, dite_eq_right_of_eq_false (eq_false hF)]
  simp

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    (∃ Z : List Link.Stp, Link.stpsOps Z = [Op.squeeze] ∧ Link.StpOK (fun _ => (1 : ℕ)) 0 Z) ∧
    (∀ t ∈ opItems 0 [Op.squeeze], (NIt.std none t).Fits (fun _ => false) 64)
  honestAccepts _ :=
    ((hdsR (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) none rfl [Op.squeeze]).flatMap
      (stepsF (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le).items).map (fun y => y.1.1)
      = [NIt.std none (.squeeze 0)]
    ∧ ((hdsR (fun _ => false) (· = none) 10 (fun _ => 0) (fun _ => 1) none rfl [Op.squeeze]).flatMap
      (stepsF (fun _ => false) (· = none) 10 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le).items).map (fun y => y.1.1)
      ≠ [NIt.std none (.squeeze 0)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxHd_par, fxHd_fit⟩, fxHd_ok, fxHd_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd
