/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W9: **one-key chains on the nest encoding**
(FINDING 3, option (a): the forest's link on every root is the tower lane's nest encoding `nestEncB`,
`B6bFirstChain.lean`; closure lane 2026-12-05T07:59:22Z, Neon 08:01:00Z).

A chain of `chainEncB key0 ..` (one transcript, items `ItB L`) is a chain of `nestEncB R key0 ..` over the items
`std key0 t`: the two links are the same query whenever `t` is not rekey-shaped, so the two chains have the same digests.
The windows read the nest items through `toTO off o` (plain labels, a squeeze under key `k` at counter `c` read at
`c + off k - o`), whose widths under `W (· + o)` are the nest steps' `stepsK off W` (`stepsK_okO`); at a root of key
`key0` with offset `off key0 = o` this reading is the one-key chain's own items. Hence every window statement proved on
`chainEncB`'s chain (M, Sc, Sq on block roots at `o = 0`; the stage roots at their per-key offsets) carries over:

* **generic** (any two chain encodings with the same start, a relation `Rl` on items whose related links are the same
  query): `lastD_rel`, `chainFrom_rel`, `flatMap_rel`, `map_toTE_rel`, **`cChain_rel`** (equal readings), `chainFrom_rel'`
  (the same at every prefix of the heads);
* **the nest instance**: `toTO`, **`stepsK_okO`** (`StepsOK (W (· + o)) (toTO off o) (stepsK off W)`), `RlN`
  (`b = std key0 a`), `liftNK` (heads lifted to `std key0` items), `liftNK_rel`, `nest_link_rel`, `toTO_rel`,
  `stepsK_rel` (a step of `stepsB (W (· + o))` and its nest step are related item by item);
* **`cChainN_stps`**: the nest chain of `std key0` heads, read through `toTO off o` under the nest steps `stepsK off W`,
  IS the executable trace `opTrace` of the operations, given `off key0 = o`, the widths `W (· + o)` agreeing with the
  runs (`StpOK`), the operations fitting `L`, and no trace item rekey-shaped (`¬ rekeyShaped R t`, a decidable fact on
  the labels); `cChainN_take` (the same reading at every prefix of the heads), `liftNK_take_len` (the same item counts).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `R := fun _ => true`, `L = 128`, key `none`, the one-squeeze list
`[squeeze 0]` lifts to related heads (`wn_ok`); failure fixture `wn_fail`: the rekey-shaped absorb `absorb [] (32 zeros)`
lifts to `[]` on the nest side but to one item on the `chainEncB` side, so the no-rekey premise is needed. No probability
bound is stated here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSq

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB keyBytes contN rekeyShaped)

/-! ## 1. Two chain encodings with related items -/

section Rel

variable {I1 I2 Q D : Type} (C1 : ChainEnc I1 Q D) (C2 : ChainEnc I2 Q D) (Rl : I1 → I2 → Prop)

/-- Related entries: related items, equal digests. -/
def RlE (p : I1 × D) (q : I2 × D) : Prop := Rl p.1 q.1 ∧ p.2 = q.2

theorem snd_rel {τ1 : List (I1 × D)} {τ2 : List (I2 × D)} (h : List.Forall₂ (RlE Rl) τ1 τ2) :
    τ2.map Prod.snd = τ1.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, ih, hab.2]

theorem lastD_rel (hst : C2.start = C1.start) (H : Q → D) {τ1 : List (I1 × D)} {τ2 : List (I2 × D)}
    (h : List.Forall₂ (RlE Rl) τ1 τ2) : C2.lastD H τ2 = C1.lastD H τ1 := by
  unfold ChainEnc.lastD
  rw [← List.getLast?_map, ← List.getLast?_map, snd_rel Rl h, hst]

/-- **Related chains**: from related entries, related items give related chains (same digests). -/
theorem chainFrom_rel (hst : C2.start = C1.start) (hl : ∀ d a b, Rl a b → C2.link d b = C1.link d a) (H : Q → D) :
    ∀ (its1 : List I1) (its2 : List I2) (τ1 : List (I1 × D)) (τ2 : List (I2 × D)),
      List.Forall₂ (RlE Rl) τ1 τ2 → List.Forall₂ Rl its1 its2 →
      List.Forall₂ (RlE Rl) (C1.chainFrom H τ1 its1) (C2.chainFrom H τ2 its2)
  | [], [], _, _, hτ, _ => hτ
  | a :: as, b :: bs, τ1, τ2, hτ, .cons hab hrest => by
    simp only [ChainEnc.chainFrom]
    refine chainFrom_rel hst hl H as bs _ _ (List.rel_append hτ (List.Forall₂.cons ⟨hab, ?_⟩ List.Forall₂.nil)) hrest
    show H (C1.link (C1.lastD H τ1) a) = H (C2.link (C2.lastD H τ2) b)
    rw [lastD_rel C1 C2 Rl hst H hτ, hl _ a b hab]

theorem flatMap_rel (S1 : Steps I1) (S2 : Steps I2) (hS : ∀ a b, Rl a b → List.Forall₂ Rl (S1.items a) (S2.items b))
    {hd1 : List I1} {hd2 : List I2} (h : List.Forall₂ Rl hd1 hd2) :
    List.Forall₂ Rl (hd1.flatMap S1.items) (hd2.flatMap S2.items) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (hS _ _ hab) ih

theorem map_toTE_rel {toT1 : I1 → TItem} {toT2 : I2 → TItem} (hT : ∀ a b, Rl a b → toT2 b = toT1 a)
    {τ1 : List (I1 × D)} {τ2 : List (I2 × D)} (h : List.Forall₂ (RlE Rl) τ1 τ2) :
    τ2.map (toTE toT2) = τ1.map (toTE toT1) := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    show (toT2 _, _) :: _ = (toT1 _, _) :: _
    rw [hT _ _ hab.1, hab.2]

/-- **The window reading of related chains is the same**, at every prefix of related heads. -/
theorem chainFrom_rel' (hst : C2.start = C1.start) (hl : ∀ d a b, Rl a b → C2.link d b = C1.link d a)
    {toT1 : I1 → TItem} {toT2 : I2 → TItem} (hT : ∀ a b, Rl a b → toT2 b = toT1 a) (S1 : Steps I1) (S2 : Steps I2)
    (hS : ∀ a b, Rl a b → List.Forall₂ Rl (S1.items a) (S2.items b)) (H : Q → D) {hd1 : List I1} {hd2 : List I2}
    (h : List.Forall₂ Rl hd1 hd2) :
    (C2.chainFrom H [] (hd2.flatMap S2.items)).map (toTE toT2)
      = (C1.chainFrom H [] (hd1.flatMap S1.items)).map (toTE toT1) :=
  map_toTE_rel Rl hT (chainFrom_rel C1 C2 Rl hst hl H _ _ [] [] List.Forall₂.nil (flatMap_rel Rl S1 S2 hS h))

/-- **`cChain` of related heads is the same.** -/
theorem cChain_rel (hst : C2.start = C1.start) (hl : ∀ d a b, Rl a b → C2.link d b = C1.link d a)
    {toT1 : I1 → TItem} {toT2 : I2 → TItem} (hT : ∀ a b, Rl a b → toT2 b = toT1 a) (S1 : Steps I1) (S2 : Steps I2)
    (hS : ∀ a b, Rl a b → List.Forall₂ Rl (S1.items a) (S2.items b)) (H : Q → D) {hd1 : List I1} {hd2 : List I2}
    (h : List.Forall₂ Rl hd1 hd2) : cChain C2 toT2 S2 H hd2 = cChain C1 toT1 S1 H hd1 :=
  chainFrom_rel' C1 C2 Rl hst hl hT S1 S2 hS H h

/-- Related heads have item lists of the same length at every prefix. -/
theorem flatMap_take_len (S1 : Steps I1) (S2 : Steps I2)
    (hS : ∀ a b, Rl a b → List.Forall₂ Rl (S1.items a) (S2.items b)) {hd1 : List I1} {hd2 : List I2}
    (h : List.Forall₂ Rl hd1 hd2) (s : ℕ) :
    ((hd2.take s).flatMap S2.items).length = ((hd1.take s).flatMap S1.items).length :=
  (flatMap_rel Rl S1 S2 hS (List.forall₂_take s h)).length_eq.symm

end Rel

/-! ## 2. The nest instance -/

section Nest

variable (R : List UInt8 → Bool) (L : ℕ)

/-- **The window's reading of a nest item at offset `o`**: plain labels; a squeeze under key `k` at counter `c` read at
`c + off k - o`; a hand-off read as `toTK` reads it. -/
def toTO (off : Option Dig → UInt64) (o : UInt64) (it : NItB R L) : TItem :=
  match it.1 with
  | .std _ (.absorb l x) => .absorb l x
  | .std k (.squeeze c) => .squeeze (c + off k - o)
  | .rekey k prev l => .absorb l (keyBytes k ++ prev.toList)

/-- **The nest steps' widths under `W (· + o)` read through `toTO off o`** (as `JTower.stepsK_ok` for `toTK`). -/
theorem stepsK_okO (off : Option Dig → UInt64) (o : UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
    (hW64 : ∀ k, W k ≤ 2 ^ 64) :
    StepsOK (fun c => W (c + o)) (toTO R L off o) (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64) := by
  intro it
  obtain ⟨t, ht⟩ := it
  cases t with
  | rekey k prev l => exact ⟨[], rfl, rfl⟩
  | std k t =>
    cases t with
    | absorb l x => exact ⟨[], rfl, rfl⟩
    | squeeze c =>
      obtain ⟨m, hm⟩ : ∃ m, W (c + off k) = m + 1 := ⟨W (c + off k) - 1, by have := hW (c + off k); omega⟩
      refine ⟨(List.range m).map (fun j => c + 1 + UInt64.ofNat j + off k - o), ?_, by simp [toTO, tWd, hm]⟩
      simp [Steps.items, ZK60.Lib.SegmentRun.JTower.stepsK, ZK60.Lib.SegmentRun.JTower.toTK, toTO, tWd, hm,
        List.range_succ_eq_map, stepItem, contN, Function.comp_def]

/-- **A one-key item and its nest item**: `b = std key0 a`. -/
def RlN (key0 : Option Dig) (a : ItB L) (b : NItB R L) : Prop := b.1 = NIt.std key0 a.1

/-- The one-key heads lifted to `std key0` nest items (stopping at the first that does not fit, as `liftItems`). -/
noncomputable def liftNK (key0 : Option Dig) : List TItem → List (NItB R L)
  | [] => []
  | it :: its =>
    haveI := Classical.propDecidable ((NIt.std key0 it).Fits R L)
    if h : (NIt.std key0 it).Fits R L then ⟨_, h⟩ :: liftNK key0 its else []

/-- **`liftItems` and `liftNK` are related** when no item is rekey-shaped. -/
theorem liftNK_rel (key0 : Option Dig) :
    ∀ ts : List TItem, (∀ t ∈ ts, ¬ rekeyShaped R t) → List.Forall₂ (RlN R L key0) (liftItems L ts) (liftNK R L key0 ts)
  | [], _ => List.Forall₂.nil
  | t :: ts, hnr => by
    by_cases h : t.Ok ∧ t.len ≤ L
    · have hF : (NIt.std key0 t).Fits R L := ⟨h.1, h.2, hnr t List.mem_cons_self⟩
      rw [liftItems, dite_eq_left_of_eq_true (eq_true h), liftNK, dite_eq_left_of_eq_true (eq_true hF)]
      exact List.Forall₂.cons rfl (liftNK_rel key0 ts (fun t' ht' => hnr t' (List.mem_cons_of_mem _ ht')))
    · have hF : ¬ (NIt.std key0 t).Fits R L := fun hF => h ⟨hF.1, hF.2.1⟩
      rw [liftItems, dite_eq_right_of_eq_false (eq_false h), liftNK, dite_eq_right_of_eq_false (eq_false hF)]
      exact List.Forall₂.nil

variable (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

theorem nest_link_rel (d : Dig) (a : ItB L) (b : NItB R L) (h : RlN R L key0 a b) :
    (nestEncB R key0 domain hs L hL).link d b = (chainEncB key0 domain hs L hL).link d a := by
  obtain ⟨bv, hbv⟩ := b
  unfold RlN at h
  subst h
  rfl

theorem toTO_rel (off : Option Dig → UInt64) (o : UInt64) (hoff : off key0 = o) (a : ItB L) (b : NItB R L)
    (h : RlN R L key0 a b) : toTO R L off o b = a.1 := by
  obtain ⟨bv, hbv⟩ := b
  obtain ⟨t, ht⟩ := a
  unfold RlN at h
  subst h
  cases t with
  | absorb l x => rfl
  | squeeze c =>
    show TItem.squeeze (c + off key0 - o) = TItem.squeeze c
    rw [hoff, UInt64.add_sub_cancel]

theorem stepsK_rel (off : Option Dig → UInt64) (o : UInt64) (hoff : off key0 = o) (W : UInt64 → ℕ)
    (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (a : ItB L) (b : NItB R L) (h : RlN R L key0 a b) :
    List.Forall₂ (RlN R L key0) ((stepsB L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _)).items a)
      ((ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items b) := by
  obtain ⟨bv, hbv⟩ := b
  obtain ⟨t, ht⟩ := a
  unfold RlN at h
  simp only at h
  subst h
  cases t with
  | absorb l x => exact List.Forall₂.cons rfl List.Forall₂.nil
  | squeeze c =>
    have hwd : (stepsB L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _)).wd ⟨.squeeze c, ht⟩
        = (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).wd ⟨.std key0 (.squeeze c), hbv⟩ := by
      show W (c + o) = W (c + off key0)
      rw [hoff]
    unfold Steps.items
    rw [hwd]
    refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ?_))
    intro j _
    cases j with
    | zero => rfl
    | succ j => rfl

/-- **The nest chain of `std key0` heads IS the executable trace** (`Link.cChain_stps` on the nest encoding): read
through `toTO off o` under the nest steps `stepsK off W`, when `off key0 = o`, the widths `W (· + o)` agree with the runs,
every operation fits `L`, and no trace item is rekey-shaped. -/
theorem cChainN_stps (hL64 : L < 2 ^ 64) (off : Option Dig → UInt64) (o : UInt64) (hoff : off key0 = o)
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (G : QB L → Dig) (ss : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + o)) 0 ss) (hfit : ∀ op ∈ Link.stpsOps ss, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps ss), ¬ rekeyShaped R t) :
    cChain (nestEncB R key0 domain hs L hL) (toTO R L off o) (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64) G
        (liftNK R L key0 (Link.stpHeads 0 ss))
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key0) (Link.stpsOps ss) := by
  rw [cChain_rel (chainEncB key0 domain hs L hL) (nestEncB R key0 domain hs L hL) (RlN R L key0) rfl
    (nest_link_rel R L key0 domain hs hL) (toTO_rel R L key0 off o hoff)
    (stepsB L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _))
    (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64) (stepsK_rel R L key0 off o hoff W hW hW64) G
    (liftNK_rel R L key0 _ (fun t ht => hnr t (Link.stpHeads_mem _ 0 ss hok t ht)))]
  exact Link.cChain_stps L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _) key0 domain hs hL hL64 G ss hok hfit

/-- **The same reading at every prefix of the heads**: the window's state on the nest chain of the first `j` lifted
heads is its state on `chainEncB`'s chain of the first `j` heads. -/
theorem cChainN_take (off : Option Dig → UInt64) (o : UInt64) (hoff : off key0 = o)
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (G : QB L → Dig) (ts : List TItem)
    (hnr : ∀ t ∈ ts, ¬ rekeyShaped R t) (j : ℕ) :
    ((nestEncB R key0 domain hs L hL).chainFrom G []
        (((liftNK R L key0 ts).take j).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items)).map
          (toTE (toTO R L off o))
      = ((chainEncB key0 domain hs L hL).chainFrom G []
        (((liftItems L ts).take j).flatMap (stepsB L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _)).items)).map
          (toTE (fun it : ItB L => it.1)) :=
  chainFrom_rel' (chainEncB key0 domain hs L hL) (nestEncB R key0 domain hs L hL) (RlN R L key0) rfl
    (nest_link_rel R L key0 domain hs hL) (toTO_rel R L key0 off o hoff) _ _
    (stepsK_rel R L key0 off o hoff W hW hW64) G (List.forall₂_take j (liftNK_rel R L key0 ts hnr))

/-- The lifted heads' items have the same count at every prefix. -/
theorem liftNK_take_len (off : Option Dig → UInt64) (o : UInt64) (hoff : off key0 = o)
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (ts : List TItem)
    (hnr : ∀ t ∈ ts, ¬ rekeyShaped R t) (j : ℕ) :
    (((liftNK R L key0 ts).take j).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items).length
      = (((liftItems L ts).take j).flatMap (stepsB L (fun c => W (c + o)) (fun _ => hW _) (fun _ => hW64 _)).items).length :=
  flatMap_take_len (RlN R L key0) _ _ (stepsK_rel R L key0 off o hoff W hW hW64) (liftNK_rel R L key0 ts hnr) j

end Nest

/-! ## Non-vacuity -/

section NonVac

/-- The all-rekey predicate. -/
def rAll : List UInt8 → Bool := fun _ => true

/-- A rekey-shaped absorb (32 bytes of data). -/
def abs32 : TItem := .absorb [] (List.replicate 32 0)

theorem abs32_shaped : rekeyShaped rAll abs32 := ⟨rfl, rfl⟩

theorem abs32_ok : abs32.Ok ∧ abs32.len ≤ 128 := ⟨⟨by decide, by decide⟩, by decide⟩

theorem sq0_ok : (TItem.squeeze 0).Ok ∧ (TItem.squeeze 0).len ≤ 128 := ⟨trivial, by decide⟩

/-- **Fixture**: the one-squeeze list lifts to related heads. -/
theorem wn_ok : List.Forall₂ (RlN rAll 128 none) (liftItems 128 [.squeeze 0]) (liftNK rAll 128 none [.squeeze 0]) :=
  liftNK_rel rAll 128 none _ (fun t ht => by
    rw [List.mem_singleton] at ht
    subst ht
    exact id)

/-- **Failure fixture**: a rekey-shaped absorb lifts to one item on `chainEncB`'s side and to none on the nest's, so the
heads are not related: the no-rekey premise is needed. -/
theorem wn_fail : liftNK rAll 128 none [abs32] = [] ∧ (liftItems 128 [abs32]).length = 1 := by
  refine ⟨?_, ?_⟩
  · have hF : ¬ (NIt.std none abs32).Fits rAll 128 := fun hF => hF.2.2 abs32_shaped
    rw [liftNK, dite_eq_right_of_eq_false (eq_false hF)]
  · rw [liftItems, dite_eq_left_of_eq_true (eq_true abs32_ok), liftItems]
    rfl

/-- The component's non-vacuity (gate convention): the one-squeeze list (no rekey-shaped item) lifts to related heads,
and a rekey-shaped absorb does not (`liftNK` gives `[]`, `liftItems` one item). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List TItem
  premises ts := ∀ t ∈ ts, ¬ rekeyShaped rAll t
  honestAccepts ts := List.Forall₂ (RlN rAll 128 none) (liftItems 128 ts) (liftNK rAll 128 none ts)
    ∧ (liftItems 128 ts).length = 1
    ∧ (liftNK rAll 128 none [abs32] = [] ∧ (liftItems 128 [abs32]).length = 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.squeeze 0], fun t ht => by
    rw [List.mem_singleton] at ht
    subst ht
    exact id, wn_ok, by rw [liftItems, dite_eq_left_of_eq_true (eq_true sq0_ok), liftItems]; rfl, wn_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
