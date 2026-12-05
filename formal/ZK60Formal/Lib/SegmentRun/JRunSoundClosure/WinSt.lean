/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W11: **the stage IN-C / OUT-C squeeze-run
windows (define draws and LogUp) on J's forest `ForestJ.forestJ`** (key-restricted nest encoding, closure lane
2026-12-05T08:06:19Z; Neon 08:05:30Z; stage windows at per-key counter offsets, Neon 07:33Z).

`WinGd.stW_event` states a stage window on `nestEncB` (items `NItB R L`); the forest's items are `ForestJ.ItF R Ks L`
(nest items under a key in `Ks`). This file adds the `Subtype.val` layer and the stage instances:

* **the forest's steps** `stepsF off W` (`JTower.stepsK` on the underlying nest item; continuations keep the key,
  `contN_nkey`), `stepsF_items_val`, `flatMap_stepsF_val`, the reader `toTF off o` (`WinNest.toTO` of the nest item),
  **`stepsF_ok`** (`StepsOK` at the window rule `W (· + o)`), the relation `RlF` (`WinNest.RlN` of the nest item),
  `forest_link_rel`, `toTF_rel`;
* **the transfer**: `liftF` (one-key heads lifted to forest items under `kS ∈ Ks`), `liftF_val`, `forest_chain_val`
  (a forest root's chain, mapped to nest items, is `nestEncB`'s chain), **`gSt_val`** (the guarded state on the forest
  IS the guarded state on the mapped nest chain);
* **the generic squeeze-run window on a forest root**: **`sqF_round`** (`hround` at any reader and steps, cap
  `WinSc.scEps emax`), **`stSqF_round`** (the guarded state's `hround` on `stepsF`), **`stSqF_stab`** (`hstab` on the
  forest root, from the one-key stability of `chainEncB`), `stSqF_start`, **`stF_event`** (`WinGd.stW_event` on the
  forest root);
* **the stage instances** (events exactly as `Stages.RunFS.jcsf_defs_bound` / `jcsf_lk_bound` take them from
  `StgRd`): `stDef_h12`, `stLk_h12`, `stDL_h12` (ONE window for both: the list `stgDefsV … ++ [stgLkSqV …]`),
  **`stDLF_event`** (a reading of the stage with a doomed define draw or a doomed LogUp run, every define polynomial
  vanishing at its drawn challenges (`StgDefAtV`) and LogUp's state at the head (`StgLkAtV`), is the stage window's
  start-not-escaped and end-escaped on the forest root), **`stDLF_stab`** (from `jcsf_defs_stab` / `jcsf_lk_stab`).

Added premises (named; about the stage's root, the offsets and the run's operations, none carrying a conclusion):
`hc : st c = (kS, startMsg domain)` (the root's start query), `hk : Ks kS`, the offset `off kS = o`, `hok` (the forest
rule is `1` at the stage's counters after the offset: the per-key-offset ruling), the operations fitting `L`, no
operation item rekey-shaped, `s ≤` the number of operations, and `WinGd.stW_event`'s `hP` (the prover's log reads back
on the run log). The stage polynomials' premises are `jcsf_defs_bound`'s (`StgSame`, `hgt`, `hgeom`, `VwLoc s`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 128`, `Ks := (· = none)`, the one-squeeze list lifts to one
forest item whose value is `WinNest.liftNK`'s (`stF_ok`); failure fixture `stF_fail`: a rekey-shaped absorb lifts to no
forest item (so the heads stop there). The probability bound `sqF_round` is `WinCs.csW_round` at the schedule
(`WinCs.nonVacuity`: member at bound `≤ 1/64`); its cap `WinSc.scEps 5` is strictly between `0` and `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB contN rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc StgRd StgDefAtV StgLkAtV stgDefSqV stgDefsV stgLkSqV stgDrawing stgDefPos
  StgSame)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start chainFrom_map)
open scoped ENNReal

/-- `take` then `map` is `map` then `take`. -/
theorem wsMapTake {α β : Type} (f : α → β) : ∀ (l : List α) (n : ℕ), (l.take n).map f = (l.map f).take n
  | [], n => by simp
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => by
    rw [List.take_succ_cons, List.map_cons, List.map_cons, List.take_succ_cons, wsMapTake f l n]

/-! ## 1. The forest's steps, reader and relation -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)

/-- A nest item's continuation keeps its key. -/
theorem contN_nkey (b : NItB R L) (j : ℕ) : (contN R L b j).1.nkey = b.1.nkey := by
  obtain ⟨t, ht⟩ := b
  cases t with
  | rekey k prev l => rfl
  | std k t =>
    cases t with
    | absorb l x => rfl
    | squeeze c => rfl

/-- The forest items' continuation (`contN` on the nest item; the key stays in `Ks`). -/
def contF (it : ItF R Ks L) (j : ℕ) : ItF R Ks L :=
  ⟨contN R L it.1 j, by rw [contN_nkey]; exact it.2⟩

theorem stepItemF_val (it : ItF R Ks L) (i : ℕ) : (stepItem (contF R Ks L) it i).1 = stepItem (contN R L) it.1 i := by
  cases i <;> rfl

/-- **The forest's steps**: `JTower.stepsK` on the underlying nest item. -/
def stepsF (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) :
    Steps (ItF R Ks L) where
  wd it := (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).wd it.1
  wd_pos it := (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).wd_pos it.1
  cont := contF R Ks L
  distinct it i j hi hj h := (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).distinct it.1 i j hi hj (by
    have h' := congrArg Subtype.val h
    rw [stepItemF_val, stepItemF_val] at h'
    exact h')

variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

theorem stepsF_items_val (it : ItF R Ks L) :
    ((stepsF R Ks L off W hW hW64).items it).map Subtype.val
      = (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items it.1 := by
  unfold Steps.items
  rw [List.map_map]
  exact List.map_congr_left (fun i _ => stepItemF_val R Ks L it i)

theorem flatMap_stepsF_val (hd : List (ItF R Ks L)) :
    (hd.flatMap (stepsF R Ks L off W hW hW64).items).map Subtype.val
      = (hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items := by
  induction hd with
  | nil => rfl
  | cons it hd ih =>
    rw [List.flatMap_cons, List.map_append, ih, stepsF_items_val, List.map_cons, List.flatMap_cons]

/-- **The forest reader**: `WinNest.toTO` of the nest item. -/
def toTF (o : UInt64) (it : ItF R Ks L) : TItem := toTO R L off o it.1

/-- **The forest's steps are whole steps** of the window rule `W (· + o)` read through `toTF off o`. -/
theorem stepsF_ok (o : UInt64) :
    StepsOK (fun c => W (c + o)) (toTF R Ks L off o) (stepsF R Ks L off W hW hW64) := by
  intro it
  obtain ⟨ks, h1, h2⟩ := stepsK_okO R L off o W hW hW64 it.1
  refine ⟨ks, ?_, h2⟩
  have e : ((stepsF R Ks L off W hW hW64).items it).map (toTF R Ks L off o)
      = (((stepsF R Ks L off W hW hW64).items it).map Subtype.val).map (toTO R L off o) := by
    rw [List.map_map]
    rfl
  rw [e, stepsF_items_val]
  exact h1

/-- **A one-key item and its forest item**: the nest item is `std kS a`. -/
def RlF (kS : Option Dig) (a : ItB L) (b : ItF R Ks L) : Prop := RlN R L kS a b.1

theorem toTF_rel (kS : Option Dig) (o : UInt64) (hoff : off kS = o) (a : ItB L) (b : ItF R Ks L)
    (h : RlF R Ks L kS a b) : toTF R Ks L off o b = a.1 :=
  toTO_rel R L kS off o hoff a b.1 h

/-- The forest entry's nest entry. -/
def valE (e : ItF R Ks L × Dig) : NItB R L × Dig := (e.1.1, e.2)

/-- **One-key heads lifted to forest items** under the key `kS ∈ Ks` (stopping at the first that does not fit, as
`WinNest.liftNK`). -/
noncomputable def liftF (kS : Option Dig) (hk : Ks kS) : List TItem → List (ItF R Ks L)
  | [] => []
  | it :: its =>
    haveI := Classical.propDecidable ((NIt.std kS it).Fits R L)
    if h : (NIt.std kS it).Fits R L then ⟨⟨_, h⟩, hk⟩ :: liftF kS hk its else []

theorem liftF_val (kS : Option Dig) (hk : Ks kS) :
    ∀ ts : List TItem, (liftF R Ks L kS hk ts).map Subtype.val = liftNK R L kS ts
  | [] => rfl
  | t :: ts => by
    by_cases hF : (NIt.std kS t).Fits R L
    · rw [liftF, dite_eq_left_of_eq_true (eq_true hF), liftNK, dite_eq_left_of_eq_true (eq_true hF), List.map_cons,
        liftF_val kS hk ts]
    · rw [liftF, dite_eq_right_of_eq_false (eq_false hF), liftNK, dite_eq_right_of_eq_false (eq_false hF)]
      rfl

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (kS, ⟨startMsg domain, hL⟩))

include hc in
/-- **A forest root's chain, mapped to nest items, is `nestEncB`'s chain** (`ForestJ.chainFrom_map`). -/
theorem forest_chain_val (G : QB L → Dig) (its : List (ItF R Ks L)) :
    (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] its).map (valE R Ks L)
      = (nestEncB R kS domain hs L hL).chainFrom G [] (its.map Subtype.val) := by
  have h := chainFrom_map ((forestJ R Ks L st hinj hst).toEnc c) (nestEncB R kS domain hs L hL) Subtype.val
    (forestJ_start kS domain hs hL c hc).symm G its (fun _ _ _ => rfl) []
  rw [List.map_nil] at h
  exact h.symm

/-- **The forest root's link at a related item is `chainEncB kS`'s link.** -/
theorem forest_link_rel (d : Dig) (a : ItB L) (b : ItF R Ks L) (h : RlF R Ks L kS a b) :
    ((forestJ R Ks L st hinj hst).toEnc c).link d b = (chainEncB kS domain hs L hL).link d a := by
  obtain ⟨⟨bv, hbv⟩, hk⟩ := b
  change bv = NIt.std kS a.1 at h
  subst h
  rfl

/-- **The guarded state on the forest IS the guarded state on the mapped nest chain.** -/
theorem gSt_val (s : ℕ) (Wo : UInt64 → ℕ) (cs : List (QB L × Dig) → List (CSub Dig)) (o : UInt64)
    (P : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) :
    gSt (RlF R Ks L kS) s Wo cs (toTF R Ks L off o) P τ
      ↔ gSt (RlN R L kS) s Wo cs (toTO R L off o) P (τ.map (valE R Ks L)) := by
  unfold gSt csSt
  have e1 : (τ.map (valE R Ks L)).map (toTE (toTO R L off o)) = τ.map (toTE (toTF R Ks L off o)) := by
    rw [List.map_map]
    rfl
  rw [e1, ← wsMapTake]
  refine and_congr (exists_congr (fun τ1 => ?_)) Iff.rfl
  rw [List.forall₂_map_right_iff]
  exact Iff.rfl

end Forest

/-! ## 2. The squeeze-run window on a forest root -/

section Sq

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}

/-- **`hround` for the squeeze-run schedule at any reader and steps** (`WinSq.sqW_round` with the reader generic). -/
theorem sqF_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (sxs : List (SqX K L)) (emax : ℕ) (hR : ∀ sx ∈ sxs, sx.Rbr)
    (he : ∀ sx ∈ sxs, sx.e ≤ emax) {β : Type} (A : OC (QB L) Dig β) {It' : Type} (toT : It' → TItem)
    (S : Steps It') (hS : StepsOK W toT S) (P : List (QB L × Dig)) (τ : List (It' × Dig)) (it : It')
    (hbd : ∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (sqAt U sxs A) toT P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → Dig)).toOuterMeasure
      {b | csSt W (sqAt U sxs A) toT P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W (sqSk sxs) (WinSc.scEps emax) toT τ it :=
  csW_round W hW (sqAt U sxs A) (sqSk sxs) (fun P => sqAt_sk U sxs A P) (WinSc.scEps emax)
    (fun P c hc => by
      rw [sqAt] at hc
      obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
      exact sqSub_rbr U hbij sx (hR sx hsx) _)
    (fun P c hc => by
      rw [sqAt] at hc
      obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (he sx hsx))) _)
    (fun P k c _ _ _ _ hc _ _ _ _ hrel => by
      rw [sqAt, List.getElem?_map] at hc
      obtain ⟨sx, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact absurd hrel id)
    toT S hS P τ it hbd hns

/-- **`hround` for the stage window on a forest root** (the guarded state on `stepsF`, window rule `Wf (· + o)`). -/
theorem stSqF_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (kS : Option Dig) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sxs : List (SqX K L)) (emax : ℕ) (hR : ∀ sx ∈ sxs, sx.Rbr)
    (he : ∀ sx ∈ sxs, sx.e ≤ emax) {β : Type} (A : OC (QB L) Dig β) (s : ℕ) (P : List (QB L × Dig))
    (τ : List (ItF R Ks L × Dig)) (it : ItF R Ks L) (hin : csIn s (τ.map Prod.fst))
    (hbd : ∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items)
    (hns : ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P τ) :
    (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
      {b | gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P
        (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))}
      ≤ csE (fun c => Wf (c + o)) (sqSk sxs) (WinSc.scEps emax) (toTF R Ks L off o) τ it :=
  gW_round (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64)
    _ P τ it hin
    (fun hns' => sqF_round U hbij (fun c => Wf (c + o)) (fun _ => hW _) sxs emax hR he A (toTF R Ks L off o)
      (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **`hstab` for the stage window on a forest root**, from the one-key stability of its states at `s` entries of
`chainEncB kS` (`Stages.RunFS.jcsf_defs_stab` / `jcsf_lk_stab`'s form). -/
theorem stSqF_stab {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sxs : List (SqX K L)) {β : Type}
    (A : OC (QB L) Dig β) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kS domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext))
    (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
    (hcF : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = H e.1) :
    (gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P τ
        ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P' τ)
      ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
        (gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
          ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P'
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  gW_stab (chainEncB kS domain hs L hL) ((forestJ R Ks L st hinj hst).toEnc c) (RlF R Ks L kS)
    (forestJ_start kS domain hs hL c hc) (forest_link_rel R Ks L st hinj hst kS domain hs hL c)
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kS o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) (sqAt U sxs A) s (WinSq.sqW_win U sxs A s hwin)
    (fun H1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      rw [sqAt, sqAt]
      refine allSt_sq_congr U (fun c => Wf (c + o)) sxs _ _ _ (fun sx hsx => ?_)
      have hlt := hwin sx hsx
      have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
      have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take sx.a
          = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (sx.a - s) := by
        rw [List.take_append, List.take_of_length_le (by omega), hτl]
      rw [e]
      exact hstab H1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx hsx _)
    H P P' τ qs hcF hin hq hpre hans

/-- **STARTS NOT ESCAPED** at the first `s` heads of a forest root when they have at most `s` items. -/
theorem stSqF_start {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (c : ι) (kS : Option Dig) (off : Option Dig → UInt64) (o : UInt64)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sxs : List (SqX K L)) {β : Type}
    (A : OC (QB L) Dig β) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a) (P : List (QB L × Dig)) (H : QB L → Dig)
    (hd : List (ItF R Ks L)) (hhd : ((hd.take s).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ s) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) P
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hd.take s).flatMap (stepsF R Ks L off Wf hW hW64).items)) :=
  gW_start ((forestJ R Ks L st hinj hst).toEnc c) (RlF R Ks L kS) _ _ _ _ s (WinSq.sqW_win U sxs A s hwin) P H hd hhd

/-- **THE STAGE WINDOW'S EVENT ON A FOREST ROOT** (`WinGd.stW_event` through the `Subtype.val` layer): the event of
`Stages.RunFS.jcsf_sq_alive` on the stage trace of key `kS` is the guarded window's start-not-escaped and end-escaped
on the forest root `c` (start query `(kS, startMsg domain)`), heads `liftF kS` of the stage's operations. -/
theorem stF_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (sxs : List (SqX K L)) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a)
    (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (h1 : ∃ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))).length
      ∧ ¬ sx.St (A.runLog G).2 ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))).take sx.a) [])
    (h2 : ∀ sx ∈ sxs, subSt W1 (sqSub U sx (A.runLog G).2)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  have hm : ∀ hd : List (ItF R Ks L),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)).map
          (valE R Ks L)
        = (nestEncB R kS domain hs L hL).chainFrom G []
          ((hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items) := by
    intro hd
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc, flatMap_stepsF_val]
  obtain ⟨hA, hB⟩ := stW_event U R hL64 kS domain hs hL off o hoff Wf hW hW64 sxs A ops s hwin G RL hP hok hfit hnr hsl
    h1 h2
  rw [gSt_val R Ks L off kS, gSt_val R Ks L off kS, hm, hm, wsMapTake, liftF_val]
  exact ⟨hA, hB⟩

end Sq

/-! ## 3. The stage instances: define draws and LogUp, from a reading -/

section Stage

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The define draws' event at a reading** (`jcsf_defs_bound`'s mapping): a doomed define draw at a reading `τ` of
the stage, with every define polynomial vanishing at its drawn challenges, is `stW_event`'s `h1`/`h2`. -/
theorem stDef_h12 (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hn : ¬ (stgDefSqV P0 m hdrLen absOf Φ dg k).St Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
    (hDV : StgDefAtV U key domain P0 Pof m hdrLen bgaOf absOf Φ G Lg τ) :
    (∃ sx ∈ stgDefsV P0 m hdrLen absOf Φ dg, sx.a ≤ τ.length ∧ ¬ sx.St Lg (τ.take sx.a) [])
      ∧ ∀ sx ∈ stgDefsV P0 m hdrLen absOf Φ dg, subSt W1 (sqSub U sx Lg) τ := by
  refine ⟨?_, ?_⟩
  · have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
    have hkl : k < core.slots.length := by
      rw [hslen, ← (hP ch).2]
      exact List.mem_range.mp (List.mem_filter.mp hk).1
    obtain ⟨q', hq'⟩ : ∃ q', core.slots[k]? = some q' := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨h1, h2⟩ := ZK60.ProtocolClassify.stg_rd_def key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd (hgt ch)
      k q' hq'
    have ha : (stgDefSqV P0 m hdrLen absOf Φ dg k).a = stgDefPos (Pof ch) m hdrLen k :=
      ZK60.ProtocolClassify.stg_stgDefPos (hP ch) m hdrLen k
    refine ⟨_, List.mem_map_of_mem hk, by rw [ha]; exact h2, ?_⟩
    rw [ha, h1]
    exact hn
  · exact ZK60.ProtocolClassify.stg_defs_V U P0 m hdrLen _ Φ dg _ _
      (ZK60.ProtocolClassify.stg_def_rd U key domain P0 Pof m hdrLen _
        (ZK60.ProtocolClassify.stgΦAt P0 m hdrLen Φ _) dg bgaOf G _ _ hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch)
        (ZK60.ProtocolClassify.stgDefAt_of_V U key domain P0 Pof m hdrLen bgaOf _ Φ G _ _ hP hgt hDV))

/-- **LogUp's event at a reading** (`jcsf_lk_bound`'s mapping): a doomed LogUp run at a reading `τ` of the stage, with
its state at the head's challenges, is `stW_event`'s `h1`/`h2`. -/
theorem stLk_h12 (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ) (absOf : QB L → Option (List UInt8))
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hn : ¬ (stgLkSqV m hdrLen e absOf Λ).St Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) [])
    (hLV : StgLkAtV U key domain Pof m hdrLen bgaOf absOf Λ G Lg τ) :
    (∃ sx ∈ [stgLkSqV m hdrLen e absOf Λ], sx.a ≤ τ.length ∧ ¬ sx.St Lg (τ.take sx.a) [])
      ∧ ∀ sx ∈ [stgLkSqV m hdrLen e absOf Λ], subSt W1 (sqSub U sx Lg) τ := by
  obtain ⟨h1, h2⟩ := ZK60.ProtocolClassify.stg_rd_head key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd
  refine ⟨⟨_, List.mem_singleton_self _, h2, ?_⟩, ?_⟩
  · show ¬ (stgLkSqV m hdrLen e absOf Λ).St Lg (τ.take (hdrLen + 4)) []
    rw [h1]
    exact hn
  · intro sx hsx
    rw [List.mem_singleton] at hsx
    subst hsx
    exact (ZK60.ProtocolClassify.stg_lk_V U m hdrLen e _ Λ _ _).mp
      (ZK60.ProtocolClassify.stg_lk_rd U key domain Pof m hdrLen e _ (ZK60.ProtocolClassify.stgΛAt hdrLen Λ _)
        bgaOf G _ _ hdr core ch rs hrd
        (ZK60.ProtocolClassify.stgLkAt_of_V U key domain Pof m hdrLen bgaOf _ Λ G _ _ hLV))

/-- **ONE window for both** (the list `stgDefsV … ++ [stgLkSqV …]`): a reading with a doomed define draw OR a doomed
LogUp run, with both per-reading facts (`StgDefAtV`, `StgLkAtV`), is `stW_event`'s `h1`/`h2` on the joint list. -/
theorem stDL_h12 (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hdoom : (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen absOf Φ dg k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
      ∨ ¬ (stgLkSqV m hdrLen e absOf Λ).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) [])
    (hDV : StgDefAtV U key domain P0 Pof m hdrLen bgaOf absOf Φ G Lg τ)
    (hLV : StgLkAtV U key domain Pof m hdrLen bgaOf absOf Λ G Lg τ) :
    (∃ sx ∈ stgDefsV P0 m hdrLen absOf Φ dg ++ [stgLkSqV m hdrLen e absOf Λ], sx.a ≤ τ.length
        ∧ ¬ sx.St Lg (τ.take sx.a) [])
      ∧ ∀ sx ∈ stgDefsV P0 m hdrLen absOf Φ dg ++ [stgLkSqV m hdrLen e absOf Λ], subSt W1 (sqSub U sx Lg) τ := by
  have hL2 := fun hn => stLk_h12 U key domain Pof m hdrLen bgaOf e absOf Λ G Lg τ hdr core ch rs hrd hn hLV
  refine ⟨?_, ?_⟩
  · rcases hdoom with ⟨k, hk, hn⟩ | hn
    · obtain ⟨⟨sx, hsx, hsx'⟩, -⟩ := stDef_h12 U key domain P0 Pof m hdrLen bgaOf absOf Φ dg hP hgt hgeom G Lg τ hdr
        core ch rs hrd k hk hn hDV
      exact ⟨sx, List.mem_append_left _ hsx, hsx'⟩
    · obtain ⟨⟨sx, hsx, hsx'⟩, -⟩ := hL2 hn
      exact ⟨sx, List.mem_append_right _ hsx, hsx'⟩
  · intro sx hsx
    rcases List.mem_append.mp hsx with hsx | hsx
    · -- the define draws' alive part reads `StgDefAtV` only
      exact ZK60.ProtocolClassify.stg_defs_V U P0 m hdrLen _ Φ dg _ _
        (ZK60.ProtocolClassify.stg_def_rd U key domain P0 Pof m hdrLen _
          (ZK60.ProtocolClassify.stgΦAt P0 m hdrLen Φ _) dg bgaOf G _ _ hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch)
          (ZK60.ProtocolClassify.stgDefAt_of_V U key domain P0 Pof m hdrLen bgaOf _ Φ G _ _ hP hgt hDV)) sx hsx
    · rw [List.mem_singleton] at hsx
      subst hsx
      exact (ZK60.ProtocolClassify.stg_lk_V U m hdrLen e _ Λ _ _).mp
        (ZK60.ProtocolClassify.stg_lk_rd U key domain Pof m hdrLen e _ (ZK60.ProtocolClassify.stgΛAt hdrLen Λ _)
          bgaOf G _ _ hdr core ch rs hrd
          (ZK60.ProtocolClassify.stgLkAt_of_V U key domain Pof m hdrLen bgaOf _ Λ G _ _ hLV))

/-- **`hstab`'s one-key premise for the joint list** (`Stages.RunFS.jcsf_defs_stab`, `jcsf_lk_stab`). -/
theorem stDL_stab0 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (s : ℕ) (hΦ : ∀ k h, VwLoc s (fun v => Φ v k h))
    (hΛ : VwLoc s Λ) {γ : Type} (A : OC (QB L) Dig γ) :
    ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) →
      ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg
          ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ],
        ∀ ext : List (TItem × Dig),
          sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext) := by
  intro G P P' τ qs hc hl hq hpre hans sx hsx ext
  rcases List.mem_append.mp hsx with hsx | hsx
  · exact Stages.RunFS.jcsf_defs_stab key domain hs hL P0 m hdrLen Φ dg s hΦ A G P P' τ qs hc hl hq hpre hans sx hsx
      ext
  · exact Stages.RunFS.jcsf_lk_stab key domain hs hL m hdrLen e Λ s hΛ A G P P' τ qs hc hl hq hpre hans sx hsx ext

end Stage

section StageF

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}

/-- **THE STAGE WINDOW (define draws and LogUp) ON THE FOREST, FROM A READING.** At the stage root `c` of key `kS`
(start query `(kS, startMsg domain)`, offset `off kS = o`), a reading of the stage on the prover's trace with a doomed
define draw or a doomed LogUp run, every define polynomial vanishing at its drawn challenges and LogUp's state at the
head, is the joint window's start-not-escaped and end-escaped, at any log `RL` on which the prover's log reads back. -/
theorem stDLF_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (s : ℕ)
    (hwin : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
      ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ], s < sx.a)
    (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd kS domain L Pof m hdrLen bgaOf G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))) hdr core ch rs)
    (hdoom : (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg k).St
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS)
          (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
      ∨ ¬ (stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).St (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (hdr ++ Block.rootOpsA (Pof ch) core)) [])
    (hDV : StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
    (hLV : StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
        (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
          ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
        (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
          ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨h1, h2⟩ := stDL_h12 U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg e Λ
    hP0 hgt hgeom G (A.runLog G).2 _ hdr core ch rs hrd hdoom hDV hLV
  exact stF_event U R Ks hL64 st hinj hst kS hk domain hs hL c hc off o hoff Wf hW hW64 _ A ops s hwin G RL hP hok hfit
    hnr hsl h1 h2

/-- **`hstab` for the joint stage window on the forest** (`stSqF_stab` at `stDL_stab0`). -/
theorem stDLF_stab {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (s : ℕ) (hΦ : ∀ k h, VwLoc s (fun v => Φ v k h))
    (hΛ : VwLoc s Λ) {β : Type} (A : OC (QB L) Dig β)
    (hwin : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
      ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ], s < sx.a)
    (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
    (hcF : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = H e.1) :
    (gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
          (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
            ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) P τ
        ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
          (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
            ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) P' τ)
      ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
        (gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
            (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
              ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) P
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
          ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
            (sqAt U (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
              ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]) A) (toTF R Ks L off o) P'
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  stSqF_stab U R Ks st hinj hst kS domain hs hL c hc off o hoff Wf hW hW64 _ A s hwin
    (stDL_stab0 kS domain hs hL P0 m hdrLen Φ dg e Λ s hΦ hΛ A) H P P' τ qs hcF hin hq hpre hans

end StageF

/-! ## Non-vacuity -/

section NonVac

/-- **Fixture**: the one-squeeze list lifts to one forest item (key `none ∈ (· = none)`), whose value is
`WinNest.liftNK`'s. -/
theorem stF_ok : ((liftF rAll (· = none) 128 none rfl [.squeeze 0]).map Subtype.val
      = liftNK rAll 128 none [.squeeze 0])
    ∧ (liftF rAll (· = none) 128 none rfl [.squeeze 0]).length = 1 := by
  have hF : (NIt.std none (TItem.squeeze 0)).Fits rAll 128 := ⟨trivial, by decide, id⟩
  refine ⟨liftF_val rAll (· = none) 128 none rfl _, ?_⟩
  rw [liftF, dite_eq_left_of_eq_true (eq_true hF), liftF]
  rfl

/-- **Failure fixture**: a rekey-shaped absorb lifts to NO forest item (the heads stop there). -/
theorem stF_fail : liftF rAll (· = none) 128 none rfl [abs32] = [] := by
  have hF : ¬ (NIt.std none abs32).Fits rAll 128 := fun hF => hF.2.2 abs32_shaped
  rw [liftF, dite_eq_right_of_eq_false (eq_false hF)]

/-- The component's non-vacuity (gate convention): the one-squeeze list lifts to one forest item matching the nest
lift, a rekey-shaped absorb lifts to none, and the windows' cap at `5` is strictly between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List TItem
  premises ts := ∀ t ∈ ts, ¬ rekeyShaped rAll t
  honestAccepts ts := ((liftF rAll (· = none) 128 none rfl ts).map Subtype.val = liftNK rAll 128 none ts)
    ∧ (liftF rAll (· = none) 128 none rfl ts).length = 1
    ∧ liftF rAll (· = none) 128 none rfl [abs32] = []
    ∧ (0 : ℝ≥0∞) < WinSc.scEps 5 ∧ WinSc.scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.squeeze 0], fun t ht => by
    rw [List.mem_singleton] at ht
    subst ht
    exact id, stF_ok.1, stF_ok.2, stF_fail, WinSc.scEps_pos, WinSc.scEps_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
