/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L29: **the cut readers on the
keyed forest and their freezing on the step family**, and the member relation guarded by the window.

**The readers.** The later members read the prover's log through named values: W3's table `Vn` and U's row `un` at the
root W2's round `k + 1` message names, BASE's data row `Dn` at W3's, the mask row `Mn` at BASE's mask root, W2's data
`dat` at its statement root. Each is a CUT READER (`cutRd`): at the root `r` a message names (its 32 bytes), any
extractor applied to the prover's log cut at `r`'s first absorption under the round's KEYED label (`absK`: the key's
bytes, then the label, as the keyed reading `toTFK` writes it). The extractor stays a parameter (the closure lanes
plug in the Merkle column extractors, e.g. `Vx.xW2J`).

**Why they freeze.** A cut is frozen once the log holds the root's absorption (`ExtractW16Chain.cutAt_proverLog_stable`).
An absorb of the logged chain has its link query among the chain's queries (`lc_absorb_logged`, the forest twin of
`B6bFirstW2.nest_chain_absorb_logged`), and those are in the log. On a reading of the step family, every round message
a reader has read is such an absorb (`LaterFamRd.lf_fam_msg`), and so is a header absorb before the logged length
(`LaterFamRd.lf_fam_take`): `cutRd_msg`, `cutRd_hdr`.

**The guarded member relation.** `LaterFam.LMemEq` asks the members to agree even on readings shorter than their
window, where a header reader reads past the reading's end (a position that does not exist, so a root that need not be
logged). A member enters the combined state only from its window on (`subSt`: `τ.length < c.a ∨ ..`; `handRel`:
`a < τ.length ∧ ..`), so `LMemEq2` asks the agreement only there: `lf_handL_congr2`, **`lf_fam2`** (`hfam` of
`LaterKWin2.lK2_stabF` from members pairwise `LMemEq2`), `lMemEq2_of_St`.

**What is proved.** `LMemEq2`, `lf_relOf_congr2`, `lf_handL_congr2`, **`lf_fam2`**, `lMemEq2_of_St`; `absK`,
`absK_link`, **`lc_absorb_logged`**; `cutRd`, `cutRd_stable`, `cutRd_of_mem`, **`cutRd_msg`**, **`cutRd_hdr`**,
**`lf_fam_rd_lt`** (a reader from window `a` that has read a message round on a family reading has `a < |τ|`: the
header before `a` is logged). No premise carries a conclusion. No probability bound.

Witness (`nonVacuity`): the guarded relation for a `True` member `lcT` against a `False` member `lcF` (window `1`,
one round) at the empty chain, shorter than their window, and the schedule `[lcT]` is alive there and agrees with
`[lcF]`'s; failure fixture `lc_unguard`: the unguarded
`LaterFam.LMemEq` FAILS for the same pair at the same chain (`st0` there compares `True` with `False`), so the guard is
what lets members differ on readings shorter than their window.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterKWin2

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterCut

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFam JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterFam (lf_allSt_cons LMemEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd (lf_fam_shape lf_fam_msg lf_fam_take lf_cRd_absorbs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

/-! ## 1. The member relation, guarded by the window -/

section Guard

variable {D : Type} (W : UInt64 → ℕ)

/-- **Two members read the same at `τ` from their window on**: the same window; the same `rdAlive` when the chain
reaches the window; the same start claim when the chain passes it. -/
structure LMemEq2 (τ : List (TItem × D)) (c c' : CSub D) : Prop where
  a_eq : c.a = c'.a
  al : c.a ≤ τ.length → (rdAlive W c τ ↔ rdAlive W c' τ)
  st0 : c.a < τ.length → (c.St (τ.take c.a) [] ↔ c'.St (τ.take c'.a) [])

theorem lf_relOf_congr2 (τ : List (TItem × D)) {cs cs' : List (CSub D)} (h : List.Forall₂ (LMemEq2 W τ) cs cs') :
    relOf W cs τ ↔ relOf W cs' τ := by
  cases h with
  | nil => exact Iff.rfl
  | @cons c c' _ _ hc _ =>
    show handRel W c.a c.St τ ↔ handRel W c'.a c'.St τ
    unfold handRel
    rw [← hc.a_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h := hc.st0 h1
      rw [← hc.a_eq] at h
      exact ⟨h1, h2, fun h4 => h3 (h.mpr h4)⟩
    · rintro ⟨h1, h2, h3⟩
      have h := hc.st0 h1
      rw [← hc.a_eq] at h
      exact ⟨h1, h2, fun h4 => h3 (h.mp h4)⟩

/-- **Members pairwise read the same from their windows on: the hand-off schedules' combined states agree.** -/
theorem lf_handL_congr2 (τ : List (TItem × D)) {cs cs' : List (CSub D)} (h : List.Forall₂ (LMemEq2 W τ) cs cs') :
    allSt W (handL W cs) τ ↔ allSt W (handL W cs') τ := by
  induction h with
  | nil => exact Iff.rfl
  | @cons c c' cs cs' hc ht ih =>
    rw [handL, handL, lf_allSt_cons, lf_allSt_cons, ih]
    refine and_congr ?_ Iff.rfl
    show (τ.length < c.a ∨ rdAlive W c τ ∨ relOf W cs τ) ↔ (τ.length < c'.a ∨ rdAlive W c' τ ∨ relOf W cs' τ)
    rw [← hc.a_eq]
    by_cases hlt : τ.length < c.a
    · exact ⟨fun _ => Or.inl hlt, fun _ => Or.inl hlt⟩
    · exact or_congr Iff.rfl (or_congr (hc.al (by omega)) (lf_relOf_congr2 W τ ht))

/-- **`hfam` of `LaterKWin2.lK2_stabF` from the members**, guarded by their windows. -/
theorem lf_fam2 [Fintype D] [Nonempty D] [DecidableEq D] {It' Q : Type} (C : ChainEnc It' Q D) (toT : It' → TItem)
    (S : Steps It') (s : ℕ) (cs : List (Q × D) → List (CSub D))
    (hmem : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ L, JFam toT S τ L → List.Forall₂ (LMemEq2 W L) (cs P) (cs P')) :
    JFamEq C toT S s (fun P X => allSt W (handL W (cs P)) X) :=
  fun H P P' τ qs hc hs hq hpre hans L hL =>
    propext (lf_handL_congr2 W L (hmem H P P' τ qs hc hs hq hpre hans L hL))

/-- **`LMemEq2` from the states**: same window and rounds, and, when the chain reaches the window, the states agree
at the header on the rounds the reader reads from the window on (and at the start). -/
theorem lMemEq2_of_St (τ : List (TItem × D)) (c c' : CSub D) (ha : c.a = c'.a) (hR : c.R = c'.R)
    (hS : c.a ≤ τ.length → ∀ ptr, (ptr = [] ∨ ∃ pm ds, cRd c.R W (τ.drop c.a) = some (ptr, pm, ds)) →
      (c.St (τ.take c.a) ptr ↔ c'.St (τ.take c.a) ptr)) : LMemEq2 W τ c c' := by
  refine ⟨ha, fun hle => ?_, fun hlt => ?_⟩
  · unfold rdAlive
    rw [← ha, ← hR]
    refine and_congr Iff.rfl ?_
    rcases h : cRd c.R W (τ.drop c.a) with _ | ⟨ptr, pm, ds⟩
    · exact Iff.rfl
    · exact hS hle ptr (Or.inr ⟨pm, ds, h⟩)
  · rw [← ha]
    exact hS hlt.le [] (Or.inl rfl)

end Guard

/-! ## 2. Absorbs of the logged forest chain are logged queries -/

section Logged

/-- **The digest a query absorbs under the KEYED label `lbl`**: an absorb whose query key's bytes followed by its
label are `lbl` (the label `toTFK` reads), with 32 bytes of data. -/
def absK (lbl : List UInt8) {L : ℕ} (y : QB L) : Option Dig :=
  match decodeLink y.2.1 with
  | some (_, ⟨.absorb l x, _⟩) => if keyBytes y.1 ++ l = lbl then digOf? x else none
  | _ => none

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)

/-- **A forest link read as a keyed absorb**: if the item reads (keyed) as an absorb of `x` under `lbl` and `x` is a
digest `r`, its link query reads back `r` under `lbl`. -/
theorem absK_link {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (dd : Dig) (it : ItF R Ks L) (lbl x : List UInt8) (r : Dig)
    (hit : toTFK R Ks L off it = TItem.absorb lbl x) (hr : digOf? x = some r) :
    absK lbl ((forestJ R Ks L st hinj hst).link dd it) = some r := by
  obtain ⟨⟨t, ht⟩, hk⟩ := it
  cases t with
  | std k t =>
    cases t with
    | absorb l x0 =>
      have e : toTFK R Ks L off ⟨⟨.std k (.absorb l x0), ht⟩, hk⟩ = TItem.absorb (keyBytes k ++ l) x0 := rfl
      rw [e, TItem.absorb.injEq] at hit
      obtain ⟨rfl, rfl⟩ := hit
      have hd : decodeLink ((⟨TItem.absorb l x0, ht.1⟩ : It).1.msg dd) = some (dd, ⟨TItem.absorb l x0, ht.1⟩) :=
        decodeLink_msg dd _
      unfold absK
      rw [show ((forestJ R Ks L st hinj hst).link dd ⟨⟨.std k (.absorb l x0), ht⟩, hk⟩).2.1
        = (⟨TItem.absorb l x0, ht.1⟩ : It).1.msg dd from rfl, hd,
        show ((forestJ R Ks L st hinj hst).link dd ⟨⟨.std k (.absorb l x0), ht⟩, hk⟩).1 = k from rfl]
      simpa using hr
    | squeeze c =>
      have e : toTFK R Ks L off ⟨⟨.std k (.squeeze c), ht⟩, hk⟩ = TItem.squeeze (c + off k) := rfl
      rw [e] at hit
      cases hit
  | rekey k prev l =>
    have e : toTFK R Ks L off ⟨⟨.rekey k prev l, ht⟩, hk⟩ = TItem.absorb l (keyBytes k ++ prev.toList) := rfl
    rw [e, TItem.absorb.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    exfalso
    unfold digOf? at hr
    split at hr
    · rename_i h
      rw [List.length_append, List.Vector.toList_length] at h
      cases k <;> simp [keyBytes] at h
    · cases hr

/-- **An absorb of a forest chain is among the chain's queries, read under its keyed label** (the forest twin of
`B6bFirstW2.nest_chain_absorb_logged`). -/
theorem lc_absorb_logged {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (G : QB L → Dig) (c : ι) (lbl x : List UInt8) (r : Dig)
    (hr : digOf? x = some r) :
    ∀ {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}, ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs →
      ∀ d, (TItem.absorb lbl x, d) ∈ τ.map (toTE (toTFK R Ks L off)) → ∃ y ∈ qs, absK lbl y = some r := by
  intro τ qs hc
  induction hc with
  | nil => intro d hd; simp at hd
  | snoc it hc ih =>
    intro d hd
    rw [List.map_append, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨y, hy, hy'⟩ := ih d hd
      exact ⟨y, List.mem_append_left _ hy, hy'⟩
    · rw [List.map_singleton, List.mem_singleton] at hd
      have hit : toTFK R Ks L off it = TItem.absorb lbl x := (congrArg Prod.fst hd).symm
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      exact absK_link R Ks L off st hinj hst _ it lbl x r hit hr

end Logged

/-! ## 3. The cut readers and their freezing -/

section Cut

variable {L : ℕ} {γ β : Type} (A : OC (QB L) Dig γ)

/-- **A cut reader**: at the root `r` the message `m` names (its 32 bytes), the extractor `x` applied to the prover's
log cut at `r`'s first absorption under the keyed label `lbl`; `dflt` if `m` names no root. -/
def cutRd (lbl : List UInt8) (x : List (QB L × Dig) → Dig → β) (dflt : β) (P : List (QB L × Dig))
    (m : List UInt8) : β :=
  match digOf? m with
  | some r => x (cutAt (absK lbl) r (proverLog A P)) r
  | none => dflt

/-- **A cut reader is frozen once the log holds the root's absorption.** -/
theorem cutRd_stable (lbl : List UInt8) (x : List (QB L × Dig) → Dig → β) (dflt : β) (P P' : List (QB L × Dig))
    (hpre : P <+: P') (m : List UInt8) (h : ∀ r, digOf? m = some r → ∃ e ∈ P, absK lbl e.1 = some r) :
    cutRd A lbl x dflt P' m = cutRd A lbl x dflt P m := by
  unfold cutRd
  rcases hr : digOf? m with _ | r
  · rfl
  · simp only
    rw [cutAt_proverLog_stable A (absK lbl) r P P' hpre (h r hr)]

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **A cut reader at an absorb of the logged chain is frozen** (the chain's queries are in the log). -/
theorem cutRd_of_mem (lbl : List UInt8) (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (m : List UInt8) (d : Dig)
    (hm : (TItem.absorb lbl m, d) ∈ τ.map (toTE (toTFK R Ks L off))) :
    cutRd A lbl x dflt P' m = cutRd A lbl x dflt P m := by
  refine cutRd_stable A lbl x dflt P P' hpre m (fun r hr => ?_)
  obtain ⟨y, hy, hy'⟩ := lc_absorb_logged R Ks L off st hinj hst G c lbl m r hr hc d hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
  exact ⟨e, he, hy'⟩

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **A cut reader at a round message read on a reading of the step family is frozen** (from any window `a`). -/
theorem cutRd_msg (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ)
    {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W (Lr.drop a) = some (ptr, pm, ds)) (i : ℕ) (m : List UInt8) (ds' : List Dig)
    (hi : ptr[i]? = some (m, ds')) (hm : Rr.hasMsg i = true) :
    cutRd A (Rr.lab i) x dflt P' m = cutRd A (Rr.lab i) x dflt P m := by
  obtain ⟨d, hd⟩ := lf_fam_msg R Ks L off Wf hW hW64 τ Lr hL Rr W a h i m ds' hi hm
  exact cutRd_of_mem A R Ks off st hinj hst (Rr.lab i) x dflt G c hc P P' hq hpre m d hd

/-- **A cut reader at a header absorb before the logged length is frozen** (position `p < |τ|` of a family
reading). -/
theorem cutRd_hdr (lbl : List UInt8) (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (p : ℕ) (hp : p < τ.length)
    (m : List UInt8) (d : Dig) (he : Lr[p]? = some (TItem.absorb lbl m, d)) :
    cutRd A lbl x dflt P' m = cutRd A lbl x dflt P m := by
  have hpf := lf_fam_take R Ks L off Wf hW hW64 τ Lr hL (p + 1) hp
  have he' : (Lr.take (p + 1))[p]? = some (TItem.absorb lbl m, d) := by
    rw [List.getElem?_take_of_lt (by omega)]
    exact he
  exact cutRd_of_mem A R Ks off st hinj hst lbl x dflt G c hc P P' hq hpre m d
    (hpf.subset (List.mem_of_getElem? he'))

/-- **A reader from window `a` that has read a message round on a family reading starts inside the logged chain**
(`a < |τ|`): its header, the first `a` entries, is logged. -/
theorem lf_fam_rd_lt {τ : List (ItF R Ks L × Dig)} (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ)
    {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W (Lr.drop a) = some (ptr, pm, ds)) (i : ℕ) (m : List UInt8) (ds' : List Dig)
    (hi : ptr[i]? = some (m, ds')) (hm : Rr.hasMsg i = true) : a < τ.length := by
  obtain ⟨j, ext, rfl, hx⟩ := lf_fam_shape R Ks L off Wf hW hW64 τ Lr hL
  set τ' := τ.map (toTE (toTFK R Ks L off)) with hτ'
  have hl : τ'.length = τ.length := List.length_map _
  have hdrop : ∀ (l : List (TItem × Dig)) (e : TItem × Dig), e ∈ l.drop a → a < l.length := by
    intro l e he
    have := List.length_pos_of_mem he
    rw [List.length_drop] at this
    omega
  rcases hx with rfl | ⟨rfl, hk | hk⟩
  · obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h i m ds' hi hm
    have h1 := hdrop _ _ hd
    rw [List.append_nil, List.length_take] at h1
    omega
  · rw [← hl, List.take_length, List.drop_append] at h
    obtain ⟨pm', ds'', h'⟩ := lf_cRd_absorbs Rr W _ _ (fun e he => hk e (List.mem_of_mem_drop he)) h
    obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h' i m ds' hi hm
    have := hdrop _ _ hd
    omega
  · rw [← hl, List.take_length, List.drop_append] at h
    obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h i m ds' hi hm
    rcases List.mem_append.mp hd with hd | hd
    · have := hdrop _ _ hd
      omega
    · obtain ⟨c, hc⟩ := hk _ (List.mem_of_mem_drop hd)
      cases hc

end Cut

/-! ## 4. Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (w1 wcR1 wcE1)

/-- A member with window `1` whose state is `True`. -/
noncomputable def lcT : CSub (Fin 64) := ⟨1, wcR1, wcE1, fun _ _ => True, fun _ => False⟩

/-- The same member with state `False`. -/
noncomputable def lcF : CSub (Fin 64) := ⟨1, wcR1, wcE1, fun _ _ => False, fun _ => False⟩

/-- The guarded relation for the `True` member against the `False` member at the empty chain (shorter than their
window `1`). -/
theorem lc_guard : LMemEq2 w1 ([] : List (TItem × Fin 64)) lcT lcF :=
  ⟨rfl, fun h => absurd h (by show ¬ 1 ≤ 0; omega), fun h => absurd h (by show ¬ 1 < 0; omega)⟩

theorem lc_alive : allSt w1 (handL w1 [lcT]) ([] : List (TItem × Fin 64)) := by
  rw [handL, handL, lf_allSt_cons]
  exact ⟨Or.inl (by show 0 < 1; omega), fun k c hc => by simp at hc⟩

/-- **Failure fixture**: the UNGUARDED relation fails for the same pair at the same chain (its start claims compare
`True` with `False`), so the guard is what lets members differ on readings shorter than their window. -/
theorem lc_unguard : ¬ LMemEq w1 ([] : List (TItem × Fin 64)) lcT lcF := fun h => h.st0.mp trivial

/-- The component's non-vacuity (gate convention): the guarded relation `lc_guard` holds for `[lcT]` against `[lcF]`
at the empty chain, and the schedule `[lcT]` is alive there and agrees with `[lcF]`'s (`lf_handL_congr2`); failure
fixture `lc_unguard`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := List.Forall₂ (LMemEq2 w1 ([] : List (TItem × Fin 64))) [lcT] [lcF]
    ∧ ¬ LMemEq w1 ([] : List (TItem × Fin 64)) lcT lcF
  honestAccepts _ := allSt w1 (handL w1 [lcT]) ([] : List (TItem × Fin 64))
    ∧ (allSt w1 (handL w1 [lcT]) ([] : List (TItem × Fin 64)) ↔ allSt w1 (handL w1 [lcF]) [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨List.Forall₂.cons lc_guard List.Forall₂.nil, lc_unguard⟩, lc_alive,
    lf_handL_congr2 w1 [] (List.Forall₂.cons lc_guard List.Forall₂.nil)⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterCut
