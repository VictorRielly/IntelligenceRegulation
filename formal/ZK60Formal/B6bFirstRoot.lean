/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 8, item (d): **the W2 root read by the
scheduled reader comes from an absorb ON the chain**, so the `hroot` premise of `gYlog_stable_chain`
(`B6bFirstW2.lean`) is discharged from the schedule.

**What is proved.**
* `RdMsgOk`, `rdMsgOk_step`, `rdMsgOk_foldl`, **`cRd_msg_mem`** (generic, any rounds `R`, any widths `W`, D102): every
  round message the scheduled reader `cRd` (`ExecComposeFS.lean`) has read, round `i` with a message, is the data of an
  absorb under round `i`'s label `R.lab i` among the entries it read. (The reader takes a round's message only from an
  absorb under that round's label, between rounds; a round with a message completes only after one.)
* `nest_entry_std` : on the nest chain (`B6bFirstChain.lean`), an entry read as an absorb under a label that is NOT a
  rekey label is a `std` absorb of the same label and data (a hand-off reads as an absorb under a rekey label).
* **`hroot_of_cRd`**: hence, if the reader of a sub-protocol whose window starts at `a` on the nest chain's code items
  has read round `i` (with a message, label `lbl`, not a rekey label) as the 32 bytes of `r`, the chain holds the `std`
  absorb of `r` under `lbl`: exactly `gYlog_stable_chain`'s `hroot`. With `stdStrs_not_rekey` the two W2-root labels
  (`b6b-bind-w2-before-old-positions`, `joint-classifier-w2-root-before-source-columns`) qualify.
* `w2Tab`, `w2MsgOf` (generic): the extracted W2 columns as the W2 table (row `r` at position `j`: word `r` of the
  column, `0` when no column is extracted), and the W2 message as its decoding (`decodeRows`, as for the source).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstW2

set_option autoImplicit false

namespace ZK60.Exec

/-! ## The scheduled reader's messages come from absorbs -/

section ReaderMsg

variable {D : Type}

/-- **The reader's messages so far are absorbs among `es`**: each read round with a message is the data of an absorb
under that round's label in `es`, and so is a pending message (for the round in progress). -/
def RdMsgOk (R : Rounds) (es : List (TItem × D)) : CRS D → Prop
  | none => True
  | some (ptr, pm, _) => (∀ i x ds', ptr[i]? = some (x, ds') → R.hasMsg i = true → ∃ d, (TItem.absorb (R.lab i) x, d) ∈ es)
      ∧ (∀ x, pm = some x → ∃ d, (TItem.absorb (R.lab ptr.length) x, d) ∈ es)

theorem rdMsgOk_mono (R : Rounds) {es es' : List (TItem × D)} (h : ∀ e ∈ es, e ∈ es') :
    ∀ st : CRS D, RdMsgOk R es st → RdMsgOk R es' st
  | none, _ => trivial
  | some (ptr, pm, ds), ⟨h1, h2⟩ => by
    refine ⟨fun i x ds' hi hm => ?_, fun x hx => ?_⟩
    · obtain ⟨d, hd⟩ := h1 i x ds' hi hm
      exact ⟨d, h _ hd⟩
    · obtain ⟨d, hd⟩ := h2 x hx
      exact ⟨d, h _ hd⟩

/-- **One reader step keeps the messages' provenance.** -/
theorem rdMsgOk_step (R : Rounds) (W : UInt64 → ℕ) (es : List (TItem × D)) (st : CRS D) (e : TItem × D)
    (h : RdMsgOk R es st) : RdMsgOk R (es ++ [e]) (cRdStep R W st e) := by
  have hl : ∀ st', RdMsgOk R es st' → RdMsgOk R (es ++ [e]) st' :=
    rdMsgOk_mono R (fun x hx => List.mem_append_left _ hx)
  obtain ⟨it, dg⟩ := e
  rcases st with _ | ⟨ptr, pm, ds⟩
  · trivial
  obtain ⟨h1, h2⟩ := h
  cases it with
  | absorb l x =>
    by_cases hn : R.n ≤ ptr.length
    · have e : cRdStep R W (some (ptr, pm, ds)) (.absorb l x, dg) = some (ptr, pm, ds) := by
        simp only [cRdStep, if_pos hn]
      rw [e]
      exact hl _ ⟨h1, h2⟩
    · rcases pm with _ | x0
      · rcases ds with _ | ⟨d0, ds0⟩
        · by_cases hc : R.hasMsg ptr.length = true ∧ l = R.lab ptr.length
          · have e : cRdStep R W (some (ptr, none, [])) (.absorb l x, dg) = some (ptr, some x, []) := by
              simp only [cRdStep, if_neg hn, if_pos hc]
            rw [e]
            refine ⟨fun i x' ds' hi hm => ?_, fun x' hx' => ?_⟩
            · obtain ⟨d, hd⟩ := h1 i x' ds' hi hm
              exact ⟨d, List.mem_append_left _ hd⟩
            · simp only [Option.some.injEq] at hx'
              subst hx'
              refine ⟨dg, List.mem_append_right _ ?_⟩
              rw [← hc.2]
              exact List.mem_singleton_self _
          · have e : cRdStep R W (some (ptr, none, [])) (.absorb l x, dg) = none := by
              simp only [cRdStep, if_neg hn, if_neg hc]
            rw [e]
            trivial
        · have e : cRdStep R W (some (ptr, none, d0 :: ds0)) (.absorb l x, dg) = none := by
            simp only [cRdStep, if_neg hn]
          rw [e]
          trivial
      · have e : cRdStep R W (some (ptr, some x0, ds)) (.absorb l x, dg) = none := by
          simp only [cRdStep, if_neg hn]
        rw [e]
        trivial
  | squeeze k =>
    simp only [cRdStep]
    split_ifs with hn hc hw
    · exact hl _ ⟨h1, h2⟩
    · -- the round completes
      refine ⟨fun i x' ds' hi hm => ?_, fun x' hx' => by simp at hx'⟩
      rcases lt_or_ge i ptr.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        obtain ⟨d, hd⟩ := h1 i x' ds' hi hm
        exact ⟨d, List.mem_append_left _ hd⟩
      · have hlen : i < (ptr ++ [(pm.getD [], ds ++ [dg])]).length := by
          by_contra hc'
          rw [List.getElem?_eq_none (by omega)] at hi
          cases hi
        simp only [List.length_append, List.length_singleton] at hlen
        obtain rfl : i = ptr.length := by omega
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, -⟩ := hi
        have hpm : pm.isSome = true := by rw [← hc.1]; exact hm
        obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hpm
        obtain ⟨d, hd⟩ := h2 x0 rfl
        exact ⟨d, List.mem_append_left _ hd⟩
    · exact ⟨fun i x' ds' hi hm => by
          obtain ⟨d, hd⟩ := h1 i x' ds' hi hm
          exact ⟨d, List.mem_append_left _ hd⟩,
        fun x' hx' => by
          obtain ⟨d, hd⟩ := h2 x' hx'
          exact ⟨d, List.mem_append_left _ hd⟩⟩
    · trivial

theorem rdMsgOk_foldl (R : Rounds) (W : UInt64 → ℕ) :
    ∀ (es acc : List (TItem × D)) (st : CRS D), RdMsgOk R acc st →
      RdMsgOk R (acc ++ es) (es.foldl (cRdStep R W) st)
  | [], acc, st, h => by simpa using h
  | e :: es, acc, st, h => by
    rw [List.foldl_cons]
    have := rdMsgOk_foldl R W es (acc ++ [e]) _ (rdMsgOk_step R W acc st e h)
    rwa [List.append_assoc, List.singleton_append] at this

/-- **Every round message the reader has read is an absorb under the round's label among the entries it read.** -/
theorem cRd_msg_mem (R : Rounds) (W : UInt64 → ℕ) (es : List (TItem × D)) {ptr : List (List UInt8 × List D)}
    {pm : Option (List UInt8)} {ds : List D} (h : cRd R W es = some (ptr, pm, ds)) (i : ℕ) (x : List UInt8)
    (ds' : List D) (hi : ptr[i]? = some (x, ds')) (hm : R.hasMsg i = true) :
    ∃ d, (TItem.absorb (R.lab i) x, d) ∈ es := by
  have h0 : RdMsgOk R ([] : List (TItem × D)) (some ([], none, [])) :=
    ⟨fun i x ds' hi _ => by simp at hi, fun x hx => by simp at hx⟩
  have := rdMsgOk_foldl R W es [] _ h0
  rw [List.nil_append] at this
  unfold cRd at h
  rw [h] at this
  exact this.1 i x ds' hi hm

end ReaderMsg

end ZK60.Exec

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Sound

/-! ## On the nest chain -/

section Root

variable (R : List UInt8 → Bool) (L : ℕ)

/-- **An entry read as an absorb under a non-rekey label is a `std` absorb** of that label and data. -/
theorem nest_entry_std (it : NItB R L) (lbl x : List UInt8) (hR : R lbl = false)
    (h : toTN R L it = TItem.absorb lbl x) :
    ∃ (k : Option Dig) (hg : NIt.Fits R L (.std k (.absorb lbl x))), it = ⟨.std k (.absorb lbl x), hg⟩ := by
  obtain ⟨t, ht⟩ := it
  cases t with
  | std k t =>
    simp only [toTN] at h
    subst h
    exact ⟨k, ht, rfl⟩
  | rekey k prev l =>
    simp only [toTN, TItem.absorb.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd ht.1 (by rw [hR]; simp)

variable (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`hroot` from the schedule**: if a sub-protocol's reader (window at `a`) on the nest chain's code items has read
round `i` (with a message, label `R.lab i = lbl`, not a rekey label) as the 32 bytes of `r`, the chain holds the `std`
absorb of `r` under `lbl`. -/
theorem hroot_of_cRd (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ) (G : QB L → Dig) (heads : List (NItB R L))
    (S : Steps (NItB R L)) {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W ((cChain (nestEncB R key0 domain hs L hL) (toTN R L) S G heads).drop a) = some (ptr, pm, ds))
    (i : ℕ) (r : Dig) (ds' : List Dig) (hi : ptr[i]? = some (r.toList, ds')) (hm : Rr.hasMsg i = true)
    (hR : R (Rr.lab i) = false) :
    ∃ (k : Option Dig) (hg : NIt.Fits R L (.std k (.absorb (Rr.lab i) r.toList))) (d : Dig),
      (⟨.std k (.absorb (Rr.lab i) r.toList), hg⟩, d)
        ∈ (nestEncB R key0 domain hs L hL).chainFrom G [] (heads.flatMap S.items) := by
  obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h i r.toList ds' hi hm
  have hd' := List.mem_of_mem_drop hd
  unfold cChain at hd'
  obtain ⟨⟨it, d'⟩, hmem, he⟩ := List.mem_map.mp hd'
  simp only [toTE, Prod.mk.injEq] at he
  obtain ⟨k, hg, rfl⟩ := nest_entry_std R L it (Rr.lab i) r.toList hR he.1
  exact ⟨k, hg, d', hmem⟩

end Root

/-! ## The W2 message from the extracted columns -/

section Msg

variable {K : Type} [Field K] {L : ℕ}

/-- **The W2 table from the extracted columns** (generic in the column reader `rd`: the code's W2 columns carry
`(rows + 1)·2` base words, read as `Fp2` row values): row `r` at position `j` is `rd` of the column extracted at `j`'s
domain index, `0` where none is extracted. -/
noncomputable def w2Tab {ι Rw : Type} (rd : List Fp → Rw → K) (pos : ι → ℕ) (cols : ℕ → Option (ZK60.Exec.Link.ColV L)) :
    Rw → ι → K :=
  fun r j => match cols (pos j) with
    | some c => rd c.1 r
    | none => 0

/-- **The W2 message** the first rung hands down: the decoding of the extracted W2 table (`decodeRows`, as for the
source table). -/
noncomputable def w2MsgOf {ι μ Rw : Type} [Fintype ι] (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rd : List Fp → Rw → K)
    (pos : ι → ℕ) (cols : ℕ → Option (ZK60.Exec.Link.ColV L)) : Rw → μ → K :=
  ZK60.Sound.decodeRows enc e (w2Tab rd pos cols)

/-- **At a position whose column is extracted, the table is the column read**: with `firstW2_auth_eq_extracted`, the
table at an accepted position is the accepted column's words. -/
theorem w2Tab_some {ι Rw : Type} (rd : List Fp → Rw → K) (pos : ι → ℕ) (cols : ℕ → Option (ZK60.Exec.Link.ColV L))
    (j : ι) (c : ZK60.Exec.Link.ColV L) (h : cols (pos j) = some c) (r : Rw) : w2Tab rd pos cols r j = rd c.1 r := by
  simp only [w2Tab, h]

end Msg

end ZK60.B6b.TowerExec
