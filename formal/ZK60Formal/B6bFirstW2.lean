/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 7, item (d) with Audit L finding 3: **the W2
root's absorption read under its EXACT label, logged before the round's squeezes, and the code's W2 extraction under
`tags .w2`**.

The code (paths under `ops/zkp-mvp/gpu-metal/`): the block's round `k + 1` is
`t.absorb("b6b-bind-w2-before-old-positions", w2_root)` then `challenge_indices` (`native.rs:588-591`); J's is
`t.absorb("joint-classifier-w2-root-before-source-columns", w2_root)` then the positions (`tower/joint.rs:141-144`);
`B6bFirstExec.lean`'s `firstBlockReplay` and `firstJoint` model them.

**What is proved.**
* `absLbl`, **`absLbl_absorb`**: the digest a query absorbs under ONE label (32 bytes of data); the code's absorb of a
  digest under that label reads back as that digest. Absorbs under any other label read as nothing.
* **`nest_chain_absorb_logged`**: on the nest chain (`B6bFirstChain.lean`), if a chain's entries contain the absorb of
  `r` under `lbl`, its queries contain a query `absLbl lbl` reads as `r`. In the code the absorb is an item of the
  chain BEFORE the round's squeezes (it is their chain predecessor), so it is among the queries of any chain prefix
  that reaches the positions.
* **`gYlog_stable_chain`**: hence, for the log-reading W2 message `gYlog (absLbl lbl) …` (`B6bFirstLog.lean`): once a
  chain prefix containing that absorb is logged, a longer log gives the same W2 message on the prover's part of the
  log: the `hstab` premise's content for the W2 reading, from the chain itself, under the exact label.
* `byteArray_toList_eq`, **`ascii_injective`**, `rekeyR_ascii`, **`rekeyStrs_rekey`**, **`stdStrs_not_rekey`**: the
  five hand-off labels are rekey labels; the hand-offs' other labels and the two W2-root labels are not (`decide` on
  the strings, transported by the injectivity of `ascii`; Audit L finding 2).
* `w2ColX`, **`role_auth_eq_extracted`**, `firstW2_auth_eq_extracted`, `firstW2_extract_fail`: the code's W2
  extraction, columns under `merkleEncV (tags .w2)` at the root; outside the one-root failure event every W2 column
  the executable `authenticate` accepts (role `.w2`) is the extracted one; the failure bound.

**Not here.** The decoding of the extracted W2 columns into the message `ν → E` (the RS decoding of the W2 table, as
`decodeRows` for the source); `hstab` stated on `allSt` of the scheduled reader (`cRd`) for the full schedule.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstLog
import ZK60Formal.B6bFirstAH

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Sound

/-! ## An absorb under one label -/

section Lbl

/-- **The digest a query absorbs under the label `lbl`**: an absorb under exactly that label with 32 bytes of data. -/
def absLbl (lbl : List UInt8) {L : ℕ} (y : QB L) : Option Dig :=
  match decodeLink y.2.1 with
  | some (_, ⟨.absorb l x, _⟩) => if l = lbl then digOf? x else none
  | _ => none

/-- **The code's absorb of `r` under `lbl` reads back as `r`.** -/
theorem absLbl_absorb (lbl : List UInt8) {L : ℕ} (k : Option Dig) (s r : Dig) (hl : lbl.length < 2 ^ 64)
    (h : (absorbMsg s lbl r.toList).length ≤ L) :
    absLbl lbl ((k, ⟨absorbMsg s lbl r.toList, h⟩) : QB L) = some r := by
  have hok : (TItem.absorb lbl r.toList).Ok := ⟨hl, by rw [List.Vector.toList_length]; norm_num⟩
  have hd : decodeLink (absorbMsg s lbl r.toList) = some (s, ⟨.absorb lbl r.toList, hok⟩) :=
    decodeLink_msg s ⟨.absorb lbl r.toList, hok⟩
  unfold absLbl
  rw [show ((k, ⟨absorbMsg s lbl r.toList, h⟩) : QB L).2.1 = absorbMsg s lbl r.toList from rfl, hd]
  simp [digOf?_toList]

variable (R : List UInt8 → Bool) (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (L : ℕ) (hL : (startMsg domain).length ≤ L)

/-- **An absorb on the nest chain is among the chain's queries, read under its label.** -/
theorem nest_chain_absorb_logged (G : QB L → Dig) (lbl : List UInt8) (r : Dig) (k : Option Dig)
    (hg : NIt.Fits R L (.std k (.absorb lbl r.toList))) :
    ∀ {τ : List (NItB R L × Dig)} {qs : List (QB L)}, (nestEncB R key0 domain hs L hL).Chain G τ qs →
      ∀ d, (⟨.std k (.absorb lbl r.toList), hg⟩, d) ∈ τ → ∃ y ∈ qs, absLbl lbl y = some r := by
  intro τ qs hc
  induction hc with
  | nil => intro d hd; simp at hd
  | snoc it hc ih =>
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨y, hy, hy'⟩ := ih d hd
      exact ⟨y, List.mem_append_left _ hy, hy'⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      exact absLbl_absorb lbl k _ r hg.1.1 _

end Lbl

/-! ## The W2 reading is frozen once the root's absorb is logged -/

section Stable

variable {E ν : Type} [Field E] (R : List UInt8 → Bool) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L)

/-- **The W2 message read from the log under the exact label is frozen once a chain prefix holding the root's absorb
is logged** (Audit L finding 3): the chain's queries are in the log, so the root's absorption is, and the cut does not
move (`gYlog_stable`). -/
theorem gYlog_stable_chain {M γ : Type} (A : OC (QB L) Dig γ) (lbl : List UInt8) (rootOf : M → Option Dig)
    (xW2 : List (QB L × Dig) → Dig → ν → E) (G : QB L → Dig) {τ : List (NItB R L × Dig)} {qs : List (QB L)}
    (hc : (nestEncB R key0 domain hs L hL).Chain G τ qs) (P P' : List (QB L × Dig)) (hpre : P <+: P')
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (m : M) (k : Option Dig)
    (hroot : ∀ r, rootOf m = some r → ∃ (hg : NIt.Fits R L (.std k (.absorb lbl r.toList))) (d : Dig),
      (⟨.std k (.absorb lbl r.toList), hg⟩, d) ∈ τ) :
    ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P') m
      = ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P) m := by
  refine ZK60.B6b.gYlog_stable A (absLbl lbl) rootOf xW2 P P' hpre m (fun r hr => ?_)
  obtain ⟨hg, d, hd⟩ := hroot r hr
  obtain ⟨y, hy, hy'⟩ := nest_chain_absorb_logged R key0 domain hs L hL G lbl r k hg hc d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
  exact ⟨e, he, hy'⟩

end Stable

/-! ## The code's W2 extraction -/

section W2

open ZK60.Exec.Link
open ZK60.J.Blk (first_one_extract_fail)

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **The extracted W2 columns**: at each position `j`, the column extracted under W2's tag from the log `P` at the
root `r` (depth `depth`). -/
noncomputable def w2ColX (depth : ℕ) (P : List (QB L × Dig)) (r : Dig) (j : ℕ) : Option (ColV L) :=
  (merkleEncV (tags .w2) L h64).extractCol P depth j r

variable {α β : Type}

/-- **One role's extraction**: outside the one-root failure event under the role's tag, every column the executable
`authenticate` accepts for that role against the root is the extracted one. -/
theorem role_auth_eq_extracted (ro : Role) (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags ro) L h64).Opens G h
          (rr (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags ro) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags ro) L h64).extractCol (cutAt absOf (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G))
          ≠ some o.col)
    (s : Shp) (hs : s.role = ro) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags ro) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      (merkleEncV (tags ro) L h64).extractCol (cutAt absOf (rr (A.run G)) (A.runLog G).2) s.codeLog pos
        (rr (A.run G)) = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, hop⟩ := ZK60.J.Blk.authenticate_opensV tags L h64 G s _ pos c hL h
  rw [hs] at hop
  by_contra hne
  exact hX ⟨s.codeLog, pos, _, hop, hq hc, fun h' => hne ⟨hc, h'⟩⟩

/-- **The W2 extraction's failure bound** (one root, W2's tag). -/
theorem firstW2_extract_fail (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rW : α → Dig)
    (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (fun G => ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .w2) L h64).Opens G h
          (rW (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .w2) L h64).extractCol (cutAt absOf (rW (A.run G)) (A.runLog G).2) h j (rW (A.run G))
          ≠ some o.col)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig :=
  first_one_extract_fail _ absOf A rW V T hCm

/-- **An accepted W2 column is the extracted one** (`role_auth_eq_extracted` at `.w2`), read as `w2ColX`. -/
theorem firstW2_auth_eq_extracted (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rW : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .w2) L h64).Opens G h
          (rW (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .w2) L h64).extractCol (cutAt absOf (rW (A.run G)) (A.runLog G).2) h j (rW (A.run G))
          ≠ some o.col)
    (s : Shp) (hs : s.role = .w2) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rW (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      w2ColX tags L h64 s.codeLog (cutAt absOf (rW (A.run G)) (A.runLog G).2) (rW (A.run G)) pos
        = some ⟨c.words, hc⟩ :=
  role_auth_eq_extracted tags L h64 .w2 absOf A rW V G hX s hs pos c hL h hq

end W2

/-! ## The labels (Audit L finding 2) -/

section Labels

/-- `ByteArray.toList`'s loop reads the bytes from `i` on, after the reversed accumulator. -/
theorem byteArray_toList_loop (bs : ByteArray) : ∀ (n i : ℕ) (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop, if_neg (by omega)]
    have hs : bs.data.toList.length = bs.size := Array.length_toList
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ n ih =>
    intro i r h
    have hi : i < bs.size := by omega
    rw [ByteArray.toList.loop, if_pos hi, ih (i + 1) _ (by omega)]
    have hs : bs.data.toList.length = bs.size := Array.length_toList
    have hl : i < bs.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hl]
    have hg : bs.get! i = bs.data.toList[i] := by
      show bs.data[i]! = _
      rw [getElem!_pos bs.data i (by rw [← Array.length_toList]; exact hl), Array.getElem_toList]
    rw [hg]
    simp

/-- **`ByteArray.toList` is the byte array's list.** -/
theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop bs _ 0 [] rfl]
  simp

/-- **`ascii` is injective**: two strings with the same bytes are equal. -/
theorem ascii_injective {s t : String} (h : ascii s = ascii t) : s = t := by
  apply String.toByteArray_inj.mp
  unfold ascii at h
  simp only [String.toUTF8, byteArray_toList_eq] at h
  exact ByteArray.ext (Array.toList_inj.mp h)

/-- The five hand-off labels, as strings. -/
def rekeyStrs : List String :=
  ["b6b-outer-state", "b6b-tower-parent", "b6b-native-rung-parent", "joint-classifier-outer-anchor",
    "b6b-checked-tower-terminal"]

theorem rekeyLabels_eq : rekeyLabels = rekeyStrs.map ascii := rfl

/-- **The rekey predicate on a label's bytes is membership of the string.** -/
theorem rekeyR_ascii (t : String) : rekeyR (ascii t) = decide (t ∈ rekeyStrs) := by
  show List.elem (ascii t) rekeyLabels = decide (t ∈ rekeyStrs)
  rw [Bool.eq_iff_iff, List.elem_iff, decide_eq_true_iff, rekeyLabels_eq, List.mem_map]
  constructor
  · rintro ⟨s, hs, he⟩
    rw [← ascii_injective he]
    exact hs
  · intro ht
    exact ⟨t, ht, rfl⟩

/-- The hand-offs' other labels and the two W2-root labels, as strings. -/
def stdStrs : List String :=
  ["b6b-outer-counter", "b6b-outer-profile-key", "b6b-tower-w3-geometry", "b6b-tower-w4-geometry", "b6b-a-geometry",
    "b6b-h-geometry", "b6b-u-coefficients-in-h", "b6b-w2-geometry", "joint-classifier-outer-key",
    "joint-classifier-outer-draw-count", "joint-classifier-bound-source", "joint-classifier-source-shape",
    "joint-classifier-w2-shape", "joint-classifier-w3-shape", "joint-classifier-w4-shape", "b6b-checked-tower-draws",
    "b6b-bind-w2-before-old-positions", "joint-classifier-w2-root-before-source-columns"]

/-- **Every hand-off label is a rekey label.** -/
theorem rekeyStrs_rekey : ∀ t ∈ rekeyStrs, rekeyR (ascii t) = true := by
  intro t ht
  rw [rekeyR_ascii]
  exact decide_eq_true ht

/-- **No other label of the hand-offs, and neither W2-root label, is a rekey label** (`decide` on the strings, then
`ascii_injective`). The run's remaining labels are not checked here. -/
theorem stdStrs_not_rekey : ∀ t ∈ stdStrs, rekeyR (ascii t) = false := by
  have h : ∀ t ∈ stdStrs, t ∉ rekeyStrs := by decide
  intro t ht
  rw [rekeyR_ascii]
  exact decide_eq_false (h t ht)

end Labels

end ZK60.B6b.TowerExec
