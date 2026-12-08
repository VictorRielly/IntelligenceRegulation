/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **the multi-block split lemma**: `hoff` of `FDoomK.FirstKind.prob_le_bind` from a
per-entry, compositional account of a replay's log.

IN-C's twin (`RepTwI`) was handled by `RepChI.hoff_kind`: its log is the verifier's hashing of a chain prefix with ONE
inserted block. OUT-C's twin runs IN-C, then 26 blocks, then OUT-C's decode; each block re-asks a prefix of its own
operations (the source part replays a prefix of the frame's operations, the terminal part's bind a prefix of the tower
operations) and interleaves Merkle and tower queries at other keys. A single split does not fit; here the log is
accounted entry by entry, and the accounts compose along binds:

* generic (any chain encoding): `OkE` (an entry is a non-link, an already-logged query, or an on-chain link of the
  realized items with that chain's queries logged before it), **`PosC`** (every entry of a log segment after a prefix
  is `OkE` or at one of at most `n` counted positions), `posC_append`, `posC_mono`, `posC_nil`, `posC_count`;
  the triples `TrpC` (a computation's log is `PosC n` and a post-condition holds of the longer prefix and its value),
  `trpC_ret`, `trpC_mono`, **`trpC_bind`**;
* **`hoff_of_posC`** (THE MULTI-BLOCK SPLIT LEMMA): if at every oracle the replay's log after the adversary's is
  `PosC nX` at the realized chain items, then every off-chain position (`FDoomB.OffAt`) lies in a set of at most `nX`
  positions: `hoff` of `FDoomK.FirstKind.prob_le_bind` at `nX`;
* at the code's chain `chainEncB` with a global operation sequence `W` whose items begin the realized items: `preW`
  (the fresh keyed transcript and `jOpsOC` of `W`'s first `m` operations), `AtW` (a transcript at chain position `m`
  with that chain's queries logged), `preW_log_succ`, `preW_run_succ`, `preW_log_chain`;
  **`jcNewOC_trpC`** (the fresh transcript: position `0`), **`jOpsOC_trpC`** / **`jOpsOC_trpC'`** (`jOpsOC` of the
  next operations of `W`: no counted position, the position advanced), **`reask_trpC`** (a computation whose log is
  `jOpsOC` of a prefix of the next operations, the transcript kept: the source part, the terminal part's bind),
  **`keys_trpC`** (a computation asking only at keys other than the run key: no counted position), `count_trpC` (any
  computation of at most `n` queries: `n` counted positions; the position tag's two peeks).

Named premises: `hW` (the items of `W` begin the realized items; at the twins a fact of the twin's output). None
carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `FSChain.smallChain`, the replay `FDoomB.fxRBad` (one off-chain link)
meets `PosC 1` at every oracle (`posC_count`), so `hoff_of_posC` bounds its off-chain positions by `1`; failure control:
it does not meet `PosC 0` at every oracle (else `hoff_of_posC` would make it the chain, refuted by
`FDoomB.fx_rc_fail`): the counted positions are load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepChI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh

open ZK60 ZK60.Sound ZK60.Exec ZK60.ProtocolClassify ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OnChain OffAt ReplayChain fxRBad fx_rc_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI (onChain_of_idx repOps_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_log_app jOpsOC_run_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ KQ allQ_log)
open Finset

/-! ## 1. The per-entry account and its composition (any chain encoding) -/

section Gen

variable {It Q D : Type} (C : ChainEnc It Q D) (H : Q → D) (its : List It)

/-- **A harmless entry** after the prefix `P`: a non-link, a query already logged, or an on-chain link of the realized
items `its` with that chain's queries logged in `P`. -/
def OkE (P : List (Q × D)) (e : Q × D) : Prop :=
  C.ldec e.1 = none ∨ e.1 ∈ P.map Prod.fst ∨ OnChain C H its P e.1

theorem onChain_mono {P : List (Q × D)} {y : Q} (P' : List (Q × D)) (h : OnChain C H its P y) :
    OnChain C H its (P ++ P') y := by
  obtain ⟨m, it, h1, h2, h3⟩ := h
  exact ⟨m, it, h1, h2, fun z hz => by rw [List.map_append]; exact List.mem_append_left _ (h3 z hz)⟩

theorem okE_mono {P : List (Q × D)} {e : Q × D} (P' : List (Q × D)) (h : OkE C H its P e) :
    OkE C H its (P ++ P') e := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [List.map_append]; exact List.mem_append_left _ h))
  · exact Or.inr (Or.inr (onChain_mono C H its P' h))

/-- **The account of a log segment `LV` after the prefix `P`**: every entry is harmless or at one of at most `n`
counted positions. -/
def PosC (n : ℕ) (P LV : List (Q × D)) : Prop :=
  ∃ X : Finset ℕ, X.card ≤ n ∧ ∀ i e, LV[i]? = some e → i ∈ X ∨ OkE C H its (P ++ LV.take i) e

theorem posC_nil (n : ℕ) (P : List (Q × D)) : PosC C H its n P [] :=
  ⟨∅, Nat.zero_le _, fun i e hi => by simp at hi⟩

theorem posC_mono {n m : ℕ} {P LV : List (Q × D)} (hnm : n ≤ m) (h : PosC C H its n P LV) : PosC C H its m P LV := by
  obtain ⟨X, hc, hp⟩ := h
  exact ⟨X, hc.trans hnm, hp⟩

/-- **Any log of at most `n` entries**: every position counted. -/
theorem posC_count (n : ℕ) (P LV : List (Q × D)) (hl : LV.length ≤ n) : PosC C H its n P LV := by
  refine ⟨Finset.range LV.length, by rw [card_range]; exact hl, fun i e hi => Or.inl ?_⟩
  rw [mem_range]
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hi
  cases hi

/-- **Two segments**: the second's counted positions shifted by the first's length. -/
theorem posC_append {n1 n2 : ℕ} {P L1 L2 : List (Q × D)} (h1 : PosC C H its n1 P L1)
    (h2 : PosC C H its n2 (P ++ L1) L2) : PosC C H its (n1 + n2) P (L1 ++ L2) := by
  obtain ⟨X1, c1, p1⟩ := h1
  obtain ⟨X2, c2, p2⟩ := h2
  refine ⟨X1 ∪ X2.image (fun j => L1.length + j),
    (card_union_le _ _).trans (add_le_add c1 (card_image_le.trans c2)), ?_⟩
  intro i e hi
  by_cases hlt : i < L1.length
  · rw [List.getElem?_append_left hlt] at hi
    rcases p1 i e hi with h | h
    · exact Or.inl (mem_union_left _ h)
    · refine Or.inr ?_
      rw [List.take_append_of_le_length hlt.le]
      exact h
  · obtain ⟨j, rfl⟩ : ∃ j, i = L1.length + j := ⟨i - L1.length, by omega⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hi
    rcases p2 j e hi with h | h
    · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨j, h, rfl⟩))
    · refine Or.inr ?_
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        ← List.append_assoc]
      exact h

/-- **A triple**: the computation's log is `PosC n` after the prefix `P`, and `Qp` holds of the longer prefix and the
computation's value. -/
def TrpC {α : Type} (n : ℕ) (Qp : List (Q × D) → α → Prop) (P : List (Q × D)) (c : OC Q D α) : Prop :=
  PosC C H its n P (c.runLog H).2 ∧ Qp (P ++ (c.runLog H).2) (c.run H)

theorem trpC_ret {α : Type} {Qp : List (Q × D) → α → Prop} {P : List (Q × D)} (a : α) (h : Qp P a) :
    TrpC C H its 0 Qp P (OC.ret a) := by
  refine ⟨posC_nil C H its 0 P, ?_⟩
  show Qp (P ++ []) a
  rw [List.append_nil]
  exact h

theorem trpC_mono {α : Type} {n m : ℕ} {Qp Qp' : List (Q × D) → α → Prop} {P : List (Q × D)} {c : OC Q D α}
    (hnm : n ≤ m) (hQ : ∀ P a, Qp P a → Qp' P a) (h : TrpC C H its n Qp P c) : TrpC C H its m Qp' P c :=
  ⟨posC_mono C H its hnm h.1, hQ _ _ h.2⟩

/-- **The triples compose along a bind.** -/
theorem trpC_bind {α β : Type} {n1 n2 : ℕ} {Q1 : List (Q × D) → α → Prop} {Q2 : List (Q × D) → β → Prop}
    {P : List (Q × D)} (x : OC Q D α) (f : α → OC Q D β) (h1 : TrpC C H its n1 Q1 P x)
    (h2 : ∀ P' a, Q1 P' a → TrpC C H its n2 Q2 P' (f a)) : TrpC C H its (n1 + n2) Q2 P (x.bind f) := by
  obtain ⟨p1, q1⟩ := h1
  obtain ⟨p2, q2⟩ := h2 _ _ q1
  refine ⟨?_, ?_⟩
  · rw [OC.runLog_bind]
    exact posC_append C H its p1 p2
  · rw [OC.runLog_bind, OC.run_bind, ← List.append_assoc]
    exact q2

/-- **THE MULTI-BLOCK SPLIT LEMMA**: if at every oracle the replay's log after the adversary's is `PosC nX` at the
realized chain items, its off-chain positions lie in a set of at most `nX` positions (`hoff` of
`FDoomK.FirstKind.prob_le_bind`). -/
theorem hoff_of_posC (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β) (nX : ℕ)
    (h : ∀ H : Q → D, PosC C H ((heads ((A.bind R).run H)).flatMap S.items) nX (A.runLog H).2
      ((R (A.run H)).runLog H).2) :
    ∀ H : Q → D, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt C S heads A R H t → t ∈ F := by
  intro H
  obtain ⟨X, hX, hp⟩ := h H
  refine ⟨X.image (fun j => (A.runLog H).2.length + j), card_image_le.trans hX, ?_⟩
  rintro t ⟨hle, y, e2, p, hyt, hfr, -, hdec, hnot⟩
  have hlog : ((A.bind R).runLog H).2 = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2 := OC.runLog_bind H A R
  obtain ⟨j, rfl⟩ : ∃ j, t = (A.runLog H).2.length + j := ⟨t - (A.runLog H).2.length, by omega⟩
  have hyt' : ((R (A.run H)).runLog H).2[j]? = some (y, e2) := by
    rw [hlog, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hyt
    exact hyt
  have htake : ((A.bind R).runLog H).2.take ((A.runLog H).2.length + j)
      = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2.take j := by
    rw [hlog, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rcases hp j (y, e2) hyt' with hj | hj
  · exact mem_image.mpr ⟨j, hj, rfl⟩
  · rcases hj with hj | hj | hj
    · have h0 : C.ldec y = none := hj
      rw [hdec] at h0
      cases h0
    · exact absurd (by rw [htake]; exact hj) hfr
    · exact absurd (by rw [htake]; exact hj) hnot

end Gen

/-! ## 2. At the code's chain: the operations of a global sequence `W` -/

section Ops

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (H : QB L → Dig) (its : List (ItB L)) (W : List Op)

/-- **The replay of `W`'s first `m` operations** from the fresh keyed transcript. -/
def preW (m : ℕ) : OC (QB L) Dig Tr := (jcNewOC domain key).bind fun tn => jOpsOC tn (W.take m)

/-- **A transcript at chain position `m`**: the transcript after `W`'s first `m` operations, whose queries are logged
in `P`. -/
def AtW (P : List (QB L × Dig)) (t : Tr) (m : ℕ) : Prop :=
  m ≤ W.length ∧ t = (preW key domain W m).run H
    ∧ ∀ z ∈ ((preW key domain W m).runLog H).2.map Prod.fst, z ∈ P.map Prod.fst

theorem atW_mono {P : List (QB L × Dig)} {t : Tr} {m : ℕ} (P' : List (QB L × Dig)) (h : AtW key domain H W P t m) :
    AtW key domain H W (P ++ P') t m :=
  ⟨h.1, h.2.1, fun z hz => by rw [List.map_append]; exact List.mem_append_left _ (h.2.2 z hz)⟩

theorem preW_log_succ (m k : ℕ) : ((preW key domain W (m + k)).runLog H).2
    = ((preW key domain W m).runLog H).2
      ++ ((jOpsOC ((preW key domain W m).run H) ((W.drop m).take k)).runLog H).2 := by
  unfold preW
  rw [OC.runLog_bind, OC.runLog_bind, OC.run_bind, List.take_add, jOpsOC_log_app, List.append_assoc]

theorem preW_run_succ (m k : ℕ) : (preW key domain W (m + k)).run H
    = (jOpsOC ((preW key domain W m).run H) ((W.drop m).take k)).run H := by
  unfold preW
  rw [OC.run_bind, OC.run_bind, List.take_add, jOpsOC_run_app]

/-- **`preW` logs the verifier's hashing of a prefix of the realized items** when `W`'s items begin them. -/
theorem preW_log_chain (hW : Exec.opItems 0 W <+: its.map Subtype.val) (m : ℕ) :
    ((preW key domain W m).runLog H).2
      = (((chainEncB key domain hs L hL).chainOC (its.take (Exec.opItems 0 (W.take m)).length)).runLog H).2 := by
  refine repOps_log key domain hs hL H (W.take m) _ ?_
  have hp : Exec.opItems 0 (W.take m) <+: its.map Subtype.val :=
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip.opItems_take 0 W m).trans hW
  rw [List.map_take]
  exact (List.prefix_iff_eq_take.mp hp).symm

/-- **The fresh keyed transcript is at position `0`**: its start query is no link. -/
theorem jcNewOC_trpC (P : List (QB L × Dig)) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' tn => AtW key domain H W P' tn 0) P (jcNewOC domain key) := by
  have hn : jcNewOC (L := L) domain key = .ask (key, ⟨startMsg domain, hL⟩) fun d => .ret ⟨d, 0, key⟩ := by
    unfold jcNewOC
    rw [dif_pos hL]
  have hlog : ((jcNewOC (L := L) domain key).runLog H).2
      = [((chainEncB key domain hs L hL).start, H (chainEncB key domain hs L hL).start)] := by
    rw [hn]
    rfl
  have hpre : ((preW key domain W 0).runLog H).2 = ((jcNewOC (L := L) domain key).runLog H).2 := by
    unfold preW
    rw [OC.runLog_bind, List.take_zero, ZK60.J.Run.jOpsOC.eq_1]
    exact List.append_nil _
  refine ⟨⟨∅, Nat.zero_le _, fun i e hi => Or.inr (Or.inl ?_)⟩, Nat.zero_le _, ?_, fun z hz => ?_⟩
  · rw [hlog] at hi
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact (chainEncB key domain hs L hL).ldec_start
    · simp at hi
  · unfold preW
    rw [OC.run_bind, List.take_zero, ZK60.J.Run.jOpsOC.eq_1]
    rfl
  · rw [hpre] at hz
    rw [List.map_append]
    exact List.mem_append_right _ hz

/-- **`jOpsOC` of the next `k` operations of `W` from a transcript at position `m`**: every entry an on-chain link (or
no link), no counted position; the transcript after them is at position `m + k`. -/
theorem jOpsOC_trpC (hW : Exec.opItems 0 W <+: its.map Subtype.val) (P : List (QB L × Dig)) (t : Tr) (m k : ℕ)
    (hA : AtW key domain H W P t m) (hk : m + k ≤ W.length) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' t' => AtW key domain H W P' t' (m + k)) P
      (jOpsOC t ((W.drop m).take k)) := by
  obtain ⟨-, ht, hq⟩ := hA
  have hsplit : ((preW key domain W (m + k)).runLog H).2
      = ((preW key domain W m).runLog H).2 ++ ((jOpsOC t ((W.drop m).take k)).runLog H).2 := by
    rw [preW_log_succ, ← ht]
  have hch := preW_log_chain key domain hs hL H its W hW (m + k)
  rw [hsplit] at hch
  refine ⟨⟨∅, Nat.zero_le _, fun i e hi => Or.inr ?_⟩, hk, ?_, fun z hz => ?_⟩
  · rcases hd : (chainEncB key domain hs L hL).ldec e.1 with _ | p
    · exact Or.inl hd
    · refine Or.inr (Or.inr ?_)
      refine onChain_of_idx (chainEncB key domain hs L hL) H its (Exec.opItems 0 (W.take (m + k))).length
        (((preW key domain W m).runLog H).2.length + i)
        e.1 e.2 p _ ?_ hd ?_
      · rw [← hch, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hi
      · intro z hz
        rw [← hch, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.map_append] at hz
        rw [List.map_append]
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hq z hz)
        · exact List.mem_append_right _ hz
  · rw [preW_run_succ, ← ht]
  · rw [hsplit, List.map_append] at hz
    rw [List.map_append]
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (hq z hz)
    · exact List.mem_append_right _ hz

/-- **`jOpsOC` of operations that begin the rest of `W`.** -/
theorem jOpsOC_trpC' (hW : Exec.opItems 0 W <+: its.map Subtype.val) (P : List (QB L × Dig)) (t : Tr) (m : ℕ)
    (hA : AtW key domain H W P t m) (ops : List Op) (hops : ops <+: W.drop m) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' t' => AtW key domain H W P' t' (m + ops.length)) P
      (jOpsOC t ops) := by
  have hk : m + ops.length ≤ W.length := by
    have := hops.length_le
    rw [List.length_drop] at this
    have := hA.1
    omega
  have h := jOpsOC_trpC key domain hs hL H its W hW P t m ops.length hA hk
  rwa [← List.prefix_iff_eq_take.mp hops] at h

/-- **A computation whose log is `jOpsOC` of a prefix of operations that begin the rest of `W`** (the source part, the
terminal part's bind): no counted position; the transcript at position `m` is kept. -/
theorem reask_trpC {α : Type} (hW : Exec.opItems 0 W <+: its.map Subtype.val) (P : List (QB L × Dig)) (t : Tr)
    (m : ℕ) (hA : AtW key domain H W P t m) (ops : List Op) (hops : ops <+: W.drop m) (c : OC (QB L) Dig α)
    (hc : ∃ n, (c.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' t m) P c := by
  obtain ⟨n, hn⟩ := hc
  have h := jOpsOC_trpC' key domain hs hL H its W hW P t m hA (ops.take n) ((List.take_prefix n ops).trans hops)
  refine ⟨?_, ?_⟩
  · rw [hn]
    exact h.1
  · exact atW_mono key domain H W _ hA

/-- **A computation asking only at keys other than the run key**: no counted position. -/
theorem keys_trpC {α : Type} (Kp : Option Dig → Prop) (hK : ∀ k, Kp k → k ≠ key) (P : List (QB L × Dig))
    (c : OC (QB L) Dig α) (hc : AllQ (KQ Kp) c) :
    PosC (chainEncB key domain hs L hL) H its 0 P (c.runLog H).2 := by
  refine ⟨∅, Nat.zero_le _, fun i e hi => Or.inr (Or.inl ?_)⟩
  have hne : e.1.1 ≠ key := hK _ (allQ_log H hc e (List.mem_of_getElem? hi))
  simp [chainEncB, hne]

/-- **Any computation of at most `n` queries**: `n` counted positions (the position tag's two peeks). -/
theorem count_trpC {α : Type} {Qp : List (QB L × Dig) → α → Prop} (n : ℕ) (P : List (QB L × Dig))
    (c : OC (QB L) Dig α) (hc : c.Bounded n) (hQ : Qp (P ++ (c.runLog H).2) (c.run H)) :
    TrpC (chainEncB key domain hs L hL) H its n Qp P c :=
  ⟨posC_count _ H its n P _ (OC.runLog_length_le H c n hc), hQ⟩

end Ops

/-! ## 3. Non-vacuity -/

section Fix

open ZK60.Lib.FSChain

/-- The off-chain replay's log has one entry at every oracle. -/
theorem fx_bad_len (H : Option (Fin 8 × Bool) → Fin 8) : ((fxRBad (zeroProver.run H)).runLog H).2.length = 1 := rfl

/-- **The off-chain replay meets `PosC 1` at every oracle**, so its off-chain positions number at most `1`. -/
theorem fx_posC1 (H : Option (Fin 8 × Bool) → Fin 8) :
    PosC smallChain H ((smallHeads ((zeroProver.bind fxRBad).run H)).flatMap (oneSteps Bool).items) 1
      (zeroProver.runLog H).2 ((fxRBad (zeroProver.run H)).runLog H).2 :=
  posC_count _ H _ 1 _ _ (le_of_eq (fx_bad_len H))

/-- **Failure control**: it does not meet `PosC 0` at every oracle (it would then be the chain). -/
theorem fx_posC0_fail : ¬ ∀ H : Option (Fin 8 × Bool) → Fin 8,
    PosC smallChain H ((smallHeads ((zeroProver.bind fxRBad).run H)).flatMap (oneSteps Bool).items) 0
      (zeroProver.runLog H).2 ((fxRBad (zeroProver.run H)).runLog H).2 := by
  intro h
  apply fx_rc_fail
  intro H t ht
  obtain ⟨F, hF, hmem⟩ := hoff_of_posC smallChain (oneSteps Bool) smallHeads zeroProver fxRBad 0 h H
  have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
  have := hmem t ht
  rw [hF0] at this
  simp at this

/-- The component's non-vacuity (gate convention): the off-chain replay's account with one counted position holds at
every oracle and gives its `hoff` at `1` through `hoff_of_posC`; without the counted position it fails (failure control,
through `FDoomB.fx_rc_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises H := ((fxRBad (zeroProver.run H)).runLog H).2.length = 1
  honestAccepts H := (∃ F : Finset ℕ, F.card ≤ 1 ∧
      ∀ t, OffAt smallChain (oneSteps Bool) smallHeads zeroProver fxRBad H t → t ∈ F)
    ∧ ¬ ∀ H : Option (Fin 8 × Bool) → Fin 8,
      PosC smallChain H ((smallHeads ((zeroProver.bind fxRBad).run H)).flatMap (oneSteps Bool).items) 0
        (zeroProver.runLog H).2 ((fxRBad (zeroProver.run H)).runLog H).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, fx_bad_len zeroOracle,
    hoff_of_posC smallChain (oneSteps Bool) smallHeads zeroProver fxRBad 1 fx_posC1 zeroOracle, fx_posC0_fail⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh
