/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 5, item (e) of Audit J (finding 2): **the
code's nested `new_tagged` transcripts are ONE hash chain**, with the child continuing from the clone's state.

The code (paths under `ops/zkp-mvp/gpu-metal/`, read 2026-12-03 at `08b28a8df`):
* the block: the bind on the clone, then `new_tagged("b6b-source-bat-outer-anchor", K_open)` absorbs the profile key,
  `"b6b-outer-state"` = the clone's state, the draw counter (`source.rs:251-314`); `Tower::context`:
  `new_tagged("b6b-native-tower-plan", K_open)` absorbs `"b6b-tower-parent"` = the anchor's state, then W3's and W4's
  shapes (`tower.rs:596-605`); the first rung's transcript `new_tagged(OPENING_PROFILE, K_open)` absorbs
  `"b6b-native-rung-parent"` = the context's state, then the A, H, U and W2 geometries (`native.rs:576-586`);
* J: `new_tagged(JOINT_OPENING, K_joint)` absorbs the outer key, `"joint-classifier-outer-anchor"` = the clone's state,
  the draw count, J's root and the four shapes (`joint.rs:90-131`);
* back in the parent: `"b6b-checked-tower-terminal"` = the child's terminal state, then its draw count
  (`tower.rs:1131-1133`).
`B6bTowerExec.lean`'s `bindBlock`, `context`, `bindJoint`, `absorbTerminal` and `B6bFirstExec.lean`'s `firstT0` model
them.

**The encoding.** A new transcript starts from a fixed query (`H(K; "hashline-v1/" ‖ domain)`), not from its parent, so
`ExecTranscript.lean`'s one-transcript `ChainEnc` sees several chains. But each child absorbs its parent's final state
as DATA under a fixed label, so the absorb query `child_state ‖ |label| ‖ label ‖ 32 ‖ parent_state` decodes back to the
parent's state. `nestEncB` reads such a query (a REKEY label `R l`, 32 bytes of data) as a link FROM the parent's
state, with the child's state before it (`prev`) and the label as the item; every other query is read as usual, under
its own key. So the whole nest (the outer chain, the clone's draws, anchor, context, the first rung, J's child, the
terminal absorb in the parent) is one chain of `FSChain.lean`.
* `NIt`, `NIt.Fits`, `NItB`: the items (`std key item`, `rekey key prev label`); a `std` absorb never has a rekey
  label with 32 bytes of data (`rekeyShaped`), a `rekey` label is one (`R l`).
* **`nestEncB`**: the `ChainEnc` on `QB L`, for ANY rekey predicate `R`. No separation between the keys (`outer.key`,
  `K_open`, `K_joint`) is assumed: each item carries its key, and the query carries it too.
* `absorb_std`, `squeeze_std`, `rekey_absorb`, `absorbAll_chain`: the executable transcript's states ARE the chain's
  digests, step by step, under `liftH G`; a child's absorb of its parent's state is the rekey link.
* **`context_chain`**, **`firstT0_chain`**, **`anchorTr_chain`**, **`jointChildTr_chain`**,
  **`absorbTerminal_chain`**: each `new_tagged` hand-off of the code, as one rekey link and its absorbs, on the one
  chain.

**Premises** (explicit, per label): a hand-off label is a rekey label (`R l = true`), every other absorb on the path is
not rekey-shaped (`NIt.Fits`), and every hash input fits `L`. The concrete `R` is the five labels above; that no other
absorb of the run uses one of them with 32 bytes of data is a check on the code's label list, not made here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstAH
import ZK60Formal.B6bFirstPath

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Sound

/-! ## The nest's items -/

/-- **An item of the nested chain**: `std key it`, an absorb or squeeze of the transcript keyed `key`, linked from its
state; `rekey key prev label`, a new transcript's absorb (keyed `key`, its state `prev` before it) of its parent's
state under `label`, linked FROM the parent's state. -/
inductive NIt
  | std (key : Option Dig) (it : TItem)
  | rekey (key : Option Dig) (prev : Dig) (label : List UInt8)

/-- The item's key. -/
def NIt.nkey : NIt → Option Dig
  | .std k _ => k
  | .rekey k _ _ => k

/-- The bytes an item is hashed with after the digest `d`. -/
def NIt.nbytes (d : Dig) : NIt → List UInt8
  | .std _ it => it.msg d
  | .rekey _ prev l => absorbMsg prev l d.toList

/-- An absorb that looks like a hand-off: a rekey label and 32 bytes of data. -/
def rekeyShaped (R : List UInt8 → Bool) : TItem → Prop
  | .absorb l x => R l = true ∧ x.length = 32
  | .squeeze _ => False

/-- **The items the nest encodes unambiguously** within `L` bytes. -/
def NIt.Fits (R : List UInt8 → Bool) (L : ℕ) : NIt → Prop
  | .std _ it => it.Ok ∧ it.len ≤ L ∧ ¬ rekeyShaped R it
  | .rekey _ _ l => R l = true ∧ l.length < 2 ^ 64 ∧ 80 + l.length ≤ L

abbrev NItB (R : List UInt8 → Bool) (L : ℕ) := {x : NIt // x.Fits R L}

theorem NIt.nbytes_length_le (R : List UInt8 → Bool) (L : ℕ) (it : NItB R L) (d : Dig) : (it.1.nbytes d).length ≤ L := by
  obtain ⟨it, h⟩ := it
  cases it with
  | std k t => exact (TItem.msg_length d t).le.trans h.2.1
  | rekey k prev l =>
    have e := TItem.msg_length prev (.absorb l d.toList)
    simp only [TItem.len, List.Vector.toList_length] at e
    show ((TItem.absorb l d.toList).msg prev).length ≤ L
    rw [e]
    have := h.2.2
    omega

/-- The nest's reading of one decoded link (state `s`, item `it`, the query's key `k`). -/
def nestPick (R : List UInt8 → Bool) (L : ℕ) (k : Option Dig) (s : Dig) : It → Option (Dig × NItB R L)
  | ⟨.absorb l x, hok⟩ =>
    if h : R l = true ∧ x.length = 32 then
      if h2 : 80 + l.length ≤ L then some (⟨x, h.2⟩, ⟨.rekey k s l, h.1, hok.1, h2⟩) else none
    else if h2 : (TItem.absorb l x).len ≤ L then some (s, ⟨.std k (.absorb l x), hok, h2, h⟩) else none
  | ⟨.squeeze c, hok⟩ =>
    if h2 : (TItem.squeeze c).len ≤ L then some (s, ⟨.std k (.squeeze c), hok, h2, fun h => h⟩) else none

/-- The nest's decoder of a query. -/
def nestDec (R : List UInt8 → Bool) (L : ℕ) (y : QB L) : Option (Dig × NItB R L) :=
  (decodeLink y.2.1).bind (fun p => nestPick R L y.1 p.1 p.2)

theorem nestDec_link (R : List UInt8 → Bool) (L : ℕ) (d : Dig) (it : NItB R L) :
    nestDec R L (it.1.nkey, ⟨it.1.nbytes d, NIt.nbytes_length_le R L it d⟩) = some (d, it) := by
  obtain ⟨it, hg⟩ := it
  cases it with
  | std k t =>
    obtain ⟨hok, hlen, hnr⟩ := hg
    have hd : decodeLink (t.msg d) = some (d, ⟨t, hok⟩) := decodeLink_msg d ⟨t, hok⟩
    unfold nestDec
    simp only [NIt.nbytes, NIt.nkey]
    rw [hd, Option.bind_some]
    cases t with
    | absorb l x =>
      have hnr' : ¬ (R l = true ∧ x.length = 32) := hnr
      simp only [nestPick]
      rw [dif_neg hnr', dif_pos hlen]
    | squeeze c =>
      simp only [nestPick]
      rw [dif_pos hlen]
  | rekey k prev l =>
    obtain ⟨hR, hl, hlen⟩ := hg
    have hok : (TItem.absorb l d.toList).Ok := ⟨hl, by rw [List.Vector.toList_length]; norm_num⟩
    have hd : decodeLink (absorbMsg prev l d.toList) = some (prev, ⟨.absorb l d.toList, hok⟩) :=
      decodeLink_msg prev ⟨.absorb l d.toList, hok⟩
    unfold nestDec
    simp only [NIt.nbytes, NIt.nkey]
    rw [hd, Option.bind_some]
    simp only [nestPick]
    rw [dif_pos ⟨hR, List.Vector.toList_length d⟩, dif_pos hlen]
    rfl

/-- **The nested transcripts as ONE chain** (`FSChain.lean`'s `ChainEnc`) on `QB L`: the outer chain starts at the
outer transcript's start query (`key0`, `domain`, the start premise `hs`); a hand-off absorb (`R`) links from the
parent's state; every other query links from its own transcript's state. -/
def nestEncB (R : List UInt8 → Bool) (key0 : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L) :
    ChainEnc (NItB R L) (QB L) Dig where
  start := (key0, ⟨startMsg domain, hL⟩)
  link d it := (it.1.nkey, ⟨it.1.nbytes d, NIt.nbytes_length_le R L it d⟩)
  ldec y := nestDec R L y
  ldec_link d it := nestDec_link R L d it
  ldec_start := by simp [nestDec, hs]

/-! ## The executable transcript on the nest chain -/

section Exec

variable (R : List UInt8 → Bool) (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (L : ℕ) (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)

/-- The chain after one more item. -/
theorem nest_lastD_one (τ : List (NItB R L × Dig)) (it : NItB R L) :
    (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ [it])
      = G (it.1.nkey, ⟨it.1.nbytes ((nestEncB R key0 domain hs L hL).lastD G τ), NIt.nbytes_length_le R L it _⟩) := by
  rw [ChainEnc.chainFrom, ChainEnc.chainFrom, ChainEnc.lastD_snoc]
  rfl

/-- **An absorb of the transcript is the chain's next `std` item.** -/
theorem absorb_std (τ : List (NItB R L × Dig)) (t : Tr)
    (ht : t.state = (nestEncB R key0 domain hs L hL).lastD G τ) (l x : List UInt8)
    (hg : NIt.Fits R L (.std t.key (.absorb l x))) :
    (t.absorb (liftH G) l x).state
      = (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, hg⟩]) := by
  rw [nest_lastD_one, ← ht]
  exact liftH_eq G _ _ _

/-- **A squeeze of the transcript is the chain's next `std` item**, its output the new digest. -/
theorem squeeze_std (τ : List (NItB R L × Dig)) (t : Tr)
    (ht : t.state = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hg : NIt.Fits R L (.std t.key (.squeeze t.counter))) :
    (t.squeeze (liftH G)).1
      = (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, hg⟩]) := by
  rw [nest_lastD_one, ← ht]
  exact liftH_eq G _ _ _

/-- **A new transcript's absorb of its parent's state is the chain's REKEY item**, linked from the parent's state. -/
theorem rekey_absorb (τ : List (NItB R L × Dig)) (c : Tr) (p : Dig)
    (hp : p = (nestEncB R key0 domain hs L hL).lastD G τ) (l : List UInt8)
    (hg : NIt.Fits R L (.rekey c.key c.state l)) :
    (c.absorb (liftH G) l p.toList).state
      = (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ [⟨_, hg⟩]) := by
  rw [nest_lastD_one, ← hp]
  exact liftH_eq G _ _ _

/-- A list of absorbs, in order. -/
def absorbAll (H : HIn → Dig) (t : Tr) (ops : List (List UInt8 × List UInt8)) : Tr :=
  ops.foldl (fun t o => t.absorb H o.1 o.2) t

theorem absorbAll_key (H : HIn → Dig) : ∀ (t : Tr) (ops : List (List UInt8 × List UInt8)),
    (absorbAll H t ops).key = t.key
  | _, [] => rfl
  | t, o :: ops => absorbAll_key H (t.absorb H o.1 o.2) ops

/-- The `std` items of a list of absorbs under one key, when each is good. -/
def stdItems (k : Option Dig) : (ops : List (List UInt8 × List UInt8)) →
    (∀ o ∈ ops, NIt.Fits R L (.std k (.absorb o.1 o.2))) → List (NItB R L)
  | [], _ => []
  | o :: ops, h => ⟨.std k (.absorb o.1 o.2), h o List.mem_cons_self⟩
      :: stdItems k ops (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

/-- **A run of absorbs is the chain's `std` items.** -/
theorem absorbAll_chain : ∀ (ops : List (List UInt8 × List UInt8)) (τ : List (NItB R L × Dig)) (t : Tr)
    (hg : ∀ o ∈ ops, NIt.Fits R L (.std t.key (.absorb o.1 o.2))),
    t.state = (nestEncB R key0 domain hs L hL).lastD G τ →
    (absorbAll (liftH G) t ops).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (stdItems R L t.key ops hg))
  | [], τ, t, _, ht => ht
  | o :: ops, τ, t, hg, ht => by
    have h1 := absorb_std R key0 domain hs L hL G τ t ht o.1 o.2 (hg o List.mem_cons_self)
    have hk : (t.absorb (liftH G) o.1 o.2).key = t.key := rfl
    have ih := absorbAll_chain ops _ (t.absorb (liftH G) o.1 o.2)
      (fun o' ho' => by rw [hk]; exact hg o' (List.mem_cons_of_mem _ ho')) h1
    rw [show absorbAll (liftH G) t (o :: ops) = absorbAll (liftH G) (t.absorb (liftH G) o.1 o.2) ops from rfl, ih,
      ← ChainEnc.chainFrom_append]
    rfl

/-- **A hand-off then a run of absorbs**: a new transcript `c` absorbs its parent's state `p` under the rekey label `l`,
then the absorbs `ops`; its state is the chain's digest after the rekey item and the `std` items. -/
theorem handoff_chain (τ : List (NItB R L × Dig)) (c : Tr) (p : Dig)
    (hp : p = (nestEncB R key0 domain hs L hL).lastD G τ) (l : List UInt8)
    (hr : NIt.Fits R L (.rekey c.key c.state l)) (ops : List (List UInt8 × List UInt8))
    (hg : ∀ o ∈ ops, NIt.Fits R L (.std c.key (.absorb o.1 o.2))) :
    (absorbAll (liftH G) (c.absorb (liftH G) l p.toList) ops).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L c.key ops hg)) := by
  have h1 := rekey_absorb R key0 domain hs L hL G τ c p hp l hr
  have hk : (c.absorb (liftH G) l p.toList).key = c.key := rfl
  have h2 := absorbAll_chain R key0 domain hs L hL G ops _ (c.absorb (liftH G) l p.toList)
    (fun o ho => by rw [hk]; exact hg o ho) h1
  rw [h2, ← ChainEnc.chainFrom_append]
  rfl

/-! ### The code's hand-offs -/

/-- The context transcript before its parent absorb. -/
def contextPrev (H : HIn → Dig) (kOpen : Dig) : Tr := Tr.newTagged H (ascii "b6b-native-tower-plan") kOpen

/-- **`Tower::context`** (`tower.rs:596-605`) on the chain: one rekey from the anchor's state, then W3's and W4's
shapes. -/
theorem context_chain (τ : List (NItB R L × Dig)) (kOpen : Dig) (Gg : LaterGeo) (parent : Dig)
    (hp : parent = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hr : NIt.Fits R L (.rekey (some kOpen) (contextPrev (liftH G) kOpen).state (ascii "b6b-tower-parent")))
    (hg : ∀ o ∈ [(ascii "b6b-tower-w3-geometry", Gg.w3.bytes), (ascii "b6b-tower-w4-geometry", Gg.w4.bytes)],
      NIt.Fits R L (.std (some kOpen) (.absorb o.1 o.2))) :
    context (liftH G) kOpen Gg parent
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L (some kOpen) _ hg)) :=
  handoff_chain R key0 domain hs L hL G τ (contextPrev (liftH G) kOpen) parent hp _ hr _ hg

/-- The first rung's transcript before its parent absorb. -/
def firstPrev (H : HIn → Dig) (kOpen : Dig) : Tr := Tr.newTagged H (ascii firstOpeningProfile) kOpen

/-- **The first rung's transcript** (`Geometry::transcript`, `native.rs:576-586`; `firstT0`) on the chain: one rekey
from the context's state, then the A, H, U and W2 geometries. -/
theorem firstT0_chain (τ : List (NItB R L × Dig)) (kOpen : Dig) (Gf : FirstGeo) (parent : Dig)
    (hp : parent = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hr : NIt.Fits R L (.rekey (some kOpen) (firstPrev (liftH G) kOpen).state (ascii "b6b-native-rung-parent")))
    (hg : ∀ o ∈ [(ascii "b6b-a-geometry", Gf.a.bytes), (ascii "b6b-h-geometry", Gf.h.bytes),
        (ascii "b6b-u-coefficients-in-h", le64 (UInt64.ofNat Gf.uWords)), (ascii "b6b-w2-geometry", Gf.w2.bytes)],
      NIt.Fits R L (.std (some kOpen) (.absorb o.1 o.2))) :
    (firstT0 (liftH G) kOpen Gf parent).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L (some kOpen) _ hg)) :=
  handoff_chain R key0 domain hs L hL G τ (firstPrev (liftH G) kOpen) parent hp _ hr _ hg

/-- The block's anchor before its parent absorb: `new_tagged(…anchor, K_open)` and the profile key. -/
def anchorPrev (H : HIn → Dig) (kOpen key : Dig) : Tr :=
  (Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen).absorb H (ascii "b6b-outer-profile-key") key.toList

/-- The block's anchor (`bindBlock`'s last four lines) from the clone `t`. -/
def anchorTr (H : HIn → Dig) (kOpen key : Dig) (t : Tr) : Tr :=
  ((anchorPrev H kOpen key).absorb H (ascii "b6b-outer-state") t.state.toList).absorbU64 H
    (ascii "b6b-outer-counter") t.counter

/-- `bindBlock`'s anchor digest is `anchorTr`'s state. -/
theorem bindBlock_anchor (H : HIn → Dig) (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (allowZero : Bool) (t : Tr) (d : Dig) (ws : List Fp2)
    (h : bindBlock H kOpen outer aRoot hRoot va vh allowZero = some (t, d, ws)) :
    ∃ key, outer.key = some key ∧ d = (anchorTr H kOpen key t).state := by
  unfold bindBlock at h
  rcases hk : outer.key with _ | key
  · simp [hk] at h
  · refine ⟨key, rfl, ?_⟩
    simp only [hk, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨⟨ws', t'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- **The block's anchor** on the chain: one rekey from the clone's state, then the draw counter. -/
theorem anchorTr_chain (τ : List (NItB R L × Dig)) (kOpen key : Dig) (t : Tr)
    (ht : t.state = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hr : NIt.Fits R L (.rekey (some kOpen) (anchorPrev (liftH G) kOpen key).state (ascii "b6b-outer-state")))
    (hg : ∀ o ∈ [(ascii "b6b-outer-counter", le64 t.counter)], NIt.Fits R L (.std (some kOpen) (.absorb o.1 o.2))) :
    (anchorTr (liftH G) kOpen key t).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L (some kOpen) _ hg)) :=
  handoff_chain R key0 domain hs L hL G τ (anchorPrev (liftH G) kOpen key) t.state ht _ hr _ hg

/-- J's child before its parent absorb: `new_tagged(JOINT_OPENING, K_joint)` and the outer key. -/
def jointChildPrev (H : HIn → Dig) (kJoint key : Dig) : Tr :=
  (Tr.newTagged H (ascii jointOpening) kJoint).absorb H (ascii "joint-classifier-outer-key") key.toList

/-- J's child transcript (`bindJoint`'s last eight absorbs) from the clone `t`. -/
def jointChildTr (H : HIn → Dig) (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr) : Tr :=
  absorbAll H ((jointChildPrev H kJoint key).absorb H (ascii "joint-classifier-outer-anchor") t.state.toList)
    [(ascii "joint-classifier-outer-draw-count", le64 t.counter), (ascii "joint-classifier-bound-source", root.toList),
      (ascii "joint-classifier-source-shape", J.src.bytes), (ascii "joint-classifier-w2-shape", J.later.w2.bytes),
      (ascii "joint-classifier-w3-shape", J.later.w3.bytes), (ascii "joint-classifier-w4-shape", J.later.w4.bytes)]

/-- **J's child** on the chain: one rekey from the clone's state, then six absorbs. -/
theorem jointChildTr_chain (τ : List (NItB R L × Dig)) (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr)
    (ht : t.state = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hr : NIt.Fits R L (.rekey (some kJoint) (jointChildPrev (liftH G) kJoint key).state
      (ascii "joint-classifier-outer-anchor")))
    (hg : ∀ o ∈ [(ascii "joint-classifier-outer-draw-count", le64 t.counter),
        (ascii "joint-classifier-bound-source", root.toList), (ascii "joint-classifier-source-shape", J.src.bytes),
        (ascii "joint-classifier-w2-shape", J.later.w2.bytes), (ascii "joint-classifier-w3-shape", J.later.w3.bytes),
        (ascii "joint-classifier-w4-shape", J.later.w4.bytes)],
      NIt.Fits R L (.std (some kJoint) (.absorb o.1 o.2))) :
    (jointChildTr (liftH G) kJoint key J root t).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L (some kJoint) _ hg)) :=
  handoff_chain R key0 domain hs L hL G τ (jointChildPrev (liftH G) kJoint key) t.state ht _ hr _ hg

/-- **The terminal absorb in the parent** (`absorb_terminal`, `tower.rs:1131-1133`): one rekey from the child's terminal
state (the parent's state before it is `prev`), then the child's draw count. -/
theorem absorbTerminal_chain (τ : List (NItB R L × Dig)) (parent terminal : Tr)
    (ht : terminal.state = (nestEncB R key0 domain hs L hL).lastD G τ)
    (hr : NIt.Fits R L (.rekey parent.key parent.state (ascii "b6b-checked-tower-terminal")))
    (hg : ∀ o ∈ [(ascii "b6b-checked-tower-draws", le64 terminal.counter)],
      NIt.Fits R L (.std parent.key (.absorb o.1 o.2))) :
    (absorbTerminal (liftH G) parent terminal).state
      = (nestEncB R key0 domain hs L hL).lastD G
          ((nestEncB R key0 domain hs L hL).chainFrom G τ (⟨_, hr⟩ :: stdItems R L parent.key _ hg)) :=
  handoff_chain R key0 domain hs L hL G τ parent terminal.state ht _ hr _ hg

end Exec

/-! ## The nest's steps, read as code items -/

section Steps

variable (R : List UInt8 → Bool) (L : ℕ)

/-- A key as bytes for the reader: `0` for none, `1 ‖ key` for a key. -/
def keyBytes : Option Dig → List UInt8
  | none => [0]
  | some d => 1 :: d.toList

/-- **A nest item as a code item** (`fs_code_chain_sound_sched`'s `toT`): a `std` item is its code item; a hand-off is
an absorb under its label whose data carries the new transcript's key and its state before the hand-off (`prev`), so the
scheduled reader can check both (Audit L finding 2). The parent's digest is the chain's previous digest, not part of the
item. -/
def toTN (it : NItB R L) : TItem :=
  match it.1 with
  | .std _ t => t
  | .rekey k prev l => .absorb l (keyBytes k ++ prev.toList)

/-- The forced continuation of a nest item's step: a `std` squeeze at counter `c` continues with `c + 1, c + 2, …`
under its key (as `contB`); every other item's step has none. -/
def contN : NItB R L → ℕ → NItB R L
  | ⟨.std k (.squeeze c), h⟩, j => ⟨.std k (.squeeze (c + 1 + UInt64.ofNat j)), trivial, h.2.1, fun h => h⟩
  | it, _ => it

/-- **The nest's steps for widths `W`** (each `1 ≤ W c ≤ 2^64`): an absorb or a hand-off is one item; a squeeze at
counter `c` starts a step of `W c` squeezes. -/
def stepsN (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) : Steps (NItB R L) where
  wd it := tWd W (toTN R L it)
  wd_pos it := by
    obtain ⟨t, _⟩ := it
    cases t with
    | rekey k prev l => exact Nat.one_pos
    | std k t =>
      cases t with
      | absorb l x => exact Nat.one_pos
      | squeeze c => exact hW c
  cont := contN R L
  distinct it i j hi hj h := by
    obtain ⟨t, ht⟩ := it
    cases t with
    | rekey k prev l =>
      simp only [toTN, tWd] at hi hj
      omega
    | std k t =>
      cases t with
      | absorb l x =>
        simp only [toTN, tWd] at hi hj
        omega
      | squeeze c =>
        simp only [toTN, tWd] at hi hj
        have hc := hW64 c
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j =>
            exfalso
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            exact ctr_add_ne c j (by omega) h.symm
        | succ i =>
          cases j with
          | zero =>
            exfalso
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            exact ctr_add_ne c i (by omega) h
          | succ j =>
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            rw [ctr_add_inj c i j (by omega) (by omega) h]

/-- **The nest's steps read as whole code steps** (`StepsOK`): the code-chain theorems
(`fs_code_chain_sound_sched`, `fs_code_chain_sound_sched_log_pos`) apply to the nest chain with any widths `W`. -/
theorem stepsN_ok (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) :
    StepsOK W (toTN R L) (stepsN R L W hW hW64) := by
  intro it
  obtain ⟨t, ht⟩ := it
  cases t with
  | rekey k prev l => exact ⟨[], rfl, rfl⟩
  | std k t =>
    cases t with
    | absorb l x => exact ⟨[], rfl, rfl⟩
    | squeeze c =>
      obtain ⟨m, hm⟩ : ∃ m, W c = m + 1 := ⟨W c - 1, by have := hW c; omega⟩
      refine ⟨(List.range m).map (fun j => c + 1 + UInt64.ofNat j), ?_, by simp [toTN, tWd, hm]⟩
      simp [Steps.items, stepsN, toTN, tWd, hm, List.range_succ_eq_map, stepItem, contN, Function.comp_def]

end Steps

/-! ## The code's hand-off labels -/

/-- **The five hand-off labels** of the first rung's path (Audit L finding 2). -/
def rekeyLabels : List (List UInt8) :=
  [ascii "b6b-outer-state", ascii "b6b-tower-parent", ascii "b6b-native-rung-parent",
    ascii "joint-classifier-outer-anchor", ascii "b6b-checked-tower-terminal"]

/-- The code's rekey predicate: one of the five hand-off labels. -/
def rekeyR (l : List UInt8) : Bool := rekeyLabels.contains l

/-- The other labels the hand-offs absorb (the `std` absorbs of `anchorTr`, `context`, `firstT0`, `jointChildTr`,
`absorbTerminal`, and the absorbs inside each `prev`). -/
def handoffStdLabels : List (List UInt8) :=
  [ascii "b6b-outer-counter", ascii "b6b-outer-profile-key", ascii "b6b-tower-w3-geometry",
    ascii "b6b-tower-w4-geometry", ascii "b6b-a-geometry", ascii "b6b-h-geometry", ascii "b6b-u-coefficients-in-h",
    ascii "b6b-w2-geometry", ascii "joint-classifier-outer-key", ascii "joint-classifier-outer-draw-count",
    ascii "joint-classifier-bound-source", ascii "joint-classifier-source-shape", ascii "joint-classifier-w2-shape",
    ascii "joint-classifier-w3-shape", ascii "joint-classifier-w4-shape", ascii "b6b-checked-tower-draws"]

end ZK60.B6b.TowerExec
