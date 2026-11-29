/-
D63 Item (7), Wave 4-part3 (`HonestShieldU1ZKFixedOps.lean`):
lean W16R2 compositional fixed-schedule Hoare-triple engine (`RawPtSpecU1`, `RawPtMatchU1`,
`SliceSpecU1`) with ONE generic **`SliceSpecU1.of_r13_noLeaf`** transport theorem that lifts ALL
non-Merkle R13 atomic slices (`hdrSliceSpec`, `trAbsorbSliceSpec`, `trSqueezeSliceSpec`,
`trChallengeFp2SliceSpec`, `trChallengeFp2VecSliceSpec`, `trSqueezeVecSliceSpec`, `posTagSliceSpec`,
`absorbRootSliceSpec`, `scProveFixedSliceSpec`, `trAbsorbVecsFixedSliceSpec`, `slotProveFixedSliceSpec`,
`slotsProveFixedSliceSpec`, `stSlotsProveFixedSliceSpec`, `zkBMaskFixedSliceSpec`,
`openingAuditFixedSliceSpec`) from `HonestShieldZKFixedOps` / `HonestShieldZKFixedSegs` directly to
`SliceSpecU1` with ZERO duplication, plus W16R2's `shdU1_hdrPProgF` (`shdU1_runDomain`),
`merkleTreeSliceSpecU1`, `merkleTableSliceSpecU1`, `merkleMaskTableSliceSpecU1`, and
`SliceSpecU1.finish` (finishing directly into `ShdU1ScheduleMatch`).

Reuses `TrChainState`, `TrChainStep`, `ShdTreeId`, `RawPtSpec`, `spliceSched`, `squeezeVecSched`,
`absorbVecSched`, and all R13 fixed-schedule `PProg` definitions verbatim.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKFixedOps
import ZK60Formal.HonestShieldZKFixedSegs
import ZK60Formal.HonestShieldU1ZKFixedLib

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun ZK60.ZKHonest
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.HonestShield
open ZK60.Exec.Block (BlockParams Hist Acc SlotDef SlotProof SlotRec)
open ZK60.Circuit (gP GF)

/-! ## 1. W16R2 Static Point Descriptors (`RawPtSpecU1`, `rawPtSpecToU1`, `spliceSchedU1`, `RawPtMatchU1`) -/

section RawPtU1

/-- Index-free static point descriptor for W16R2 slices (`ShdU1LeafId` at `shdU1TreeDepthOf`) before
lifting to `Fin shdU1_zkResPts`. -/
inductive RawPtSpecU1 where
  | leaf (id : ShdU1LeafId)
  | node (L R : ℕ)
  | squeeze (m : ℕ)
  | absorb (m : ℕ)
  | absorbExp (m : ℕ)

def RawPtSpecU1.kind : RawPtSpecU1 → ShdQKind
  | .leaf _ => .leaf
  | .node _ _ => .node
  | .squeeze _ => .tr
  | .absorb _ => .tr
  | .absorbExp _ => .tr

def RawPtSpecU1.isTr : RawPtSpecU1 → Bool
  | .squeeze _ => true
  | .absorb _ => true
  | .absorbExp _ => true
  | _ => false

def RawPtSpecU1.isSqueeze : RawPtSpecU1 → Bool
  | .squeeze _ => true
  | _ => false

def RawPtSpecU1.isAbsorb : RawPtSpecU1 → Bool
  | .absorb _ => true
  | .absorbExp _ => true
  | _ => false

def RawPtSpecU1.trM : RawPtSpecU1 → ℕ
  | .squeeze m => m
  | .absorb m => m
  | .absorbExp m => m
  | _ => 0

def RawPtSpecU1.trKind : RawPtSpecU1 → ShdTrKind
  | .squeeze _ => .squeeze
  | .absorb _ => .absorb
  | .absorbExp _ => .absorb
  | _ => .pad

/-- Transport any non-leaf R13 `RawPtSpec` verbatim into `RawPtSpecU1` (mapping `.leaf _`, never
reached when `trees = fun _ => False`, to `.absorb 0`). -/
def rawPtSpecToU1 : RawPtSpec → RawPtSpecU1
  | .leaf _ => .absorb 0
  | .node L R => .node L R
  | .squeeze m => .squeeze m
  | .absorb m => .absorb m
  | .absorbExp m => .absorbExp m

theorem rawPtSpecToU1_ne_leaf (r : RawPtSpec) (id : ShdU1LeafId) :
    rawPtSpecToU1 r ≠ .leaf id := by
  cases r <;> simp [rawPtSpecToU1]

theorem rawPtSpecToU1_eq_node_iff (r : RawPtSpec) (L R : ℕ) :
    rawPtSpecToU1 r = .node L R ↔ r = .node L R := by
  cases r <;> simp [rawPtSpecToU1]

theorem rawPtSpecToU1_kind {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).kind = r.kind := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToU1_isTr {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).isTr = r.isTr := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToU1_isSqueeze {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).isSqueeze = r.isSqueeze := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToU1_isAbsorb {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).isAbsorb = r.isAbsorb := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToU1_trM {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).trM = r.trM := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToU1_trKind {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToU1 r).trKind = r.trKind := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

/-- Splice two W16R2 schedules across the boundary `mid`. -/
def spliceSchedU1 (mid : ℕ) (s₁ s₂ : ℕ → RawPtSpecU1) (j : ℕ) : RawPtSpecU1 :=
  if j < mid then s₁ j else s₂ j

theorem rawPtSpecToU1_comp_spliceSched (mid : ℕ) (s₁ s₂ : ℕ → RawPtSpec) :
    rawPtSpecToU1 ∘ spliceSched mid s₁ s₂
      = spliceSchedU1 mid (rawPtSpecToU1 ∘ s₁) (rawPtSpecToU1 ∘ s₂) := by
  funext j
  unfold spliceSched spliceSchedU1 Function.comp
  dsimp only
  split_ifs <;> rfl

/-- Pointwise match of a single `PProg` point query `q` against `RawPtSpecU1` at
`(tag, key, domain, shape, c, v)`, matching `shdU1LeafSalt c id` on `.leaf id`. -/
def RawPtMatchU1 (Lq : ℕ) (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (c : ShdU1Coins) (v : ℕ → Dig) (q : QB Lq) : RawPtSpecU1 → Prop
  | .leaf id =>
      ∃ (cd : Dig) (hl : (cd.toList ++ (shdU1LeafSalt c id).toList).length ≤ Lq),
        q = (tag.leaf, ⟨cd.toList ++ (shdU1LeafSalt c id).toList, hl⟩)
  | .node L R =>
      ∃ (hn : ((v L).toList ++ (v R).toList).length ≤ Lq),
        q = (tag.node, ⟨(v L).toList ++ (v R).toList, hn⟩)
  | .squeeze m =>
      ∃ (ctr : UInt64) (hs : (squeezeMsg (v m) ctr).length ≤ Lq),
        q = (key, ⟨squeezeMsg (v m) ctr, hs⟩)
  | .absorb m =>
      ∃ (label data : List UInt8) (ha : (absorbMsg (v m) label data).length ≤ Lq),
        label ≠ abLabShape ∧ label.length < 2 ^ 64 ∧ q = (key, ⟨absorbMsg (v m) label data, ha⟩)
  | .absorbExp m =>
      ∃ (st : Dig) (label data : List UInt8) (ha : (absorbMsg st label data).length ≤ Lq),
        label ≠ abLabShape ∧ label.length < 2 ^ 64
        ∧ q = (key, ⟨absorbMsg st label data, ha⟩)
        ∧ qLastDig q = v m
        ∧ q ∉ ShdRunDepSet Lq tag key domain shape

theorem rawPtMatch_toU1 {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c₀ : ShdCoins} {c : ShdU1Coins} {v : ℕ → Dig} {q : QB Lq} {r : RawPtSpec}
    (hnoLeaf : ∀ id, r ≠ .leaf id)
    (hm : RawPtMatch Lq tag key domain shape c₀ v q r) :
    RawPtMatchU1 Lq tag key domain shape c v q (rawPtSpecToU1 r) := by
  cases r with
  | leaf id => exact absurd rfl (hnoLeaf id)
  | node _ _ => exact hm
  | squeeze _ => exact hm
  | absorb _ => exact hm
  | absorbExp _ => exact hm

end RawPtU1

/-! ## 2. Compositional Fixed-Schedule Engine (`SliceSpecU1`, `of_r13_noLeaf`, `andThen`, `congr`, `seq`, `finish`) -/

section SliceEngineU1

/-- **Compositional W16R2 Hoare-triple schedule contract (`SliceSpecU1`)** for a `PProg` `p` occupying
point indices `[base, base + len)` with static W16R2 schedule `sched : ℕ → RawPtSpecU1`, reusing
`TrChainState`, `TrChainStep`, and `ShdTreeId` verbatim from `HonestShieldZKFixedOps`. -/
structure SliceSpecU1 {α : Type} (Lq : ℕ) (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (c : ShdU1Coins) (p : PProg (QB Lq) Dig α)
    (base len nQ nTrK nT nL nN : ℕ)
    (stIn : TrChainState base) (stOut : TrChainState (base + len))
    (trees : ShdTreeId → Prop) (sched : ℕ → RawPtSpecU1)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop) : Prop where
  hptLen : p.PtLen len
  hqLE : p.QLE nQ
  hdepStrict : DepStrict p
  hdepIn : p.DepIn (ShdRunDepSet Lq tag key domain shape)
  hkCount : p.KCount tag key nTrK nL nN
  hstep : TrChainStep stIn stOut
  hcntT : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .tr)).card ≤ nT
  hcntL : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .leaf)).card ≤ nL
  hcntN : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .node)).card ≤ nN
  hleaf_tree : ∀ j id, base ≤ j → j < base + len → sched j = .leaf id → trees id.1
  hleaf_inj : ∀ i j id₁ id₂, base ≤ i → i < base + len → base ≤ j → j < base + len →
    sched i = .leaf id₁ → sched j = .leaf id₂ → i ≠ j → id₁ ≠ id₂
  hnode_bounds : ∀ j L R, base ≤ j → j < base + len → sched j = .node L R →
    base ≤ L ∧ L < R ∧ R < j
  hnode_inj : ∀ i j L₁ R₁ L₂ R₂, base ≤ i → i < base + len → base ≤ j → j < base + len →
    sched i = .node L₁ R₁ → sched j = .node L₂ R₂ → i ≠ j → L₁ ≠ L₂
  htr_lt : ∀ j, base ≤ j → j < base + len → (sched j).isTr = true → (sched j).trM < j
  htr_entry : ∀ j, base ≤ j → j < base + len → (sched j).isTr = true →
    stIn.hasTip = true →
    if stIn.afterPosTag = false then stIn.trTip ≤ (sched j).trM
    else (stIn.trTip ≤ (sched j).trM ∧ (sched j).isAbsorb = true) ∨ base ≤ (sched j).trM
  htr_exit : ∀ i, base ≤ i → i < base + len → (sched i).isTr = true →
    stOut.hasTip = true ∧
    (if stOut.afterPosTag = false then i ≤ stOut.trTip
     else i ≤ stOut.trTip ∨ (sched i).isSqueeze = true)
  htr_internal : ∀ i j, base ≤ i → i < j → j < base + len →
    (sched i).isTr = true → (sched j).isTr = true →
    i ≤ (sched j).trM ∨ ((sched i).isSqueeze = true ∧ (sched j).isAbsorb = true)
  hpt_match : ∀ H v j, pre H v → base ≤ j → j < base + len →
    ∃ q, p.ptAt H v base j = some q ∧ RawPtMatchU1 Lq tag key domain shape c v q (sched j)
  hpost : ∀ H v, pre H v → post H v (p.res H v base)

private theorem card_filter_range_add_u1 (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (a + b)).filter P).card
      = ((Finset.range a).filter P).card + ((Finset.range b).filter (fun k => P (a + k))).card := by
  have hsplit : Finset.range (a + b) = Finset.range a ∪ (Finset.range b).image (a + ·) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · exact Or.inr ⟨x - a, by omega, by omega⟩
    · rintro (h | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range a).filter P) (((Finset.range b).image (a + ·)).filter P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x < a := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx2).1
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  have himg : ((Finset.range b).image (a + ·)).filter P
      = ((Finset.range b).filter (fun k => P (a + k))).image (a + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨k, ⟨hk, hP⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hP⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hP⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]

/-- **Generic Zero-Duplication Transport (`SliceSpecU1.of_r13_noLeaf`)**:
lifts ANY non-leaf R13 `SliceSpec` (with `trees = fun _ => False`, for any `c₀ : ShdCoins`) directly
to a W16R2 `SliceSpecU1` for any `c : ShdU1Coins` at schedule `rawPtSpecToU1 ∘ sched`! -/
theorem SliceSpecU1.of_r13_noLeaf {α : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig}
    {domain shape : List UInt8} {c₀ : ShdCoins} (c : ShdU1Coins) {p : PProg (QB Lq) Dig α}
    {base len nQ nTrK nT nL nN : ℕ}
    {stIn : TrChainState base} {stOut : TrChainState (base + len)}
    {sched : ℕ → RawPtSpec}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpec Lq tag key domain shape c₀ p base len nQ nTrK nT nL nN stIn stOut
      (fun _ => False) sched pre post) :
    SliceSpecU1 Lq tag key domain shape c p base len nQ nTrK nT nL nN stIn stOut
      (fun _ => False) (rawPtSpecToU1 ∘ sched) pre post := by
  have hnoLeaf : ∀ j, base ≤ j → j < base + len → ∀ id, sched j ≠ .leaf id :=
    fun j h1 h2 id hs => h.hleaf_tree j id h1 h2 hs
  have hcnt : ∀ (kd : ShdQKind),
      ((Finset.range len).filter (fun k => ((rawPtSpecToU1 ∘ sched) (base + k)).kind = kd)).card
        = ((Finset.range len).filter (fun k => (sched (base + k)).kind = kd)).card := by
    intro kd
    refine congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [Function.comp_apply, rawPtSpecToU1_kind (hnoLeaf (base + k) (by omega) (by omega))]
  refine
    { hptLen := h.hptLen
      hqLE := h.hqLE
      hdepStrict := h.hdepStrict
      hdepIn := h.hdepIn
      hkCount := h.hkCount
      hstep := h.hstep
      hcntT := by rw [hcnt .tr]; exact h.hcntT
      hcntL := by rw [hcnt .leaf]; exact h.hcntL
      hcntN := by rw [hcnt .node]; exact h.hcntN
      hleaf_tree := fun j id _ _ hs => absurd hs (rawPtSpecToU1_ne_leaf (sched j) id)
      hleaf_inj := fun i _ id₁ _ _ _ _ _ hsi _ _ => absurd hsi (rawPtSpecToU1_ne_leaf (sched i) id₁)
      hnode_bounds := fun j L R hlo hhi hs =>
        h.hnode_bounds j L R hlo hhi ((rawPtSpecToU1_eq_node_iff (sched j) L R).mp hs)
      hnode_inj := fun i j L₁ R₁ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij =>
        h.hnode_inj i j L₁ R₁ L₂ R₂ hi1 hi2 hj1 hj2
          ((rawPtSpecToU1_eq_node_iff (sched i) L₁ R₁).mp hsi)
          ((rawPtSpecToU1_eq_node_iff (sched j) L₂ R₂).mp hsj) hij
      htr_lt := fun j hlo hhi htr => by
        have hnl := hnoLeaf j hlo hhi
        rw [Function.comp_apply, rawPtSpecToU1_isTr hnl] at htr
        rw [Function.comp_apply, rawPtSpecToU1_trM hnl]
        exact h.htr_lt j hlo hhi htr
      htr_entry := fun j hlo hhi htr htip => by
        have hnl := hnoLeaf j hlo hhi
        rw [Function.comp_apply, rawPtSpecToU1_isTr hnl] at htr
        rw [Function.comp_apply, rawPtSpecToU1_trM hnl, rawPtSpecToU1_isAbsorb hnl]
        exact h.htr_entry j hlo hhi htr htip
      htr_exit := fun i hlo hhi htr => by
        have hnl := hnoLeaf i hlo hhi
        rw [Function.comp_apply, rawPtSpecToU1_isTr hnl] at htr
        rw [Function.comp_apply, rawPtSpecToU1_isSqueeze hnl]
        exact h.htr_exit i hlo hhi htr
      htr_internal := fun i j hi1 hij hj2 hti htj => by
        have hnli := hnoLeaf i hi1 (by omega)
        have hnlj := hnoLeaf j (by omega) hj2
        rw [Function.comp_apply, rawPtSpecToU1_isTr hnli] at hti
        rw [Function.comp_apply, rawPtSpecToU1_isTr hnlj] at htj
        rw [Function.comp_apply, rawPtSpecToU1_trM hnlj, Function.comp_apply,
          rawPtSpecToU1_isSqueeze hnli, rawPtSpecToU1_isAbsorb hnlj]
        exact h.htr_internal i j hi1 hij hj2 hti htj
      hpt_match := fun H v j hpre hlo hhi => by
        obtain ⟨q, hpt, hmat⟩ := h.hpt_match H v j hpre hlo hhi
        exact ⟨q, hpt, rawPtMatch_toU1 (hnoLeaf j hlo hhi) hmat⟩
      hpost := h.hpost }

/-- **Compositional `andThen` theorem for `SliceSpecU1`**: chains two W16R2 slices `(base, len₁)`
and `(base + len₁, len₂)`, composing every budget, transcript-order, leaf-injectivity,
node-injectivity, and Hoare postcondition obligation in O(1). -/
theorem SliceSpecU1.andThen {α β : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c : ShdU1Coins} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len₁ len₂ nQ₁ nQ₂ nTrK₁ nTrK₂ nT₁ nT₂ nL₁ nL₂ nN₁ nN₂ : ℕ}
    {st₀ : TrChainState base} {st₁ : TrChainState (base + len₁)} {st₂ : TrChainState (base + len₁ + len₂)}
    {trees₁ trees₂ : ShdTreeId → Prop} {sched₁ sched₂ : ℕ → RawPtSpecU1}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (h1 : SliceSpecU1 Lq tag key domain shape c p base len₁ nQ₁ nTrK₁ nT₁ nL₁ nN₁ st₀ st₁ trees₁ sched₁ pre mid)
    (h2 : ∀ a, SliceSpecU1 Lq tag key domain shape c (f a) (base + len₁) len₂ nQ₂ nTrK₂ nT₂ nL₂ nN₂ st₁ st₂ trees₂ sched₂
      (fun H v => mid H v a) post)
    (hdisj : ∀ t, trees₁ t → ¬ trees₂ t) :
    SliceSpecU1 Lq tag key domain shape c (p.andThen f) base (len₁ + len₂)
      (nQ₁ + nQ₂) (nTrK₁ + nTrK₂) (nT₁ + nT₂) (nL₁ + nL₂) (nN₁ + nN₂)
      st₀ (st₂.cast (Nat.add_assoc base len₁ len₂))
      (fun t => trees₁ t ∨ trees₂ t) (spliceSchedU1 (base + len₁) sched₁ sched₂) pre post := by
  let a₀ : α := p.res (fun _ => zeroDig) (fun _ => zeroDig) base
  have h2₀ := h2 a₀
  have hcnt : ∀ (kd : ShdQKind) (m₁ m₂ : ℕ),
      ((Finset.range len₁).filter (fun k => (sched₁ (base + k)).kind = kd)).card ≤ m₁ →
      ((Finset.range len₂).filter (fun k => (sched₂ (base + len₁ + k)).kind = kd)).card ≤ m₂ →
      ((Finset.range (len₁ + len₂)).filter (fun k => (spliceSchedU1 (base + len₁) sched₁ sched₂ (base + k)).kind = kd)).card
        ≤ m₁ + m₂ := by
    intro kd m₁ m₂ hm₁ hm₂
    rw [card_filter_range_add_u1 len₁ len₂]
    have hL : (Finset.range len₁).filter (fun k => (spliceSchedU1 (base + len₁) sched₁ sched₂ (base + k)).kind = kd)
        = (Finset.range len₁).filter (fun k => (sched₁ (base + k)).kind = kd) := by
      refine Finset.filter_congr fun k hk => ?_
      have hlt : base + k < base + len₁ := by have := Finset.mem_range.mp hk; omega
      simp only [spliceSchedU1, ite_eq_left hlt]
    have hR : (Finset.range len₂).filter (fun k => (spliceSchedU1 (base + len₁) sched₁ sched₂ (base + (len₁ + k))).kind = kd)
        = (Finset.range len₂).filter (fun k => (sched₂ (base + len₁ + k)).kind = kd) := by
      refine Finset.filter_congr fun k _ => ?_
      have hge : ¬ base + (len₁ + k) < base + len₁ := by omega
      simp only [spliceSchedU1, ite_eq_right hge, Nat.add_assoc]
    rw [hL, hR]; exact Nat.add_le_add hm₁ hm₂
  refine
    { hptLen := h1.hptLen.andThen (fun a => (h2 a).hptLen)
      hqLE := qLE_andThen p f h1.hqLE (fun a => (h2 a).hqLE)
      hdepStrict := h1.hdepStrict.andThen (fun a => (h2 a).hdepStrict)
      hdepIn := depIn_andThen p f h1.hdepIn (fun a => (h2 a).hdepIn)
      hkCount := h1.hkCount.andThen (fun a => (h2 a).hkCount)
      hstep := trChainStep_trans (Nat.le_add_right base len₁) h1.hstep h2₀.hstep
      hcntT := hcnt .tr nT₁ nT₂ h1.hcntT h2₀.hcntT
      hcntL := hcnt .leaf nL₁ nL₂ h1.hcntL h2₀.hcntL
      hcntN := hcnt .node nN₁ nN₂ h1.hcntN h2₀.hcntN
      hleaf_tree := fun j id hlo hhi hsp => by
        unfold spliceSchedU1 at hsp
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at hsp; exact Or.inl (h1.hleaf_tree j id hlo hlt hsp)
        · rw [ite_eq_right hlt] at hsp; exact Or.inr (h2₀.hleaf_tree j id (by omega) (by omega) hsp)
      hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold spliceSchedU1 at hsi hsj
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_left hj] at hsj
          exact h1.hleaf_inj i j id₁ id₂ hi1 hi hj1 hj hsi hsj hij
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_right hj] at hsj
          intro heq
          have ht1 := h1.hleaf_tree i id₁ hi1 hi hsi
          have ht2 := h2₀.hleaf_tree j id₂ (by omega) (by omega) hsj
          rw [← heq] at ht2
          exact hdisj id₁.1 ht1 ht2
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_left hj] at hsj
          intro heq
          have ht1 := h2₀.hleaf_tree i id₁ (by omega) (by omega) hsi
          have ht2 := h1.hleaf_tree j id₂ hj1 hj hsj
          rw [heq] at ht1
          exact hdisj id₂.1 ht2 ht1
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_right hj] at hsj
          exact h2₀.hleaf_inj i j id₁ id₂ (by omega) (by omega) (by omega) (by omega) hsi hsj hij
      hnode_bounds := fun j L R hlo hhi hsp => by
        unfold spliceSchedU1 at hsp
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at hsp; exact h1.hnode_bounds j L R hlo hlt hsp
        · rw [ite_eq_right hlt] at hsp
          obtain ⟨h1', h2', h3'⟩ := h2₀.hnode_bounds j L R (by omega) (by omega) hsp
          exact ⟨by omega, h2', h3'⟩
      hnode_inj := fun i j L₁ R₁ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold spliceSchedU1 at hsi hsj
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_left hj] at hsj
          exact h1.hnode_inj i j L₁ R₁ L₂ R₂ hi1 hi hj1 hj hsi hsj hij
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_right hj] at hsj
          have hb1 := h1.hnode_bounds i L₁ R₁ hi1 hi hsi
          have hb2 := h2₀.hnode_bounds j L₂ R₂ (by omega) (by omega) hsj
          omega
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_left hj] at hsj
          have hb1 := h2₀.hnode_bounds i L₁ R₁ (by omega) (by omega) hsi
          have hb2 := h1.hnode_bounds j L₂ R₂ hj1 hj hsj
          omega
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_right hj] at hsj
          exact h2₀.hnode_inj i j L₁ R₁ L₂ R₂ (by omega) (by omega) (by omega) (by omega) hsi hsj hij
      htr_lt := fun j hlo hhi htr => by
        unfold spliceSchedU1 at htr ⊢
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢; exact h1.htr_lt j hlo hlt htr
        · rw [ite_eq_right hlt] at htr ⊢; exact h2₀.htr_lt j (by omega) (by omega) htr
      htr_entry := fun j hlo hhi htr ht0 => by
        unfold spliceSchedU1 at htr ⊢
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢; exact h1.htr_entry j hlo hlt htr ht0
        · rw [ite_eq_right hlt] at htr ⊢
          obtain ⟨ht1, hle01, hp01⟩ := h1.hstep ht0
          have he2 := h2₀.htr_entry j (by omega) (by omega) htr ht1
          cases hap0 : st₀.afterPosTag with
          | false =>
            simp only [↓reduceIte]
            cases hap1 : st₁.afterPosTag with
            | false => rw [hap1] at he2; simp only [↓reduceIte] at he2; exact le_trans hle01 he2
            | true =>
              rw [hap1] at he2; simp only [Bool.true_eq_false, ↓reduceIte] at he2
              rcases he2 with ⟨hle, _⟩ | hge
              · exact le_trans hle01 hle
              · have := st₀.htip_lt ht0; omega
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            rcases hp01 hap0 with hge | ⟨hap1, heq01⟩
            · cases hap1 : st₁.afterPosTag with
              | false => rw [hap1] at he2; simp only [↓reduceIte] at he2; exact Or.inr (le_trans hge he2)
              | true =>
                rw [hap1] at he2; simp only [Bool.true_eq_false, ↓reduceIte] at he2
                rcases he2 with ⟨hle, _⟩ | hge2
                · exact Or.inr (le_trans hge hle)
                · exact Or.inr (by omega)
            · rw [hap1] at he2; simp only [Bool.true_eq_false, ↓reduceIte] at he2
              rcases he2 with ⟨hle, habs⟩ | hge2
              · exact Or.inl ⟨by omega, habs⟩
              · exact Or.inr (by omega)
      htr_exit := fun i hlo hhi htr => by
        unfold spliceSchedU1 at htr ⊢
        by_cases hlt : i < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢
          obtain ⟨ht1, hex1⟩ := h1.htr_exit i hlo hlt htr
          obtain ⟨ht2, hle12, hp12⟩ := h2₀.hstep ht1
          refine ⟨ht2, ?_⟩
          cases hap1 : st₁.afterPosTag with
          | false =>
            rw [hap1] at hex1; simp only [↓reduceIte] at hex1
            cases hap2 : st₂.afterPosTag with
            | false => simp only [TrChainState.cast, hap2, ↓reduceIte]; exact le_trans hex1 hle12
            | true => simp only [TrChainState.cast, hap2, Bool.true_eq_false, ↓reduceIte]; exact Or.inl (le_trans hex1 hle12)
          | true =>
            rw [hap1] at hex1; simp only [Bool.true_eq_false, ↓reduceIte] at hex1
            rcases hp12 hap1 with hge | ⟨hap2, heq12⟩
            · cases hap2' : st₂.afterPosTag with
              | false => simp only [TrChainState.cast, hap2', ↓reduceIte]; omega
              | true => simp only [TrChainState.cast, hap2', Bool.true_eq_false, ↓reduceIte]; exact Or.inl (by omega)
            · simp only [TrChainState.cast, hap2, Bool.true_eq_false, ↓reduceIte]
              rcases hex1 with hle | hsq
              · exact Or.inl (by omega)
              · exact Or.inr hsq
        · rw [ite_eq_right hlt] at htr ⊢
          exact h2₀.htr_exit i (by omega) (by omega) htr
      htr_internal := fun i j hi1 hij hj2 htri htrj => by
        unfold spliceSchedU1 at htri htrj ⊢
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at htri ⊢; rw [ite_eq_left hj] at htrj ⊢
          exact h1.htr_internal i j hi1 hij hj htri htrj
        · rw [ite_eq_left hi] at htri ⊢; rw [ite_eq_right hj] at htrj ⊢
          obtain ⟨ht1, hex1⟩ := h1.htr_exit i hi1 hi htri
          have he2 := h2₀.htr_entry j (by omega) (by omega) htrj ht1
          cases hap1 : st₁.afterPosTag with
          | false =>
            rw [hap1] at hex1 he2; simp only [↓reduceIte] at hex1 he2
            exact Or.inl (le_trans hex1 he2)
          | true =>
            rw [hap1] at hex1 he2; simp only [Bool.true_eq_false, ↓reduceIte] at hex1 he2
            rcases he2 with ⟨hle, habs⟩ | hge
            · rcases hex1 with hle1 | hsq
              · exact Or.inl (le_trans hle1 hle)
              · exact Or.inr ⟨hsq, habs⟩
            · exact Or.inl (by omega)
        · omega
        · rw [ite_eq_right hi] at htri ⊢; rw [ite_eq_right hj] at htrj ⊢
          exact h2₀.htr_internal i j (by omega) hij (by omega) htri htrj
      hpt_match := fun H v j hpre hlo hhi => by
        unfold spliceSchedU1
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt, PProg.ptAt_andThen_left H v p f len₁ base j h1.hptLen hlt]
          exact h1.hpt_match H v j hpre hlo hlt
        · rw [ite_eq_right hlt, PProg.ptAt_andThen_right H v p f len₁ base j h1.hptLen (by omega)]
          exact (h2 (p.res H v base)).hpt_match H v j (h1.hpost H v hpre) (by omega) (by omega)
      hpost := fun H v hpre => by
        rw [PProg.res_andThen H v p f len₁ base h1.hptLen]
        exact (h2 (p.res H v base)).hpost H v (h1.hpost H v hpre) }

/-- Relax `pre`/`post`/`trees` and rewrite arithmetic counts on `SliceSpecU1`. -/
theorem SliceSpecU1.congr {α : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c : ShdU1Coins} {p : PProg (QB Lq) Dig α}
    {base len len' nQ nQ' nTrK nTrK' nT nT' nL nL' nN nN' : ℕ}
    {stIn : TrChainState base} {stOut : TrChainState (base + len)} {stOut' : TrChainState (base + len')}
    {trees trees' : ShdTreeId → Prop} {sched : ℕ → RawPtSpecU1}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post post' : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecU1 Lq tag key domain shape c p base len nQ nTrK nT nL nN stIn stOut trees sched pre post)
    (hlen : len = len') (hnQ : nQ ≤ nQ') (hnTrK : nTrK ≤ nTrK') (hnT : nT ≤ nT') (hnL : nL ≤ nL') (hnN : nN ≤ nN')
    (hst : stOut.cast (congrArg (base + ·) hlen) = stOut')
    (htrees : ∀ t, trees t → trees' t)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v a, pre' H v → post H v a → post' H v a) :
    SliceSpecU1 Lq tag key domain shape c p base len' nQ' nTrK' nT' nL' nN' stIn stOut' trees' sched pre' post' := by
  subst hlen
  have hst' : stOut = stOut' := by
    refine TrChainState.ext ?_ ?_ ?_
    · exact congrArg TrChainState.hasTip hst
    · exact congrArg TrChainState.trTip hst
    · exact congrArg TrChainState.afterPosTag hst
  subst hst'
  exact
    { hptLen := h.hptLen
      hqLE := qLE_mono p h.hqLE hnQ
      hdepStrict := h.hdepStrict
      hdepIn := h.hdepIn
      hkCount := h.hkCount.mono hnTrK hnL hnN
      hstep := h.hstep
      hcntT := le_trans h.hcntT hnT
      hcntL := le_trans h.hcntL hnL
      hcntN := le_trans h.hcntN hnN
      hleaf_tree := fun j id h1 h2 hs => htrees _ (h.hleaf_tree j id h1 h2 hs)
      hleaf_inj := h.hleaf_inj
      hnode_bounds := h.hnode_bounds
      hnode_inj := h.hnode_inj
      htr_lt := h.htr_lt
      htr_entry := h.htr_entry
      htr_exit := h.htr_exit
      htr_internal := h.htr_internal
      hpt_match := fun H v j hp h1 h2 => h.hpt_match H v j (hpre H v hp) h1 h2
      hpost := fun H v hp => hpost H v _ hp (h.hpost H v (hpre H v hp)) }

/-- **One-step top-down `andThen + congr` combinator (`SliceSpecU1.seq`)**: chains `h1` with a
continuation `h2` directly on the goal with pure `hasTip`/`trTip`/`afterPosTag` state matching. -/
theorem SliceSpecU1.seq {α β : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c : ShdU1Coins} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len₁ len₂ len nQ₁ nQ₂ nQ nTrK₁ nTrK₂ nTrK nT₁ nT₂ nT nL₁ nL₂ nL nN₁ nN₂ nN : ℕ}
    {st₀ : TrChainState base} {st₁ : TrChainState (base + len₁)} {st₂ : TrChainState (base + len₁ + len₂)}
    {stOut : TrChainState (base + len)}
    {trees₁ trees₂ trees : ShdTreeId → Prop} {sched₁ sched₂ : ℕ → RawPtSpecU1}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post post' : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (h1 : SliceSpecU1 Lq tag key domain shape c p base len₁ nQ₁ nTrK₁ nT₁ nL₁ nN₁ st₀ st₁ trees₁ sched₁ pre mid)
    (h2 : ∀ a, SliceSpecU1 Lq tag key domain shape c (f a) (base + len₁) len₂ nQ₂ nTrK₂ nT₂ nL₂ nN₂ st₁ st₂ trees₂ sched₂
      (fun H v => mid H v a) post)
    (hdisj : ∀ t, trees₁ t → ¬ trees₂ t)
    (hlen : len₁ + len₂ = len) (hnQ : nQ₁ + nQ₂ ≤ nQ) (hnTrK : nTrK₁ + nTrK₂ ≤ nTrK)
    (hnT : nT₁ + nT₂ ≤ nT) (hnL : nL₁ + nL₂ ≤ nL) (hnN : nN₁ + nN₂ ≤ nN)
    (hst : st₂.hasTip = stOut.hasTip ∧ st₂.trTip = stOut.trTip ∧ st₂.afterPosTag = stOut.afterPosTag)
    (htrees : ∀ t, trees₁ t ∨ trees₂ t → trees t)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v b, pre' H v → post H v b → post' H v b) :
    SliceSpecU1 Lq tag key domain shape c (p.andThen f) base len nQ nTrK nT nL nN st₀ stOut trees
      (spliceSchedU1 (base + len₁) sched₁ sched₂) pre' post' :=
  (h1.andThen h2 hdisj).congr hlen hnQ hnTrK hnT hnL hnN
    (TrChainState.ext hst.1 hst.2.1 hst.2.2) htrees hpre hpost

/-- Frame an invariant `inv` through any `SliceSpecU1`. -/
theorem SliceSpecU1.andInv {α : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c : ShdU1Coins} {p : PProg (QB Lq) Dig α} {base len nQ nTrK nT nL nN : ℕ}
    {st₀ : TrChainState base} {st₁ : TrChainState (base + len)}
    {trees : ShdTreeId → Prop} {sched : ℕ → RawPtSpecU1}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecU1 Lq tag key domain shape c p base len nQ nTrK nT nL nN st₀ st₁ trees sched pre post)
    (inv : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    SliceSpecU1 Lq tag key domain shape c p base len nQ nTrK nT nL nN st₀ st₁ trees sched
      (fun H v => pre H v ∧ inv H v) (fun H v a => post H v a ∧ inv H v) :=
  h.congr rfl le_rfl le_rfl le_rfl le_rfl le_rfl rfl (fun _ ht => ht)
    (fun _ _ hp => hp.1) (fun _ _ _ hp hr => ⟨hr, hp.2⟩)

/-- Convert a full `[0, shdU1_zkPts)` `RawPtSpecU1` schedule into `Fin shdU1_zkResPts → ShdU1PtSpec Lq`,
padding indices `[shdU1_zkPts, shdU1_zkResPts)` with `.tr .pad (i - 1) qHeadDig`. -/
def finishSchedU1 (Lq : ℕ) (sched : ℕ → RawPtSpecU1)
    (hnode : ∀ j L R, j < shdU1_zkPts → sched j = .node L R → L < R ∧ R < j)
    (htr : ∀ j, j < shdU1_zkPts → (sched j).isTr = true → (sched j).trM < j)
    (i : Fin shdU1_zkResPts) : ShdU1PtSpec Lq :=
  if hi : i.val < shdU1_zkPts then
    match hs : sched i.val with
    | .leaf id => .leaf id
    | .node L R =>
      have hb := hnode i.val L R hi hs
      have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
      .node ⟨L, by omega⟩ ⟨R, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
    | .squeeze m =>
      have hm := htr i.val hi (by rw [hs]; rfl)
      have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
      .tr .squeeze ⟨m, by rw [hs] at hm; dsimp only [RawPtSpecU1.trM] at hm; omega⟩ qHeadDig
    | .absorb m =>
      have hm := htr i.val hi (by rw [hs]; rfl)
      have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
      .tr .absorb ⟨m, by rw [hs] at hm; dsimp only [RawPtSpecU1.trM] at hm; omega⟩ qHeadDig
    | .absorbExp m =>
      have hm := htr i.val hi (by rw [hs]; rfl)
      have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
      .tr .absorb ⟨m, by rw [hs] at hm; dsimp only [RawPtSpecU1.trM] at hm; omega⟩ qLastDig
  else
    .tr .pad ⟨i.val - 1, by have := i.isLt; omega⟩ qHeadDig

theorem finishSchedU1_of_leaf {Lq : ℕ} {sched : ℕ → RawPtSpecU1} {hnode htr} {i : Fin shdU1_zkResPts}
    (hi : i.val < shdU1_zkPts) {id : ShdU1LeafId} (hs : sched i.val = .leaf id) :
    finishSchedU1 Lq sched hnode htr i = .leaf id := by
  unfold finishSchedU1; rw [dite_eq_left hi]; split <;> simp_all

theorem finishSchedU1_of_node {Lq : ℕ} {sched : ℕ → RawPtSpecU1} {hnode htr} {i : Fin shdU1_zkResPts}
    (hi : i.val < shdU1_zkPts) {L R : ℕ} (hs : sched i.val = .node L R) :
    ∃ hL hR hne, finishSchedU1 Lq sched hnode htr i = .node ⟨L, hL⟩ ⟨R, hR⟩ hne := by
  have hb := hnode i.val L R hi hs
  have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : L < shdU1_zkResPts := by omega
  have hR : R < shdU1_zkResPts := by omega
  refine ⟨hL, hR, Fin.ne_of_val_ne (by dsimp only; omega), ?_⟩
  unfold finishSchedU1; rw [dite_eq_left hi]
  split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
  rfl

theorem finishSchedU1_of_squeeze {Lq : ℕ} {sched : ℕ → RawPtSpecU1} {hnode htr} {i : Fin shdU1_zkResPts}
    (hi : i.val < shdU1_zkPts) {m : ℕ} (hs : sched i.val = .squeeze m) :
    ∃ hm, finishSchedU1 Lq sched hnode htr i = .tr .squeeze ⟨m, hm⟩ qHeadDig := by
  have hm0 := htr i.val hi (by rw [hs]; rfl)
  rw [hs] at hm0; dsimp only [RawPtSpecU1.trM] at hm0
  have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨by omega, ?_⟩
  unfold finishSchedU1; rw [dite_eq_left hi]
  split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
  rfl

theorem finishSchedU1_of_absorb {Lq : ℕ} {sched : ℕ → RawPtSpecU1} {hnode htr} {i : Fin shdU1_zkResPts}
    (hi : i.val < shdU1_zkPts) {m : ℕ} (hs : sched i.val = .absorb m) :
    ∃ hm, finishSchedU1 Lq sched hnode htr i = .tr .absorb ⟨m, hm⟩ qHeadDig := by
  have hm0 := htr i.val hi (by rw [hs]; rfl)
  rw [hs] at hm0; dsimp only [RawPtSpecU1.trM] at hm0
  have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨by omega, ?_⟩
  unfold finishSchedU1; rw [dite_eq_left hi]
  split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
  rfl

theorem finishSchedU1_of_absorbExp {Lq : ℕ} {sched : ℕ → RawPtSpecU1} {hnode htr} {i : Fin shdU1_zkResPts}
    (hi : i.val < shdU1_zkPts) {m : ℕ} (hs : sched i.val = .absorbExp m) :
    ∃ hm, finishSchedU1 Lq sched hnode htr i = .tr .absorb ⟨m, hm⟩ qLastDig := by
  have hm0 := htr i.val hi (by rw [hs]; rfl)
  rw [hs] at hm0; dsimp only [RawPtSpecU1.trM] at hm0
  have hRes := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨by omega, ?_⟩
  unfold finishSchedU1; rw [dite_eq_left hi]
  split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
  rfl

/-- **Master `SliceSpecU1 → ShdU1ScheduleMatch` finisher (`SliceSpecU1.finish`)**:
lifts a complete `[0, shdU1_zkPts)` W16R2 `SliceSpecU1` family directly into `ShdU1ScheduleMatch`,
padding indices `[shdU1_zkPts, shdU1_zkResPts)` via `shdP_zkPad` and discharging all 11 fields of
`ShdU1ScheduleMatch` in one theorem. -/
theorem SliceSpecU1.finish {X Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {prog : X → ShdU1Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)}
    {st₀ : TrChainState 0} {stEnd : TrChainState (0 + shdU1_zkPts)}
    {trees : ShdTreeId → Prop} {sched : ℕ → RawPtSpecU1}
    (x₀ : X) (c₀ : ShdU1Coins)
    (hSlice : ∀ x c, SliceSpecU1 Lq tag key domain shape c (prog x c) 0 shdU1_zkPts
      shdU1_zkQueries shdU1_zkResT shdU1_zkTrPts shdU1_zkLeaves shdU1_zkNodes
      st₀ stEnd trees sched (fun _ _ => True) (fun _ _ _ => True)) :
    let h₀ := hSlice x₀ c₀
    ShdU1ScheduleMatch Lq hL20 tag key domain shape prog
      (finishSchedU1 Lq sched
        (fun j L R hj hs => let hb := h₀.hnode_bounds j L R (Nat.zero_le _) (by omega) hs; ⟨hb.2.1, hb.2.2⟩)
        (fun j hj htr => h₀.htr_lt j (Nat.zero_le _) (by omega) htr)) := by
  intro h₀
  set hnodeB : ∀ j L R, j < shdU1_zkPts → sched j = .node L R → L < R ∧ R < j :=
    fun j L R hj hs => let hb := h₀.hnode_bounds j L R (Nat.zero_le _) (by omega) hs; ⟨hb.2.1, hb.2.2⟩
  set htrB : ∀ j, j < shdU1_zkPts → (sched j).isTr = true → (sched j).trM < j :=
    fun j hj htr => h₀.htr_lt j (Nat.zero_le _) (by omega) htr
  set fsched := finishSchedU1 Lq sched hnodeB htrB
  have hf_leaf : ∀ {i : Fin shdU1_zkResPts} {id}, i.val < shdU1_zkPts → sched i.val = .leaf id →
      fsched i = .leaf id := fun hi hs => finishSchedU1_of_leaf hi hs
  have hf_node : ∀ {i : Fin shdU1_zkResPts} {L R}, i.val < shdU1_zkPts → sched i.val = .node L R →
      ∃ hL hR hne, fsched i = .node ⟨L, hL⟩ ⟨R, hR⟩ hne := fun hi hs => finishSchedU1_of_node hi hs
  have hf_sq : ∀ {i : Fin shdU1_zkResPts} {m}, i.val < shdU1_zkPts → sched i.val = .squeeze m →
      ∃ hm, fsched i = .tr .squeeze ⟨m, hm⟩ qHeadDig := fun hi hs => finishSchedU1_of_squeeze hi hs
  have hf_abs : ∀ {i : Fin shdU1_zkResPts} {m}, i.val < shdU1_zkPts → sched i.val = .absorb m →
      ∃ hm, fsched i = .tr .absorb ⟨m, hm⟩ qHeadDig := fun hi hs => finishSchedU1_of_absorb hi hs
  have hf_absE : ∀ {i : Fin shdU1_zkResPts} {m}, i.val < shdU1_zkPts → sched i.val = .absorbExp m →
      ∃ hm, fsched i = .tr .absorb ⟨m, hm⟩ qLastDig := fun hi hs => finishSchedU1_of_absorbExp hi hs
  have hResLe : shdU1_zkPts ≤ shdU1_zkResPts := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1
  have hPtsPos : 0 < shdU1_zkPts := by rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]; norm_num
  have hkind_lt : ∀ (i : Fin shdU1_zkResPts), i.val < shdU1_zkPts → (fsched i).kind = (sched i.val).kind := by
    intro i hi
    cases hs : sched i.val with
    | leaf id => rw [hf_leaf hi hs]; rfl
    | node L R => obtain ⟨_, _, _, heq⟩ := hf_node hi hs; rw [heq]; rfl
    | squeeze m => obtain ⟨_, heq⟩ := hf_sq hi hs; rw [heq]; rfl
    | absorb m => obtain ⟨_, heq⟩ := hf_abs hi hs; rw [heq]; rfl
    | absorbExp m => obtain ⟨_, heq⟩ := hf_absE hi hs; rw [heq]; rfl
  have hkind_ge : ∀ (i : Fin shdU1_zkResPts), ¬ i.val < shdU1_zkPts → (fsched i).kind = .tr := by
    intro i hi
    unfold fsched finishSchedU1; rw [dite_eq_right hi]; rfl
  have hcard_lt : ∀ (kd : ShdQKind),
      (univ.filter (fun i : Fin shdU1_zkResPts => i.val < shdU1_zkPts ∧ (fsched i).kind = kd)).card
        = ((Finset.range shdU1_zkPts).filter (fun k => (sched (0 + k)).kind = kd)).card := by
    intro kd
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hlt, hk⟩ := (mem_filter.mp hi).2
      rw [hkind_lt i hlt] at hk
      exact mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simpa using hk⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk
      obtain ⟨hlt, hk'⟩ := mem_filter.mp hk
      have hlt' : k < shdU1_zkPts := Finset.mem_range.mp hlt
      refine ⟨⟨k, lt_of_lt_of_le hlt' hResLe⟩, mem_filter.mpr ⟨mem_univ _, hlt', ?_⟩, rfl⟩
      rw [hkind_lt _ hlt']; simpa using hk'
  have hpts_lt : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) (i : Fin shdU1_zkResPts),
      i.val < shdU1_zkPts →
      RawPtMatchU1 Lq tag key domain shape s.1 (extend s.2)
        (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) (sched i.val) := by
    intro x H s i hi
    obtain ⟨q, hpt, hmat⟩ := (hSlice x s.1).hpt_match H (extend s.2) i.val trivial (Nat.zero_le _) (by omega)
    unfold PProg.ptsOf
    rw [hpt]; exact hmat
  have hpts_ge : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) (i : Fin shdU1_zkResPts),
      ¬ i.val < shdU1_zkPts →
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
        = shdP_zkPad Lq hL20 i.val (s.2 ⟨i.val - 1, by have := i.isLt; omega⟩) := by
    intro x H s i hi
    have hnone : (prog x s.1).ptAt H (extend s.2) 0 i.val = none := by
      cases hp : (prog x s.1).ptAt H (extend s.2) 0 i.val with
      | none => rfl
      | some q =>
        have hlt := PProg.ptAt_some_lt H (extend s.2) (prog x s.1) shdU1_zkPts 0 i.val q
          (hSlice x s.1).hptLen.toPtLE hp
        omega
    unfold PProg.ptsOf
    rw [hnone, Option.getD_none, ite_eq_right (by omega : i.val ≠ 0)]
    unfold extend
    rw [dite_eq_left (by have := i.isLt; omega : i.val - 1 < shdU1_zkResPts)]
  have hext_eq : ∀ (v : Fin shdU1_zkResPts → Dig) (m : ℕ) (hm : m < shdU1_zkResPts),
      extend v m = v ⟨m, hm⟩ := fun _ _ hm => dite_eq_left hm
  refine
    { hcntT := by
        have hsub : univ.filter (fun i : Fin shdU1_zkResPts => (fsched i).kind = .tr)
            ⊆ univ.filter (fun i : Fin shdU1_zkResPts => i.val < shdU1_zkPts ∧ (fsched i).kind = .tr)
              ∪ univ.filter (fun i : Fin shdU1_zkResPts => ¬ i.val < shdU1_zkPts) := by
          intro i hi
          by_cases hlt : i.val < shdU1_zkPts
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt, (mem_filter.mp hi).2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        have hgeCard : (univ.filter (fun i : Fin shdU1_zkResPts => ¬ i.val < shdU1_zkPts)).card
            = shdU1_zkResPts - shdU1_zkPts := by
          rw [← Finset.card_range (shdU1_zkResPts - shdU1_zkPts)]
          refine Finset.card_bij (fun (i : Fin shdU1_zkResPts) _ => i.val - shdU1_zkPts) ?_ ?_ ?_
          · intro i hi
            have hge := (mem_filter.mp hi).2; have hlt := i.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (mem_filter.mp hi₁).2; have h2 := (mem_filter.mp hi₂).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            refine ⟨⟨shdU1_zkPts + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [hcard_lt .tr, hgeCard] at hle
        have h1 := h₀.hcntT
        have hnums := shdU1_zkProg_counts
        have hResT : shdU1_zkResT = 1048576 := by unfold shdU1_zkResT; norm_num
        omega
      hcntL := by
        have hsub : univ.filter (fun i : Fin shdU1_zkResPts => (fsched i).kind = .leaf)
            ⊆ univ.filter (fun i : Fin shdU1_zkResPts => i.val < shdU1_zkPts ∧ (fsched i).kind = .leaf) := by
          intro i hi
          have hk := (mem_filter.mp hi).2
          by_cases hlt : i.val < shdU1_zkPts
          · exact mem_filter.mpr ⟨mem_univ _, hlt, hk⟩
          · rw [hkind_ge i hlt] at hk; cases hk
        exact ((Finset.card_le_card hsub).trans (le_of_eq (hcard_lt .leaf))).trans h₀.hcntL
      hcntN := by
        have hsub : univ.filter (fun i : Fin shdU1_zkResPts => (fsched i).kind = .node)
            ⊆ univ.filter (fun i : Fin shdU1_zkResPts => i.val < shdU1_zkPts ∧ (fsched i).kind = .node) := by
          intro i hi
          have hk := (mem_filter.mp hi).2
          by_cases hlt : i.val < shdU1_zkPts
          · exact mem_filter.mpr ⟨mem_univ _, hlt, hk⟩
          · rw [hkind_ge i hlt] at hk; cases hk
        exact ((Finset.card_le_card hsub).trans (le_of_eq (hcard_lt .node))).trans h₀.hcntN
      hleaf_inj := fun i j id₁ id₂ hsi hsj hij => by
        by_cases hi : i.val < shdU1_zkPts <;> by_cases hj : j.val < shdU1_zkPts
        · cases h1 : sched i.val with
          | leaf id₁' =>
            rw [hf_leaf hi h1] at hsi; cases hsi
            cases h2 : sched j.val with
            | leaf id₂' =>
              rw [hf_leaf hj h2] at hsj; cases hsj
              exact h₀.hleaf_inj i.val j.val id₁ id₂ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
                h1 h2 (Fin.val_ne_of_ne hij)
            | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hj h2; rw [heq] at hsj; cases hsj
            | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hj h2; rw [heq] at hsj; cases hsj
            | absorb _ => obtain ⟨_, heq⟩ := hf_abs hj h2; rw [heq] at hsj; cases hsj
            | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hj h2; rw [heq] at hsj; cases hsj
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi h1; rw [heq] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi h1; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi h1; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi h1; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsj; rw [dite_eq_right hj] at hsj; cases hsj
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      hnode_inj := fun i j L₁ R₁ h₁ L₂ R₂ h₂ hsi hsj hij => by
        by_cases hi : i.val < shdU1_zkPts <;> by_cases hj : j.val < shdU1_zkPts
        · cases h1' : sched i.val with
          | node L₁' R₁' =>
            obtain ⟨_, _, _, heq1⟩ := hf_node hi h1'; rw [heq1] at hsi; cases hsi
            cases h2' : sched j.val with
            | node L₂' R₂' =>
              obtain ⟨_, _, _, heq2⟩ := hf_node hj h2'; rw [heq2] at hsj; cases hsj
              exact Fin.ne_of_val_ne (h₀.hnode_inj i.val j.val _ _ _ _ (Nat.zero_le _) (by omega)
                (Nat.zero_le _) (by omega) h1' h2' (Fin.val_ne_of_ne hij))
            | leaf _ => rw [hf_leaf hj h2'] at hsj; cases hsj
            | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hj h2'; rw [heq] at hsj; cases hsj
            | absorb _ => obtain ⟨_, heq⟩ := hf_abs hj h2'; rw [heq] at hsj; cases hsj
            | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hj h2'; rw [heq] at hsj; cases hsj
          | leaf _ => rw [hf_leaf hi h1'] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi h1'; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi h1'; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi h1'; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsj; rw [dite_eq_right hj] at hsj; cases hsj
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      htr_order := fun i j tk₁ m₁ ext₁ tk₂ m₂ ext₂ hij hsi hsj => by
        by_cases hj : j.val < shdU1_zkPts
        · have hi : i.val < shdU1_zkPts := lt_trans hij hj
          cases h1' : sched i.val with
          | leaf _ => rw [hf_leaf hi h1'] at hsi; cases hsi
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi h1'; rw [heq] at hsi; cases hsi
          | squeeze m₁' =>
            obtain ⟨_, heq1⟩ := hf_sq hi h1'; rw [heq1] at hsi; cases hsi
            cases h2' : sched j.val with
            | leaf _ => rw [hf_leaf hj h2'] at hsj; cases hsj
            | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hj h2'; rw [heq] at hsj; cases hsj
            | squeeze m₂' =>
              obtain ⟨_, heq2⟩ := hf_sq hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨_, hf⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
            | absorb _ =>
              obtain ⟨_, heq2⟩ := hf_abs hj h2'; rw [heq2] at hsj; cases hsj
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            | absorbExp _ =>
              obtain ⟨_, heq2⟩ := hf_absE hj h2'; rw [heq2] at hsj; cases hsj
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | absorb m₁' =>
            obtain ⟨_, heq1⟩ := hf_abs hi h1'; rw [heq1] at hsi; cases hsi
            cases h2' : sched j.val with
            | leaf _ => rw [hf_leaf hj h2'] at hsj; cases hsj
            | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hj h2'; rw [heq] at hsj; cases hsj
            | squeeze m₂' =>
              obtain ⟨_, heq2⟩ := hf_sq hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
            | absorb m₂' =>
              obtain ⟨_, heq2⟩ := hf_abs hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
            | absorbExp m₂' =>
              obtain ⟨_, heq2⟩ := hf_absE hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
          | absorbExp m₁' =>
            obtain ⟨_, heq1⟩ := hf_absE hi h1'; rw [heq1] at hsi; cases hsi
            cases h2' : sched j.val with
            | leaf _ => rw [hf_leaf hj h2'] at hsj; cases hsj
            | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hj h2'; rw [heq] at hsj; cases hsj
            | squeeze m₂' =>
              obtain ⟨_, heq2⟩ := hf_sq hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
            | absorb m₂' =>
              obtain ⟨_, heq2⟩ := hf_abs hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
            | absorbExp m₂' =>
              obtain ⟨_, heq2⟩ := hf_absE hj h2'; rw [heq2] at hsj; cases hsj
              have hi' := h₀.htr_internal i.val j.val (Nat.zero_le _) hij (by omega)
                (by rw [h1']; rfl) (by rw [h2']; rfl)
              rw [h1', h2'] at hi'
              rcases hi' with hle | ⟨hf, _⟩
              · exact Or.inr (Or.inl hle)
              · cases hf
        · unfold fsched finishSchedU1 at hsj; rw [dite_eq_right hj] at hsj; cases hsj; exact Or.inl rfl
      hleaf_pt := fun x H s i id hsi => by
        by_cases hi : i.val < shdU1_zkPts
        · cases hs : sched i.val with
          | leaf id' =>
            rw [hf_leaf hi hs] at hsi; cases hsi
            have hm := hpts_lt x H s i hi; rw [hs] at hm; exact hm
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi hs; rw [heq] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi hs; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi hs; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi hs; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      hnode_pt := fun x H s i L R hLR hsi => by
        by_cases hi : i.val < shdU1_zkPts
        · cases hs : sched i.val with
          | node L' R' =>
            obtain ⟨hL', hR', _, heq⟩ := hf_node hi hs; rw [heq] at hsi; cases hsi
            have hm := hpts_lt x H s i hi; rw [hs] at hm
            obtain ⟨hn, hq⟩ := hm
            generalize heL : extend s.2 L' = dL at hn hq
            generalize heR : extend s.2 R' = dR at hn hq
            rw [hext_eq s.2 L' hL'] at heL; rw [hext_eq s.2 R' hR'] at heR
            subst heL heR
            exact ⟨hn, hq⟩
          | leaf _ => rw [hf_leaf hi hs] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi hs; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi hs; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi hs; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      hsqueeze_pt := fun x H s i m ext hsi => by
        by_cases hi : i.val < shdU1_zkPts
        · cases hs : sched i.val with
          | squeeze m' =>
            obtain ⟨hm', heq⟩ := hf_sq hi hs; rw [heq] at hsi; cases hsi
            have hm := hpts_lt x H s i hi; rw [hs] at hm
            obtain ⟨ctr, hs', hq⟩ := hm
            generalize heM : extend s.2 m' = dM at hs' hq
            rw [hext_eq s.2 m' hm'] at heM; subst heM
            exact ⟨ctr, hs', hq, by rw [hq, qHeadDig_squeeze]⟩
          | leaf _ => rw [hf_leaf hi hs] at hsi; cases hsi
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi hs; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi hs; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi hs; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      habsorb_pt := fun x H i m ext hsi => by
        by_cases hi : i.val < shdU1_zkPts
        · cases hs : sched i.val with
          | leaf _ => rw [hf_leaf hi hs] at hsi; cases hsi
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi hs; rw [heq] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi hs; rw [heq] at hsi; cases hsi
          | absorb m' =>
            obtain ⟨hm', heq⟩ := hf_abs hi hs; rw [heq] at hsi; cases hsi
            refine ⟨fun s => ?_, Or.inl fun s => ?_⟩
            · have hm := hpts_lt x H s i hi; rw [hs] at hm
              obtain ⟨lab, dat, ha, hne, hlt, hq⟩ := hm
              generalize heM : extend s.2 m' = dM at ha hq
              rw [hext_eq s.2 m' hm'] at heM; subst heM
              exact ⟨s.2 ⟨m', hm'⟩, lab, dat, ha, hne, hlt, hq, by rw [hq, qHeadDig_absorb]⟩
            · have hm := hpts_lt x H s i hi; rw [hs] at hm
              obtain ⟨lab, dat, ha, hne, hlt, hq⟩ := hm
              generalize heM : extend s.2 m' = dM at ha hq
              rw [hext_eq s.2 m' hm'] at heM; subst heM
              exact ⟨lab, dat, ha, hne, hlt, hq⟩
          | absorbExp m' =>
            obtain ⟨hm', heq⟩ := hf_absE hi hs; rw [heq] at hsi; cases hsi
            refine ⟨fun s => ?_, Or.inr fun s => ?_⟩
            · have hm := hpts_lt x H s i hi; rw [hs] at hm
              obtain ⟨st, lab, dat, ha, hne, hlt, hq, hlast, _⟩ := hm
              rw [hext_eq s.2 m' hm'] at hlast
              exact ⟨st, lab, dat, ha, hne, hlt, hq, hlast⟩
            · have hm := hpts_lt x H s i hi; rw [hs] at hm
              obtain ⟨_, _, _, _, _, _, _, _, hnot⟩ := hm
              exact hnot
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
      hpad_pt := fun x H s i m ext hsi => by
        by_cases hi : i.val < shdU1_zkPts
        · cases hs : sched i.val with
          | leaf _ => rw [hf_leaf hi hs] at hsi; cases hsi
          | node _ _ => obtain ⟨_, _, _, heq⟩ := hf_node hi hs; rw [heq] at hsi; cases hsi
          | squeeze _ => obtain ⟨_, heq⟩ := hf_sq hi hs; rw [heq] at hsi; cases hsi
          | absorb _ => obtain ⟨_, heq⟩ := hf_abs hi hs; rw [heq] at hsi; cases hsi
          | absorbExp _ => obtain ⟨_, heq⟩ := hf_absE hi hs; rw [heq] at hsi; cases hsi
        · unfold fsched finishSchedU1 at hsi; rw [dite_eq_right hi] at hsi; cases hsi
          have hq := hpts_ge x H s i hi
          exact ⟨hq, by rw [hq, qHeadDig_zkPad]⟩ }

/-- Variant of `SliceSpecU1.finish` accepting any upper bounds `nQ ≤ shdU1_zkQueries`,
`nTrK ≤ shdU1_zkResT`, `nT ≤ shdU1_zkTrPts`, `nL ≤ shdU1_zkLeaves`, `nN ≤ shdU1_zkNodes`. -/
theorem SliceSpecU1.finish_of_le {X Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {prog : X → ShdU1Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)}
    {nQ nTrK nT nL nN : ℕ}
    {st₀ : TrChainState 0} {stEnd : TrChainState (0 + shdU1_zkPts)}
    {trees : ShdTreeId → Prop} {sched : ℕ → RawPtSpecU1}
    (x₀ : X) (c₀ : ShdU1Coins)
    (hSlice : ∀ x c, SliceSpecU1 Lq tag key domain shape c (prog x c) 0 shdU1_zkPts
      nQ nTrK nT nL nN st₀ stEnd trees sched (fun _ _ => True) (fun _ _ _ => True))
    (hnQ : nQ ≤ shdU1_zkQueries) (hnTrK : nTrK ≤ shdU1_zkResT)
    (hnT : nT ≤ shdU1_zkTrPts) (hnL : nL ≤ shdU1_zkLeaves) (hnN : nN ≤ shdU1_zkNodes) :
    let h₀ := hSlice x₀ c₀
    ShdU1ScheduleMatch Lq hL20 tag key domain shape prog
      (finishSchedU1 Lq sched
        (fun j L R hj hs => let hb := h₀.hnode_bounds j L R (Nat.zero_le _) (by omega) hs; ⟨hb.2.1, hb.2.2⟩)
        (fun j hj htr => h₀.htr_lt j (Nat.zero_le _) (by omega) htr)) :=
  SliceSpecU1.finish x₀ c₀ (fun x c =>
    (hSlice x c).congr rfl hnQ hnTrK hnT hnL hnN rfl (fun _ ht => ht) (fun _ _ hp => hp) (fun _ _ _ _ hp => hp))

/-- Extract the five whole-run program invariants (`PtLE shdU1_zkPts`, `DepAbsorbed`,
`QLE shdU1_zkQueries`, `DepIn`, `KCount`) directly from a full-run `SliceSpecU1`. -/
theorem SliceSpecU1.finish_bounds {X Hdr : Type} {Lq : ℕ}
    {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {prog : X → ShdU1Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)}
    {nQ nTrK nT nL nN : ℕ}
    {st₀ : TrChainState 0} {stEnd : TrChainState (0 + shdU1_zkPts)}
    {trees : ShdTreeId → Prop} {sched : ℕ → RawPtSpecU1}
    (hSlice : ∀ x c, SliceSpecU1 Lq tag key domain shape c (prog x c) 0 shdU1_zkPts
      nQ nTrK nT nL nN st₀ stEnd trees sched (fun _ _ => True) (fun _ _ _ => True))
    (hnQ : nQ ≤ shdU1_zkQueries) (hnTrK : nTrK ≤ shdU1_zkResT)
    (hnL : nL ≤ shdU1_zkLeaves) (hnN : nN ≤ shdU1_zkNodes) :
    (∀ x c, (prog x c).PtLE shdU1_zkPts)
      ∧ (∀ x c, DepAbsorbed (prog x c))
      ∧ (∀ x c, (prog x c).QLE shdU1_zkQueries)
      ∧ (∀ x c, (prog x c).DepIn (ShdRunDepSet Lq tag key domain shape))
      ∧ (∀ x c, (prog x c).KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes) :=
  ⟨fun x c => (hSlice x c).hptLen.toPtLE,
   fun x c => (hSlice x c).hdepStrict.toDepAbsorbed,
   fun x c => qLE_mono _ (hSlice x c).hqLE hnQ,
   fun x c => (hSlice x c).hdepIn,
   fun x c => (hSlice x c).hkCount.mono hnTrK hnL hnN⟩

end SliceEngineU1

/-! ## 3. Zero-Duplication Lifted Non-Merkle Atomic Slices (via `SliceSpecU1.of_r13_noLeaf`) -/

section LiftedAtomicSlices

/-- Pure return W16R2 slice (`0` queries, preserves `TrChainState`, accepts any `sched`). -/
theorem retSliceSpecU1 {α : Type} {Lq : ℕ} {tag : MTag} {key : Option Dig} {domain shape : List UInt8}
    {c : ShdU1Coins} (a : α) (base : ℕ) (st : TrChainState base)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop)
    (hpost : ∀ H v, pre H v → post H v a)
    (sched : ℕ → RawPtSpecU1 := fun _ => .absorb 0) :
    SliceSpecU1 Lq tag key domain shape c (.ret a) base 0 0 0 0 0 0 st st
      (fun _ => False) sched pre post where
  hptLen := rfl
  hqLE := trivial
  hdepStrict := DepStrict.ret a
  hdepIn := trivial
  hkCount := trivial
  hstep := trChainStep_refl st
  hcntT := by simp
  hcntL := by simp
  hcntN := by simp
  hleaf_tree := fun _ _ h1 h2 _ => by omega
  hleaf_inj := fun _ _ _ _ h1 h2 => by omega
  hnode_bounds := fun _ _ _ h1 h2 => by omega
  hnode_inj := fun _ _ _ _ _ _ h1 h2 => by omega
  htr_lt := fun _ h1 h2 => by omega
  htr_entry := fun _ h1 h2 => by omega
  htr_exit := fun _ h1 h2 => by omega
  htr_internal := fun _ _ h1 h2 h3 => by omega
  hpt_match := fun _ _ _ _ h1 h2 => by omega
  hpost := hpost

/-- Lifted single fixed-1-point absorb slice (`trAbsorbKeyed`). -/
theorem trAbsorbSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (t : Tr)
    (label : List UInt8) (hlab64 : label.length ≤ 64) (hlabNe : label ≠ abLabShape)
    (data : List UInt8) (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) :
    SliceSpecU1 Lq tag key domain shape c
      (trAbsorbKeyed Lq hL20 key t label hlab64 data)
      base 1 1 1 1 0 0 st (trChainTip base 1 Nat.zero_lt_one) (fun _ => False) (fun _ => .absorb st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v t' => t'.key = key ∧ t'.state = v base) :=
  SliceSpecU1.of_r13_noLeaf c
    (trAbsorbSliceSpec hL20 hsep domain shape default t label hlab64 hlabNe data base st htip)

/-- Lifted single fixed-1-point squeeze slice (`trSqueezeKeyed`). -/
theorem trSqueezeSliceSpecU1 {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (trSqueezeKeyed Lq h47 key t)
      base 1 1 1 1 0 0 st (trChainTip base 1 Nat.zero_lt_one) (fun _ => False) (fun _ => .squeeze st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v r => r.1 = v base ∧ r.2.key = key ∧ r.2.state = v base) :=
  SliceSpecU1.of_r13_noLeaf c
    (trSqueezeSliceSpec h47 hsep domain shape default t base st htip hnoPos)

/-- Lifted `trChallengeFp2Keyed` slice (`1` `.squeeze`). -/
theorem trChallengeFp2SliceSpecU1 {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (trChallengeFp2Keyed Lq h47 key t)
      base 1 1 1 1 0 0 st (trChainTip base 1 Nat.zero_lt_one) (fun _ => False)
      (spliceSchedU1 (base + 1) (fun _ => .squeeze st.trTip) (fun _ => .absorb 0))
      (fun _ v => t.state = v st.trTip)
      (fun _ v r => r.1 = challengeFp2Of (v base) ∧ r.2.key = key ∧ r.2.state = v base) := by
  have hsc : rawPtSpecToU1 ∘ spliceSched (base + 1) (fun _ => RawPtSpec.squeeze st.trTip) (fun _ => .absorb 0)
      = spliceSchedU1 (base + 1) (fun _ => .squeeze st.trTip) (fun _ => .absorb 0) :=
    rawPtSpecToU1_comp_spliceSched _ _ _
  rw [← hsc]
  exact SliceSpecU1.of_r13_noLeaf c
    (trChallengeFp2SliceSpec h47 hsep domain shape default t base st htip hnoPos)

/-- Lifted `trSqueezeVecKeyed` slice (`n` `.squeeze`s). -/
theorem trSqueezeVecSliceSpecU1 {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (n : ℕ) (t : Tr) (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (trSqueezeVecKeyed Lq h47 key n t)
      base n n n n 0 0 st (trChainAfterVec base st n) (fun _ => False) (rawPtSpecToU1 ∘ squeezeVecSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v r => r.1 = (List.range n).map (fun k => v (base + k))
        ∧ r.2.state = v (trChainAfterVec base st n).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (trSqueezeVecSliceSpec h47 hsep domain shape default n t base st htip hnoPos)

/-- Lifted `trChallengeFp2VecKeyed` slice (`n` `.squeeze`s). -/
theorem trChallengeFp2VecSliceSpecU1 {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (n : ℕ) (t : Tr) (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (trChallengeFp2VecKeyed Lq h47 key n t)
      base n n n n 0 0 st (trChainAfterVec base st n) (fun _ => False) (rawPtSpecToU1 ∘ squeezeVecSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v r => r.1 = (List.range n).map (fun k => challengeFp2Of (v (base + k)))
        ∧ r.2.state = v (trChainAfterVec base st n).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (trChallengeFp2VecSliceSpec h47 hsep domain shape default n t base st htip hnoPos)

/-- Specialized `trChallengeFp2VecSliceSpecU1` for `0 < n` with explicit `trChainTip`. -/
theorem trChallengeFp2VecSliceSpecU1_n {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (n : ℕ) (hn : 0 < n) (t : Tr) (base : ℕ) (st : TrChainState base)
    (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (trChallengeFp2VecKeyed Lq h47 key n t)
      base n n n n 0 0 st (trChainTip base n hn)
      (fun _ => False) (rawPtSpecToU1 ∘ squeezeVecSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.1 = (List.range n).map (fun k => challengeFp2Of (v (base + k)))
        ∧ res.2.state = v (base + n - 1)) := by
  have hne : n ≠ 0 := by omega
  exact (trChallengeFp2VecSliceSpecU1 h47 hsep domain shape c n t base st htip hnoPos).congr
    rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by unfold trChainAfterVec; rw [dite_eq_right hne]; exact TrChainState.ext rfl rfl rfl)
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ _ _ hr => by unfold trChainAfterVec at hr; rw [dite_eq_right hne] at hr; exact hr)

/-- Lifted `posTagKeyed` slice (`2` `.squeeze`s, sets `afterPosTag := true`). -/
theorem posTagSliceSpecU1 {Lq : ℕ} (h47 : 47 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    let stOut : TrChainState (base + 2) := ⟨true, st.trTip, fun _ => by have := st.htip_lt htip; omega, true, fun _ => rfl⟩
    let sched : ℕ → RawPtSpecU1 := fun j => if j = base then .squeeze st.trTip else .squeeze base
    SliceSpecU1 Lq tag key domain shape c
      (posTagKeyed Lq h47 key t)
      base 2 2 2 2 0 0 st stOut (fun _ => False) sched
      (fun _ v => t.state = v st.trTip)
      (fun _ v dg => dg = ⟨(challengeFp2Of (v base)).toBytes ++ (challengeFp2Of (v (base + 1))).toBytes,
        by simp [Exec.Block.fp2_toBytes_length]⟩) := by
  intro stOut sched
  have hsc : (rawPtSpecToU1 ∘ fun j => if j = base then RawPtSpec.squeeze st.trTip else .squeeze base) = sched := by
    funext j; dsimp only [Function.comp, sched]; split_ifs <;> rfl
  rw [← hsc]
  exact SliceSpecU1.of_r13_noLeaf c
    (posTagSliceSpec h47 hsep domain shape default t base st htip hnoPos)

/-- Lifted `absorbRootKeyed` slice (`3` `.absorb`s). -/
theorem absorbRootSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins) (t : Tr)
    (label : List UInt8) (hlab64 : label.length ≤ 64) (hlabNe : label ≠ abLabShape)
    (root : Dig) (rows logCols : ℕ) (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) :
    SliceSpecU1 Lq tag key domain shape c
      (absorbRootKeyed Lq hL20 key t label hlab64 root rows logCols)
      base 3 3 3 3 0 0 st (trChainTip base 3 (by norm_num)) (fun _ => False) (rawPtSpecToU1 ∘ absorbRootSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v t' => t'.key = key ∧ t'.state = v (base + 2)) :=
  SliceSpecU1.of_r13_noLeaf c
    (absorbRootSliceSpec hL20 hsep domain shape default t label hlab64 hlabNe root rows logCols base st htip)

/-- Lifted R13 header slice (`shdP_hdrPProgF` at `shdP_runDomain`). -/
theorem hdrSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (c : ShdU1Coins)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (base inRootIdx : ℕ) (hrootLt : inRootIdx < base)
    (st : TrChainState base) (hnoTip : st.hasTip = false) :
    SliceSpecU1 Lq tag key shdP_runDomain w.shape c
      (shdP_hdrPProgF Lq hL20 key w hfit inRoot verdict)
      base 7 9 9 7 0 0 st (trChainTip base 7 (by norm_num)) (fun _ => False) (rawPtSpecToU1 ∘ hdrSched base inRootIdx)
      (fun _ v => inRoot = v inRootIdx)
      (fun _ v t' => t'.key = key ∧ t'.state = v (base + 6)) :=
  SliceSpecU1.of_r13_noLeaf c
    (hdrSliceSpec hL20 hsep default w hfit inRoot verdict base inRootIdx hrootLt st hnoTip)

/-- W16R2's `"expected-IO"` absorb (`123` bytes vs `shdU1_runDomain`'s `85`-byte `startMsg`) is
deterministically outside `ShdRunDepSet` under `KeySep`. -/
theorem shdU1_abLabExp_notMem_depSet {Lq : ℕ} {tag : MTag} {key : Option Dig} (hsep : KeySep tag key)
    (shape : List UInt8) (d₁ inDig inRoot : Dig)
    (ha : (absorbMsg d₁ abLabExp (abExpMsg inDig inRoot)).length ≤ Lq) :
    (key, ⟨absorbMsg d₁ abLabExp (abExpMsg inDig inRoot), ha⟩)
      ∉ ShdRunDepSet Lq tag key shdU1_runDomain shape := by
  refine absorb_notMem_depSet_of_len hsep shdU1_runDomain shape d₁ abLabExp (abExpMsg inDig inRoot)
    (by decide) (by decide) ?_ ha
  have hexp := abExpMsg_length inDig inRoot
  have hl1 : abLabExp.length = 11 := by decide
  have hl2 : shdU1_runDomain.length = 73 := shdU1_runDomain_length
  omega

/-- Fixed-schedule W16R2 run header `PProg` at `shdU1_runDomain` (`startMsg shdU1_runDomain`,
sharing the exact 6-absorb tail of `shdP_hdrPProgF`). -/
def shdU1_hdrPProgF (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) : PProg (QB Lq) Dig Tr :=
  have hdom : (startMsg shdU1_runDomain).length ≤ Lq := shdU1_runDomain_start_le hL20
  have hsh : ∀ d₀ : Dig, (absorbMsg d₀ abLabShape w.shape).length ≤ Lq := fun d₀ => by
    rw [absorbMsg_length_eq]
    have : abLabShape.length = 9 := by decide
    omega
  have hexp : ∀ d₁ : Dig, (absorbMsg d₁ abLabExp (abExpMsg w.inDig inRoot)).length ≤ Lq := fun d₁ => by
    rw [absorbMsg_length_eq, abExpMsg_length]
    have : abLabExp.length = 11 := by decide
    omega
  .dep (key, ⟨startMsg shdU1_runDomain, hdom⟩) fun d₀ =>
    .dep (key, ⟨absorbMsg d₀ abLabShape w.shape, hsh d₀⟩) fun d₁ =>
      .pt (key, ⟨absorbMsg d₁ abLabExp (abExpMsg w.inDig inRoot), hexp d₁⟩) fun d₂ =>
        (trAbsorbKeyed Lq hL20 key ⟨d₂, 0, key⟩ abLabPub (by decide) w.pubSt.toList).andThen fun t3 =>
        (trAbsorbKeyed Lq hL20 key t3 abLabPar (by decide) w.params).andThen fun t4 =>
        (trAbsorbKeyed Lq hL20 key t4 abLabCal (by decide) w.calib.toList).andThen fun t5 =>
        (trAbsorbKeyed Lq hL20 key t5 abLabSch (by decide) w.sched.toList).andThen fun t6 =>
        (trAbsorbKeyed Lq hL20 key t6 abLabVer (by decide) [UInt8.ofNat verdict]).andThen fun t7 =>
        trAbsorbKeyed Lq hL20 key t7 abLabChk (by decide) w.chunk

theorem shdU1_hdrPProgF_run {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (G : QB Lq → Dig) :
    (shdU1_hdrPProgF Lq hL20 key (hw hdr) hfit inRoot verdict).run G =
      clsStart shdU1_runDomain key hw (liftH G) (honestStmt hdr inRoot verdict) := by
  unfold shdU1_hdrPProgF clsStart clsHdrOf clsHdrOps honestStmt Tr.newKeyed
  dsimp only [PProg.run]
  have hlp : abLabPub.length = 16 := by decide
  have hlpa : abLabPar.length = 10 := by decide
  have hlc : abLabCal.length = 11 := by decide
  have hls : abLabSch.length = 8 := by decide
  have hlv : abLabVer.length = 16 := by decide
  have hlch : abLabChk.length = 14 := by decide
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 key _ rfl abLabPub (by decide) _
        (by rw [List.Vector.toList_length]; omega) G,
      PProg.run_andThen, trAbsorbKeyed_run Lq hL20 key _ rfl abLabPar (by decide) _
        (by omega) G,
      PProg.run_andThen, trAbsorbKeyed_run Lq hL20 key _ rfl abLabCal (by decide) _
        (by rw [List.Vector.toList_length]; omega) G,
      PProg.run_andThen, trAbsorbKeyed_run Lq hL20 key _ rfl abLabSch (by decide) _
        (by rw [List.Vector.toList_length]; omega) G,
      PProg.run_andThen, trAbsorbKeyed_run Lq hL20 key _ rfl abLabVer (by decide) _
        (by simp only [List.length_singleton]; omega) G,
      trAbsorbKeyed_run Lq hL20 key _ rfl abLabChk (by decide) _
        (by omega) G]
  have hlift : ∀ (k : Option Dig) (m : List UInt8) (hm : m.length ≤ Lq), G (k, ⟨m, hm⟩) = liftH G ⟨k, m⟩ :=
    fun k m hm => (liftH_eq G k m hm).symm
  simp only [hlift, runOps, Tr.absorb]

theorem shdU1_hdrPProgF_run_key (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (G : QB Lq → Dig) :
    ((shdU1_hdrPProgF Lq hL20 key w hfit inRoot verdict).run G).key = key := by
  unfold shdU1_hdrPProgF
  dsimp only [PProg.run]
  repeat rw [PProg.run_andThen]
  rfl

theorem shdU1_hdrPProgF_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) :
    (shdU1_hdrPProgF Lq hL20 key w hfit inRoot verdict).PtLen 7 := by
  unfold shdU1_hdrPProgF
  intro _ _
  refine ⟨6, rfl, fun _ => ?_⟩
  exact (trAbsorbKeyed_ptLen ..).andThen fun _ =>
    (trAbsorbKeyed_ptLen ..).andThen fun _ =>
    (trAbsorbKeyed_ptLen ..).andThen fun _ =>
    (trAbsorbKeyed_ptLen ..).andThen fun _ =>
    (trAbsorbKeyed_ptLen ..).andThen fun _ =>
      trAbsorbKeyed_ptLen ..

theorem shdU1_hdrPProgF_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (shdU1_hdrPProgF Lq hL20 key w hfit inRoot verdict).res H v base = ⟨v (base + 6), 0, key⟩ := by
  unfold shdU1_hdrPProgF
  dsimp only [PProg.res]
  rw [PProg.res_andThen H v _ _ 1 (base + 1) (trAbsorbKeyed_ptLen ..),
      PProg.res_andThen H v _ _ 1 (base + 1 + 1) (trAbsorbKeyed_ptLen ..),
      PProg.res_andThen H v _ _ 1 (base + 1 + 1 + 1) (trAbsorbKeyed_ptLen ..),
      PProg.res_andThen H v _ _ 1 (base + 1 + 1 + 1 + 1) (trAbsorbKeyed_ptLen ..),
      PProg.res_andThen H v _ _ 1 (base + 1 + 1 + 1 + 1 + 1) (trAbsorbKeyed_ptLen ..)]
  simp only [trAbsorbKeyed_res, Nat.add_assoc]

/-- W16R2 header slice (`shdU1_hdrPProgF` at `shdU1_runDomain`), discharging the entire 6-absorb tail
directly from `hdrSliceSpecU1` with zero proof duplication. -/
theorem shdU1_hdrSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (c : ShdU1Coins)
    (w : ClsHdrW) (hfit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (base inRootIdx : ℕ) (hrootLt : inRootIdx < base)
    (st : TrChainState base) (hnoTip : st.hasTip = false) :
    SliceSpecU1 Lq tag key shdU1_runDomain w.shape c
      (shdU1_hdrPProgF Lq hL20 key w hfit inRoot verdict)
      base 7 9 9 7 0 0 st (trChainTip base 7 (by norm_num)) (fun _ => False) (rawPtSpecToU1 ∘ hdrSched base inRootIdx)
      (fun _ v => inRoot = v inRootIdx)
      (fun _ v t' => t'.key = key ∧ t'.state = v (base + 6)) := by
  have hU := hdrSliceSpecU1 hL20 hsep c w hfit inRoot verdict base inRootIdx hrootLt st hnoTip
  have hdepTail : ∀ d₂,
      ((trAbsorbKeyed Lq hL20 key ⟨d₂, 0, key⟩ abLabPub (by decide) w.pubSt.toList).andThen fun t3 =>
       (trAbsorbKeyed Lq hL20 key t3 abLabPar (by decide) w.params).andThen fun t4 =>
       (trAbsorbKeyed Lq hL20 key t4 abLabCal (by decide) w.calib.toList).andThen fun t5 =>
       (trAbsorbKeyed Lq hL20 key t5 abLabSch (by decide) w.sched.toList).andThen fun t6 =>
       (trAbsorbKeyed Lq hL20 key t6 abLabVer (by decide) [UInt8.ofNat verdict]).andThen fun t7 =>
       trAbsorbKeyed Lq hL20 key t7 abLabChk (by decide) w.chunk).DepIn
        (ShdRunDepSet Lq tag key shdU1_runDomain w.shape) := fun d₂ =>
    depIn_andThen _ _ ((trAbsorbKeyed_purePt ..).2.2.2 _) fun _ =>
    depIn_andThen _ _ ((trAbsorbKeyed_purePt ..).2.2.2 _) fun _ =>
    depIn_andThen _ _ ((trAbsorbKeyed_purePt ..).2.2.2 _) fun _ =>
    depIn_andThen _ _ ((trAbsorbKeyed_purePt ..).2.2.2 _) fun _ =>
    depIn_andThen _ _ ((trAbsorbKeyed_purePt ..).2.2.2 _) fun _ =>
      (trAbsorbKeyed_purePt ..).2.2.2 _
  refine
    { hptLen := hU.hptLen
      hqLE := hU.hqLE
      hdepStrict := DepStrict.dep2Pt _ _ _ _ fun _ =>
        (trAbsorbKeyed_purePt ..).2.2.1.andThen fun _ =>
        (trAbsorbKeyed_purePt ..).2.2.1.andThen fun _ =>
        (trAbsorbKeyed_purePt ..).2.2.1.andThen fun _ =>
        (trAbsorbKeyed_purePt ..).2.2.1.andThen fun _ =>
        (trAbsorbKeyed_purePt ..).2.2.1.andThen fun _ =>
          (trAbsorbKeyed_purePt ..).2.2.1
      hdepIn := ⟨Or.inl ⟨rfl, rfl⟩, fun d₀ => ⟨Or.inr (Or.inl ⟨rfl, d₀, rfl⟩), fun _ d₂ => hdepTail d₂⟩⟩
      hkCount := by
        have hk := hU.hkCount
        unfold shdP_hdrPProgF PProg.KCount at hk
        rw [shdQKind_key hsep] at hk
        unfold shdU1_hdrPProgF PProg.KCount
        rw [shdQKind_key hsep]
        exact hk
      hstep := hU.hstep
      hcntT := hU.hcntT
      hcntL := hU.hcntL
      hcntN := hU.hcntN
      hleaf_tree := hU.hleaf_tree
      hleaf_inj := hU.hleaf_inj
      hnode_bounds := hU.hnode_bounds
      hnode_inj := hU.hnode_inj
      htr_lt := hU.htr_lt
      htr_entry := hU.htr_entry
      htr_exit := hU.htr_exit
      htr_internal := hU.htr_internal
      hpt_match := fun H v j hpre h1 h2 => by
        by_cases hjb : j = base
        · subst hjb
          unfold shdU1_hdrPProgF
          dsimp only [PProg.ptAt, Function.comp, hdrSched]
          rw [ite_eq_left rfl, ite_eq_left rfl]
          dsimp only [rawPtSpecToU1]
          refine ⟨_, rfl, _, abLabExp, abExpMsg w.inDig inRoot, _, by decide, by decide, rfl, ?_, ?_⟩
          · rw [qLastDig_abLabExp, hpre]
          · exact shdU1_abLabExp_notMem_depSet hsep w.shape _ w.inDig inRoot _
        · obtain ⟨q, hpt, hmat⟩ := hU.hpt_match H v j hpre h1 h2
          have hptEq : (shdU1_hdrPProgF Lq hL20 key w hfit inRoot verdict).ptAt H v base j
              = (shdP_hdrPProgF Lq hL20 key w hfit inRoot verdict).ptAt H v base j := by
            unfold shdU1_hdrPProgF shdP_hdrPProgF
            dsimp only [PProg.ptAt]
            rw [ite_eq_right hjb, ite_eq_right hjb]
          have hsch : (rawPtSpecToU1 ∘ hdrSched base inRootIdx) j = .absorb (j - 1) := by
            dsimp only [Function.comp, hdrSched]; rw [ite_eq_right hjb]; rfl
          rw [hsch] at hmat ⊢
          exact ⟨q, hptEq.trans hpt, hmat⟩
      hpost := fun H v hpre => hU.hpost H v hpre }

/-- Lifted `scProveFixedProg` slice (`2 * n` alternating absorb/squeeze points). -/
theorem scProveFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (n : ℕ) (active : Bool) (p : WProver n) (t : Tr) (base : ℕ)
    (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (scProveFixedProg Lq hL20 key n active p t)
      base (2 * n) (2 * n) (2 * n) (2 * n) 0 0 st (trChainAfterVec base st (2 * n))
      (fun _ => False) (rawPtSpecToU1 ∘ scFixedSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.1 = (List.range n).map (fun k => challengeFp2Of (v (base + 2 * k + 1)))
        ∧ res.2.2.state = v (trChainAfterVec base st (2 * n)).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (scProveFixedSliceSpec hL20 hsep domain shape default n active p t base st htip hnoPos)

/-- Lifted `trAbsorbVecsFixed` slice (`k` consecutive `pcsVecLabel` absorbs). -/
theorem trAbsorbVecsFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (k : ℕ) (vs : List (List Fp2)) (t : Tr) (base : ℕ)
    (st : TrChainState base) (htip : st.hasTip = true) :
    SliceSpecU1 Lq tag key domain shape c
      (trAbsorbVecsFixed Lq hL20 key k vs t)
      base k k k k 0 0 st (trChainAfterVec base st k) (fun _ => False) (rawPtSpecToU1 ∘ absorbVecSched base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v t' => t'.state = v (trChainAfterVec base st k).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (trAbsorbVecsFixedSliceSpec hL20 hsep domain shape default k vs t base st htip)

/-- Lifted `slotProveFixedProg` slice. -/
theorem slotProveFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (slotProveFixedProg Lq hL20 key P D s active hist acc t)
      base (slotFixedLen P s) (slotFixedLen P s) (slotFixedLen P s) (slotFixedLen P s) 0 0
      st (trChainTip base (slotFixedLen P s) (by unfold slotFixedLen; omega))
      (fun _ => False) (rawPtSpecToU1 ∘ slotFixedSched P s base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.key = key ∧ res.2.state = v (base + slotFixedLen P s - 1)) :=
  SliceSpecU1.of_r13_noLeaf c
    (slotProveFixedSliceSpec hL20 hsep domain shape default P D s active hist acc t base st htip hnoPos)

/-- Lifted `slotsProveFixedProg` slice (`m` consecutive slots starting at `s`). -/
theorem slotsProveFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (P : BlockParams) (D : SlotData P) (b g a : Fp2)
    (m : ℕ) (active : Bool) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (slotsProveFixedProg Lq hL20 key P D b g a m active recs s acc t)
      base (slotsFixedLen P s m) (slotsFixedLen P s m) (slotsFixedLen P s m) (slotsFixedLen P s m) 0 0
      st (trChainAfterVec base st (slotsFixedLen P s m))
      (fun _ => False) (rawPtSpecToU1 ∘ slotsFixedSched P s m base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (trChainAfterVec base st (slotsFixedLen P s m)).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (slotsProveFixedSliceSpec hL20 hsep domain shape default P D b g a m active recs s acc t base st htip hnoPos)

/-- Lifted `slotsProveFixedSliceSpec_n` (explicit `len'` and `trChainTip`). -/
theorem slotsProveFixedSliceSpecU1_n {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (P : BlockParams) (D : SlotData P)
    (beta gamma alpha : Fp2) (m : ℕ) (active : Bool)
    (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr)
    (base len' : ℕ) (hlen : slotsFixedLen P s m = len') (hpos : 0 < len')
    (st : TrChainState base) (htip : st.hasTip = true) (ha : st.afterPosTag = false)
    (tip : ℕ) (htipEq : st.trTip = tip) :
    SliceSpecU1 Lq tag key domain shape c
      (slotsProveFixedProg Lq hL20 key P D beta gamma alpha m active recs s acc t)
      base len' len' len' len' 0 0 st (trChainTip base len' hpos)
      (fun _ => False) (rawPtSpecToU1 ∘ slotsFixedSched P s m base tip)
      (fun _ v => t.state = v tip)
      (fun _ v res => res.2.state = v (base + len' - 1)) :=
  SliceSpecU1.of_r13_noLeaf c
    (slotsProveFixedSliceSpec_n hL20 hsep domain shape default P D beta gamma alpha m active recs s acc t
      base len' hlen hpos st htip ha tip htipEq)

/-- Lifted `stSlotsProveFixedProg` slice (`IN-C` `atLog`-indexed slot loop). -/
theorem stSlotsProveFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (P : BlockParams) (elog : ℕ → ℕ) (D : SlotData P) (b g a : Fp2)
    (m : ℕ) (active : Bool) (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (stSlotsProveFixedProg Lq hL20 key P elog D b g a m active recs s acc t)
      base (slotsFixedLen P s m) (slotsFixedLen P s m) (slotsFixedLen P s m) (slotsFixedLen P s m) 0 0
      st (trChainAfterVec base st (slotsFixedLen P s m))
      (fun _ => False) (rawPtSpecToU1 ∘ slotsFixedSched P s m base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (trChainAfterVec base st (slotsFixedLen P s m)).trTip) :=
  SliceSpecU1.of_r13_noLeaf c
    (stSlotsProveFixedSliceSpec hL20 hsep domain shape default P elog D b g a m active recs s acc t base st htip hnoPos)

/-- Lifted `stSlotsProveFixedSliceSpec_n` (explicit `len'` and `trChainTip`). -/
theorem stSlotsProveFixedSliceSpecU1_n {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (P : BlockParams) (elog : ℕ → ℕ) (D : SlotData P)
    (beta gamma alpha : Fp2) (m : ℕ) (active : Bool)
    (recs : List SlotRec) (s : ℕ) (acc : Acc) (t : Tr)
    (base len' : ℕ) (hlen : slotsFixedLen P s m = len') (hpos : 0 < len')
    (st : TrChainState base) (htip : st.hasTip = true) (ha : st.afterPosTag = false)
    (tip : ℕ) (htipEq : st.trTip = tip) :
    SliceSpecU1 Lq tag key domain shape c
      (stSlotsProveFixedProg Lq hL20 key P elog D beta gamma alpha m active recs s acc t)
      base len' len' len' len' 0 0 st (trChainTip base len' hpos)
      (fun _ => False) (rawPtSpecToU1 ∘ slotsFixedSched P s m base tip)
      (fun _ v => t.state = v tip)
      (fun _ v res => res.2.state = v (base + len' - 1)) :=
  SliceSpecU1.of_r13_noLeaf c
    (stSlotsProveFixedSliceSpec_n hL20 hsep domain shape default P elog D beta gamma alpha m active recs s acc t
      base len' hlen hpos st htip ha tip htipEq)

/-- Lifted `zkBMaskFixedProg` slice. -/
theorem zkBMaskFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (zkBMaskFixedProg Lq hL20 key U hbij active M S tree fs t)
      base (zkBMaskFixedLen S) (zkBMaskFixedLen S) (zkBMaskFixedLen S) (zkBMaskFixedLen S) 0 0
      st (trChainTip base (zkBMaskFixedLen S) (by unfold zkBMaskFixedLen; omega))
      (fun _ => False) (rawPtSpecToU1 ∘ zkBMaskFixedSched S base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (base + zkBMaskFixedLen S - 1)) :=
  SliceSpecU1.of_r13_noLeaf c
    (zkBMaskFixedSliceSpec hL20 hsep domain shape default U hbij active M S tree fs t base st htip hnoPos)

/-- Specialized `zkBMaskFixedSliceSpecU1` with explicit `len'`. -/
theorem zkBMaskFixedSliceSpecU1_n {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (base len' : ℕ) (hlen : zkBMaskFixedLen S = len') (hpos : 0 < len')
    (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (zkBMaskFixedProg Lq hL20 key U hbij active M S tree fs t)
      base len' len' len' len' 0 0 st (trChainTip base len' hpos)
      (fun _ => False) (rawPtSpecToU1 ∘ zkBMaskFixedSched S base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (base + len' - 1)) :=
  (zkBMaskFixedSliceSpecU1 hL20 hsep domain shape c U hbij active M S tree fs t base st htip hnoPos).congr
    hlen (by omega) (by omega) (by omega) le_rfl le_rfl
    (trChainState_heq (by omega) rfl (by dsimp only [trChainTip]; omega) rfl)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by rwa [← hlen])

/-- Lifted `openingAuditFixedProg` slice (also covering `TE` endpoint openings via `tokenEpHdrOk`). -/
theorem openingAuditFixedSliceSpecU1 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (active : Bool) (hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr)
    (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree active hdrOk cl t)
      base (openingAuditFixedLen nClaims rows nGroups prm.nQ) (openingAuditFixedLen nClaims rows nGroups prm.nQ)
      (openingAuditFixedLen nClaims rows nGroups prm.nQ) (openingAuditFixedLen nClaims rows nGroups prm.nQ) 0 0
      st (trChainTip base (openingAuditFixedLen nClaims rows nGroups prm.nQ) (by unfold openingAuditFixedLen; omega))
      (fun _ => False) (rawPtSpecToU1 ∘ openingAuditFixedSched nClaims rows nGroups prm.nQ base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (base + openingAuditFixedLen nClaims rows nGroups prm.nQ - 1)) :=
  SliceSpecU1.of_r13_noLeaf c
    (openingAuditFixedSliceSpec hL20 hsep domain shape default prm depth nClaims rows nGroups g T tree active hdrOk cl t
      base st htip hnoPos)

/-- Specialized `openingAuditFixedSliceSpecU1` with explicit `len'`. -/
theorem openingAuditFixedSliceSpecU1_n {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8) (c : ShdU1Coins)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr)
    (base len' : ℕ) (hlen : openingAuditFixedLen nClaims rows nGroups prm.nQ = len') (hpos : 0 < len')
    (st : TrChainState base) (htip : st.hasTip = true) (hnoPos : st.afterPosTag = false) :
    SliceSpecU1 Lq tag key domain shape c
      (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree active hdrOk cl t)
      base len' len' len' len' 0 0 st (trChainTip base len' hpos)
      (fun _ => False) (rawPtSpecToU1 ∘ openingAuditFixedSched nClaims rows nGroups prm.nQ base st.trTip)
      (fun _ v => t.state = v st.trTip)
      (fun _ v res => res.2.state = v (base + len' - 1)) :=
  (openingAuditFixedSliceSpecU1 hL20 hsep domain shape c prm depth nClaims rows nGroups g T tree active hdrOk cl t
    base st htip hnoPos).congr
    hlen (by omega) (by omega) (by omega) le_rfl le_rfl
    (trChainState_heq (by omega) rfl (by dsimp only [trChainTip]; omega) rfl)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by rwa [← hlen])

end LiftedAtomicSlices

/-! ## 4. W16R2 Merkle Tree & Table Slices (`merkleTreeSliceSpecU1`, `merkleTableSliceSpecU1`, `merkleMaskTableSliceSpecU1`) -/

section MerkleSlicesU1

/-- Static schedule of a W16R2 Merkle tree `tid : ShdTreeId` of depth `d = shdU1TreeDepthOf tid`
starting at `base` (`2^d` `.leaf`s + `2^d - 1` `.node`s). -/
def merkleTreeSchedU1 (tid : ShdTreeId) (base : ℕ) (j : ℕ) : RawPtSpecU1 :=
  let d := shdU1TreeDepthOf tid
  if hlt : j - base < 2 ^ d then .leaf ⟨tid, ⟨j - base, hlt⟩⟩
  else
    let p := merkleChildOff d (j - base - 2 ^ d)
    .node (base + p.1) (base + p.2)

/-- **W16R2 Merkle tree slice (`merkleTreeProg`)** for tree `tid : ShdTreeId` at depth
`d = shdU1TreeDepthOf tid` (`2^d` `.leaf`s with `shdU1LeafSalt c ⟨tid, j⟩` + `2^d - 1` `.node`s,
`0` `.tr`s; leaves `TrChainState` unchanged). -/
theorem merkleTreeSliceSpecU1 {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (tid : ShdTreeId) (base : ℕ) (st : TrChainState base)
    (colOf : Fin (2 ^ shdU1TreeDepthOf tid) → List UInt8)
    (hcol : ∀ j, (colOf j).length ≤ Lq)
    (h8 : ∀ j, (colOf j).length % 8 = 0)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let d := shdU1TreeDepthOf tid
    let len := 2 ^ d + (2 ^ d - 1)
    let stOut : TrChainState (base + len) := ⟨st.hasTip, st.trTip,
      fun h => by have := st.htip_lt h; have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega,
      st.afterPosTag, st.hpos⟩
    SliceSpecU1 Lq tag key domain shape c
      (merkleTreeProg Lq h64 tag d colOf hcol (fun j => shdU1LeafSalt c ⟨tid, j⟩))
      base len (2 ^ d + 2 ^ d + (2 ^ d - 1)) 0 0 (2 ^ d) (2 ^ d - 1)
      st stOut (fun t => t = tid) (merkleTreeSchedU1 tid base) pre
      (fun _ v tr => tr = levelsOfV v d base ∧ tr.getRoot = v (base + len - 1)) := by
  intro d len stOut
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine
    { hptLen := merkleTreeProg_ptLen Lq h64 tag d colOf hcol _
      hqLE := merkleTreeProg_qLE Lq h64 tag d colOf hcol _
      hdepStrict := merkleTreeProg_depStrict Lq h64 tag d colOf hcol _
      hdepIn := merkleTreeProg_depIn_run Lq h64 tag key domain shape d colOf hcol h8 _
      hkCount := by
        simpa [merkleTreeProg] using (leafLayerAux_kCount Lq h64 hsep (2 ^ d) colOf hcol h8
          (fun j => shdU1LeafSalt c ⟨tid, j⟩)).andThen (fun lv => buildLevelsProg_kCount Lq h64 hsep d lv)
      hstep := fun h => ⟨h, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by
        have hemp : (Finset.range len).filter (fun k => (merkleTreeSchedU1 tid base (base + k)).kind = .tr) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k _ hk => ?_
          unfold merkleTreeSchedU1 at hk; dsimp only at hk
          split_ifs at hk <;> cases hk
        rw [hemp, Finset.card_empty]
      hcntL := by
        have hsub : (Finset.range len).filter (fun k => (merkleTreeSchedU1 tid base (base + k)).kind = .leaf)
            ⊆ Finset.range (2 ^ d) := by
          intro k hk
          have heq := (mem_filter.mp hk).2
          unfold merkleTreeSchedU1 at heq; dsimp only at heq
          by_cases hlt : base + k - base < 2 ^ d
          · exact Finset.mem_range.mpr (by omega)
          · rw [dite_eq_right hlt] at heq; cases heq
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      hcntN := by
        have hsub : (Finset.range len).filter (fun k => (merkleTreeSchedU1 tid base (base + k)).kind = .node)
            ⊆ (Finset.range (2 ^ d - 1)).image (2 ^ d + ·) := by
          intro k hk
          have hmem := Finset.mem_range.mp (mem_filter.mp hk).1
          have heq := (mem_filter.mp hk).2
          unfold merkleTreeSchedU1 at heq; dsimp only at heq
          by_cases hlt : base + k - base < 2 ^ d
          · rw [dite_eq_left hlt] at heq; cases heq
          · exact Finset.mem_image.mpr ⟨k - 2 ^ d, Finset.mem_range.mpr (by omega), by omega⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Finset.card_range]))
      hleaf_tree := fun j id _ _ hs => by
        unfold merkleTreeSchedU1 at hs; dsimp only at hs
        by_cases hlt : j - base < 2 ^ d
        · rw [dite_eq_left hlt] at hs; cases hs; rfl
        · rw [dite_eq_right hlt] at hs; cases hs
      hleaf_inj := fun i j id₁ id₂ hi1 _ hj1 _ hsi hsj hij => by
        unfold merkleTreeSchedU1 at hsi hsj; dsimp only at hsi hsj
        by_cases hi : i - base < 2 ^ d <;> by_cases hj : j - base < 2 ^ d
        · rw [dite_eq_left hi] at hsi; rw [dite_eq_left hj] at hsj
          cases hsi; cases hsj
          intro heq
          have hval : i - base = j - base := congrArg (fun x : ShdU1LeafId => x.2.val) heq
          omega
        · rw [dite_eq_right hj] at hsj; cases hsj
        · rw [dite_eq_right hi] at hsi; cases hsi
        · rw [dite_eq_right hi] at hsi; cases hsi
      hnode_bounds := fun j L R hlo hhi hs => by
        unfold merkleTreeSchedU1 at hs; dsimp only at hs
        dsimp only [len, d] at hhi
        by_cases hlt : j - base < 2 ^ shdU1TreeDepthOf tid
        · rw [dite_eq_left hlt] at hs; cases hs
        · rw [dite_eq_right hlt] at hs; cases hs
          have hm := merkleChildOff_lt (shdU1TreeDepthOf tid) (j - base - 2 ^ (shdU1TreeDepthOf tid)) (by omega)
          exact ⟨Nat.le_add_right _ _, by omega, by omega⟩
      hnode_inj := fun i j L₁ R₁ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold merkleTreeSchedU1 at hsi hsj; dsimp only at hsi hsj
        dsimp only [len, d] at hi2 hj2
        by_cases hi : i - base < 2 ^ shdU1TreeDepthOf tid <;> by_cases hj : j - base < 2 ^ shdU1TreeDepthOf tid
        · rw [dite_eq_left hi] at hsi; cases hsi
        · rw [dite_eq_left hi] at hsi; cases hsi
        · rw [dite_eq_left hj] at hsj; cases hsj
        · rw [dite_eq_right hi] at hsi; rw [dite_eq_right hj] at hsj
          cases hsi; cases hsj
          intro heq
          have hf := merkleChildOff_fst_inj (shdU1TreeDepthOf tid)
            (i - base - 2 ^ (shdU1TreeDepthOf tid)) (j - base - 2 ^ (shdU1TreeDepthOf tid))
            (by omega) (by omega) (by omega)
          omega
      htr_lt := fun j _ _ htr => by
        unfold merkleTreeSchedU1 at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_entry := fun j _ _ htr => by
        unfold merkleTreeSchedU1 at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_exit := fun i _ _ htr => by
        unfold merkleTreeSchedU1 at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_internal := fun i _ _ _ _ htr => by
        unfold merkleTreeSchedU1 at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      hpt_match := fun H v j _ hlo hhi => by
        unfold merkleTreeSchedU1; dsimp only
        by_cases hlt : j - base < 2 ^ d
        · rw [dite_eq_left hlt]
          have hpt := merkleTreeProg_ptAt_leaf Lq h64 tag d colOf hcol (fun r => shdU1LeafSalt c ⟨tid, r⟩)
            H v base ⟨j - base, hlt⟩
          rw [show base + (j - base) = j by omega] at hpt
          exact ⟨_, hpt, H (tag.col, ⟨colOf ⟨j - base, hlt⟩, hcol _⟩), by rw [digPair_length]; exact h64, rfl⟩
        · rw [dite_eq_right hlt]
          have hpt := merkleTreeProg_ptAt_node Lq h64 tag d colOf hcol (fun r => shdU1LeafSalt c ⟨tid, r⟩)
            H v base (j - base - 2 ^ d) (by omega)
          rw [show base + 2 ^ d + (j - base - 2 ^ d) = j by omega] at hpt
          exact ⟨_, hpt, by rw [digPair_length]; exact h64, rfl⟩
      hpost := fun H v _ =>
        ⟨merkleTreeProg_res_eq Lq h64 tag d colOf hcol _ H v base,
         by rw [merkleTreeProg_res_getRoot, show base + 2 ^ d + (2 ^ d - 1) - 1 = base + len - 1 by omega]⟩ }

/-- **W16R2 table-level `merkleTableProg` `SliceSpecU1` wrapper** around `merkleTreeSliceSpecU1`:
avoids duplicating `colBytes_length` / `hsalt` rewrites across all 112 W16R2 Merkle trees. -/
theorem merkleTableSliceSpecU1 {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (tid : ShdTreeId) (d : ℕ) (hd : shdU1TreeDepthOf tid = d)
    (rows : ℕ) (hrows : 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows)
    (hSalt : ∀ j : Fin (2 ^ d), T.salts j.val = shdU1LeafSalt c ⟨tid, Fin.cast (by rw [hd]) j⟩)
    (base : ℕ) (st : TrChainState base) (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let len := 2 ^ d + (2 ^ d - 1)
    let stOut : TrChainState (base + len) := ⟨st.hasTip, st.trTip,
      fun h => Nat.lt_of_lt_of_le (st.htip_lt h) (Nat.le_add_right base len),
      st.afterPosTag, st.hpos⟩
    SliceSpecU1 Lq tag key domain shape c
      (merkleTableProg Lq h64 tag d rows hrows T hT)
      base len (2 ^ d + 2 ^ d + (2 ^ d - 1)) 0 0 (2 ^ d) (2 ^ d - 1)
      st stOut (fun t => t = tid) (merkleTreeSchedU1 tid base) pre
      (fun _ v tr => tr = levelsOfV v d base ∧ tr.getRoot = v (base + len - 1)) := by
  subst hd
  have hsaltEq : (fun j : Fin (2 ^ shdU1TreeDepthOf tid) => T.salts j.val)
      = (fun j : Fin (2 ^ shdU1TreeDepthOf tid) => shdU1LeafSalt c ⟨tid, j⟩) := funext fun j => hSalt j
  unfold merkleTableProg
  rw [hsaltEq]
  exact merkleTreeSliceSpecU1 h64 hsep domain shape c tid base st
    (fun j => colBytes (T.cols j.val))
    (fun j => by rw [colBytes_length, hT j]; exact hrows)
    (fun j => by rw [colBytes_length]; omega) pre

/-- Table-level `merkleTableSliceSpecU1` preserving `pre` and exposing `tr = levelsOfV v d base`
(used for boundary trees `B_0..26` passed to the next segment). -/
theorem merkleTableSliceSpecU1_tree {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (tid : ShdTreeId) (d : ℕ) (hd : shdU1TreeDepthOf tid = d)
    (rows : ℕ) (hrows : 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows)
    (hSalt : ∀ j : Fin (2 ^ d), T.salts j.val = shdU1LeafSalt c ⟨tid, Fin.cast (by rw [hd]) j⟩)
    (base len' q' l' n' : ℕ)
    (hlen : 2 ^ d + (2 ^ d - 1) = len') (hq : 2 ^ d + 2 ^ d + (2 ^ d - 1) = q')
    (hl : 2 ^ d = l') (hn : 2 ^ d - 1 = n')
    (st : TrChainState base) (stOut : TrChainState (base + len'))
    (hst : stOut.hasTip = st.hasTip ∧ stOut.trTip = st.trTip ∧ stOut.afterPosTag = st.afterPosTag)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    SliceSpecU1 Lq tag key domain shape c
      (merkleTableProg Lq h64 tag d rows hrows T hT)
      base len' q' 0 0 l' n' st stOut (fun t => t = tid) (merkleTreeSchedU1 tid base) pre
      (fun G v tr => pre G v ∧ tr = levelsOfV v d base) :=
  (merkleTableSliceSpecU1 h64 hsep domain shape c tid d hd rows hrows T hT hSalt base st pre).congr
    hlen (by omega) le_rfl le_rfl (by omega) (by omega)
    (trChainState_heq (by omega) hst.1.symm hst.2.1.symm hst.2.2.symm)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ hp hr => ⟨hp, hr.1⟩)

/-- Table-level `merkleTableSliceSpecU1` preserving `pre` (used for `A_s`, `M_s`, `H_s`). -/
theorem merkleTableSliceSpecU1_keep {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (tid : ShdTreeId) (d : ℕ) (hd : shdU1TreeDepthOf tid = d)
    (rows : ℕ) (hrows : 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows)
    (hSalt : ∀ j : Fin (2 ^ d), T.salts j.val = shdU1LeafSalt c ⟨tid, Fin.cast (by rw [hd]) j⟩)
    (base len' q' l' n' : ℕ)
    (hlen : 2 ^ d + (2 ^ d - 1) = len') (hq : 2 ^ d + 2 ^ d + (2 ^ d - 1) = q')
    (hl : 2 ^ d = l') (hn : 2 ^ d - 1 = n')
    (st : TrChainState base) (stOut : TrChainState (base + len'))
    (hst : stOut.hasTip = st.hasTip ∧ stOut.trTip = st.trTip ∧ stOut.afterPosTag = st.afterPosTag)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    SliceSpecU1 Lq tag key domain shape c
      (merkleTableProg Lq h64 tag d rows hrows T hT)
      base len' q' 0 0 l' n' st stOut (fun t => t = tid) (merkleTreeSchedU1 tid base) pre
      (fun G v _ => pre G v) :=
  (merkleTableSliceSpecU1 h64 hsep domain shape c tid d hd rows hrows T hT hSalt base st pre).congr
    hlen (by omega) le_rfl le_rfl (by omega) (by omega)
    (trChainState_heq (by omega) hst.1.symm hst.2.1.symm hst.2.2.symm)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ hp _ => hp)

/-- **W16R2 mask-table (`mTab`, depth `12`) `SliceSpecU1` wrapper** specialized to `.m s`. -/
theorem merkleMaskTableSliceSpecU1 {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (s : Fin 28) (S : ℕ) (hrows : 8 * (2 * S + 4) ≤ Lq) (M : MTable)
    (hSalt : ∀ j : Fin (2 ^ 12), M.salts j.val = shdU1LeafSalt c ⟨.m s, j⟩)
    (base : ℕ) (st : TrChainState base) (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let len := 2 ^ 12 + (2 ^ 12 - 1)
    let stOut : TrChainState (base + len) := ⟨st.hasTip, st.trTip,
      fun h => Nat.lt_of_lt_of_le (st.htip_lt h) (Nat.le_add_right base len),
      st.afterPosTag, st.hpos⟩
    SliceSpecU1 Lq tag key domain shape c
      (merkleTableProg Lq h64 tag 12 (2 * S + 4) hrows (mTab S (cosetPt (rootFp 12)) M)
        (fun j => mCol_length S (cosetPt (rootFp 12)) M j.val))
      base len (2 ^ 12 + 2 ^ 12 + (2 ^ 12 - 1)) 0 0 (2 ^ 12) (2 ^ 12 - 1)
      st stOut (fun t => t = .m s) (merkleTreeSchedU1 (.m s) base) pre
      (fun _ v tr => tr = levelsOfV v 12 base ∧ tr.getRoot = v (base + len - 1)) :=
  merkleTableSliceSpecU1 h64 hsep domain shape c (.m s) 12 rfl (2 * S + 4) hrows
    (mTab S (cosetPt (rootFp 12)) M) (fun j => mCol_length S (cosetPt (rootFp 12)) M j.val)
    hSalt base st pre

/-- Mask-table (`mTab`, depth `12`) `SliceSpecU1` wrapper preserving `pre` with concrete counts
(`len = 8191`, `q = 12287`, `l = 4096`, `n = 4095`). -/
theorem merkleMaskTableSliceSpecU1_keep {Lq : ℕ} (h64 : 64 ≤ Lq) {tag : MTag} {key : Option Dig}
    (hsep : KeySep tag key) (domain shape : List UInt8)
    (c : ShdU1Coins) (s : Fin 28) (S : ℕ) (hrows : 8 * (2 * S + 4) ≤ Lq) (M : MTable)
    (hSalt : ∀ j : Fin (2 ^ 12), M.salts j.val = shdU1LeafSalt c ⟨.m s, j⟩)
    (base : ℕ) (st : TrChainState base) (stOut : TrChainState (base + 8191))
    (hst : stOut.hasTip = st.hasTip ∧ stOut.trTip = st.trTip ∧ stOut.afterPosTag = st.afterPosTag)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    SliceSpecU1 Lq tag key domain shape c
      (merkleTableProg Lq h64 tag 12 (2 * S + 4) hrows (mTab S (cosetPt (rootFp 12)) M)
        (fun j => mCol_length S (cosetPt (rootFp 12)) M j.val))
      base 8191 12287 0 0 4096 4095 st stOut (fun t => t = .m s) (merkleTreeSchedU1 (.m s) base) pre
      (fun G v _ => pre G v) :=
  merkleTableSliceSpecU1_keep h64 hsep domain shape c (.m s) 12 rfl (2 * S + 4) hrows
    (mTab S (cosetPt (rootFp 12)) M) (fun j => mCol_length S (cosetPt (rootFp 12)) M j.val)
    hSalt base 8191 12287 4096 4095 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    st stOut hst pre

end MerkleSlicesU1

end ZK60.HonestShieldU1
