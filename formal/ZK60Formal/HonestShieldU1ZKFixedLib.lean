/-
D63 Item (7), Wave 4-part2 (`HonestShieldU1ZKFixedLib.lean`):
static-schedule point-specification (`ShdU1PtSpec`), schedule contract (`ShdU1ScheduleMatch`), and
single-theorem `ShdU1ZKCountWitness` master builder (`shdU1ZKCountWitness_of_schedule`) discharging
ALL 16 counting, freshness, pairwise-collision, dep-hit, and conditional hidden-leaf fields of
`HonestShieldU1ZK.ShdU1ZKCountWitness` directly from `ShdU1ScheduleMatch`, `KeySep`, `hdom35`,
`hdom37`, `hhid_leaf`, and `hhid_inv`!

Reuses `qLastDig`, `qLastDig_abLabExp`, `exposed_card_dig`, `absorb_hit_depSet_card`, `ShdTrKind`,
and all fixed-length `PProg` combinators (`trAbsorbProgF`, `trSqueezeProg_*`, etc.) verbatim from
`HonestShieldZKFixedLib.lean` (via `HonestShieldU1ZKCoins.lean`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldU1ZKCoins

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ZKHonest ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.ProtocolClassify.RunShapeP (classifyProtocolP)

/-! ## 1. Static point schedule (`ShdU1PtSpec`, `ShdU1ScheduleMatch`) & master `ShdU1ZKCountWitness` builder -/

section ScheduleBuilderU1

/-- Static per-index specification for a fixed-schedule W16R2 Shieldstral `PProg` at
`k = shdU1_zkResPts = 6,590,352` (reusing `ShdTrKind` verbatim from `HonestShieldZKFixedLib`). -/
inductive ShdU1PtSpec (Lq : ℕ) where
  | leaf (id : ShdU1LeafId)
  | node (L R : Fin shdU1_zkResPts) (hLR : L ≠ R)
  | tr (tk : ShdTrKind) (m : Fin shdU1_zkResPts) (ext : QB Lq → Dig)

/-- `ShdQKind` of a static W16R2 schedule entry (never `.dep`). -/
def ShdU1PtSpec.kind {Lq : ℕ} : ShdU1PtSpec Lq → ShdQKind
  | .leaf _ => .leaf
  | .node _ _ _ => .node
  | .tr _ _ _ => .tr

theorem ShdU1PtSpec.kind_ne_dep {Lq : ℕ} (e : ShdU1PtSpec Lq) : e.kind ≠ .dep := by
  cases e <;> simp [ShdU1PtSpec.kind]

/-- Pointwise behavioral contract linking `PProg.ptsOf` at `(x, H)` to a static W16R2 schedule `sched`
at `ShdU1Coins`, `ShdU1LeafId`, `shdU1LeafSalt`, `shdU1_zkResPts`, `shdU1_zkResT`, `shdU1_zkLeaves`,
and `shdU1_zkNodes`. -/
structure ShdU1ScheduleMatch {X Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (prog : X → ShdU1Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq) : Prop where
  hcntT : (univ.filter (fun i => (sched i).kind = .tr)).card ≤ shdU1_zkResT
  hcntL : (univ.filter (fun i => (sched i).kind = .leaf)).card ≤ shdU1_zkLeaves
  hcntN : (univ.filter (fun i => (sched i).kind = .node)).card ≤ shdU1_zkNodes
  hleaf_inj : ∀ i j id₁ id₂, sched i = .leaf id₁ → sched j = .leaf id₂ → i ≠ j → id₁ ≠ id₂
  hnode_inj : ∀ i j L₁ R₁ h₁ L₂ R₂ h₂,
    sched i = .node L₁ R₁ h₁ → sched j = .node L₂ R₂ h₂ → i ≠ j → L₁ ≠ L₂
  htr_order : ∀ (i j : Fin shdU1_zkResPts) tk₁ m₁ ext₁ tk₂ m₂ ext₂,
    i.val < j.val → sched i = .tr tk₁ m₁ ext₁ → sched j = .tr tk₂ m₂ ext₂ →
    tk₂ = .pad ∨ i.val ≤ m₂.val ∨ (tk₁ = .squeeze ∧ tk₂ = .absorb)
  hleaf_pt : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) i id,
    sched i = .leaf id →
    ∃ (cd : Dig) (hl : (cd.toList ++ (shdU1LeafSalt s.1 id).toList).length ≤ Lq),
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
        = (tag.leaf, ⟨cd.toList ++ (shdU1LeafSalt s.1 id).toList, hl⟩)
  hnode_pt : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) i L R hLR,
    sched i = .node L R hLR →
    ∃ (hn : ((s.2 L).toList ++ (s.2 R).toList).length ≤ Lq),
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
        = (tag.node, ⟨(s.2 L).toList ++ (s.2 R).toList, hn⟩)
  hsqueeze_pt : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) i m ext,
    sched i = .tr .squeeze m ext →
    ∃ (ctr : UInt64) (hs : (squeezeMsg (s.2 m) ctr).length ≤ Lq),
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = (key, ⟨squeezeMsg (s.2 m) ctr, hs⟩)
        ∧ ext (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) = s.2 m
  habsorb_pt : ∀ x H i m ext,
    sched i = .tr .absorb m ext →
    (∀ (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)),
      ∃ (st : Dig) (label data : List UInt8) (ha : (absorbMsg st label data).length ≤ Lq),
        label ≠ abLabShape ∧ label.length < 2 ^ 64
        ∧ PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = (key, ⟨absorbMsg st label data, ha⟩)
        ∧ ext (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) = s.2 m)
    ∧ ((∀ (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)),
          ∃ (label data : List UInt8) (ha : (absorbMsg (s.2 m) label data).length ≤ Lq),
          label ≠ abLabShape ∧ label.length < 2 ^ 64
          ∧ PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = (key, ⟨absorbMsg (s.2 m) label data, ha⟩))
        ∨ (∀ (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)),
            PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
              ∉ ShdRunDepSet Lq tag key domain shape))
  hpad_pt : ∀ x H (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) i m ext,
    sched i = .tr .pad m ext →
    PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = shdP_zkPad Lq hL20 i.val (s.2 m)
      ∧ ext (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) = s.2 m

private theorem squeeze_ne_absorb_qb_u1 {Lq : ℕ} (k₁ k₂ : Option Dig) (st₁ st₂ : Dig)
    (ctr : UInt64) (label data : List UInt8)
    (hs : (squeezeMsg st₁ ctr).length ≤ Lq) (ha : (absorbMsg st₂ label data).length ≤ Lq) :
    ((k₁, ⟨squeezeMsg st₁ ctr, hs⟩) : QB Lq) ≠ (k₂, ⟨absorbMsg st₂ label data, ha⟩) := by
  intro h
  have hlen : (squeezeMsg st₁ ctr).length = (absorbMsg st₂ label data).length :=
    congrArg (fun q : QB Lq => q.2.1.length) h
  rw [squeezeMsg_length] at hlen
  have habs_len : (absorbMsg st₂ label data).length = 48 + label.length + data.length := by
    simp only [absorbMsg, List.length_append, le64_length, List.Vector.toList_length]; omega
  omega

open Classical in
/-- **Master W16R2 `ShdU1ZKCountWitness` builder (`shdU1ZKCountWitness_of_schedule`)**:
discharges ALL 16 counting, freshness, pairwise-collision, dep-hit, and conditional hidden-leaf
obligations of `ShdU1ZKCountWitness` directly from `ShdU1ScheduleMatch`, `KeySep`, `hdom35`,
`hdom37`, `hhid_leaf`, and `hhid_inv`! -/
noncomputable def shdU1ZKCountWitness_of_schedule {S : ZK60.Block.BlockShape} {Hdr Salt : Type}
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (hsep : KeySep tag key) (hdom35 : domain.length ≠ 35) (hdom37 : domain.length ≠ 37)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) ShdU1Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : ShdU1Coins → Salt)
    (prog : {x // (classifyModelP R).admissible x} → ShdU1Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hprog : ∀ H (x : {x // (classifyModelP R).admissible x}) c,
      (prog x c).run H = (classifyProtocolP R Lq V P Cin h64 hr base).prove H () x.1 c)
    (hk : ∀ x c, (prog x c).PtLE shdU1_zkPts)
    (habs : ∀ x c, DepAbsorbed (prog x c))
    (hq : ∀ x c, (prog x c).QLE shdU1_zkQueries)
    (hdep : ∀ x c, (prog x c).DepIn (ShdRunDepSet Lq tag key domain shape))
    (visSpec : ShdU1RunVisSpec Lq hL20 prog P.refused)
    (hkCount : ∀ x c, (prog x c).KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes)
    (sched : Fin shdU1_zkResPts → ShdU1PtSpec Lq)
    (hsm : ShdU1ScheduleMatch Lq hL20 tag key domain shape prog sched)
    (hhid_leaf : ∀ v, ¬ visSpec.G v → ∀ i, ¬ visSpec.vis v i → ∃ id, sched i = .leaf id)
    (hhid_inv : ∀ x v, ¬ visSpec.G v → ∀ i id, ¬ visSpec.vis v i → sched i = .leaf id →
      ∀ c d, PProg.outOf (prog x (shdU1CoinsSetLeaf c id d)) v = PProg.outOf (prog x c) v) :
    ShdU1ZKCountWitness R Lq hL20 tag key domain shape V P Cin h64 hr base where
  prog := prog
  hprog := hprog
  hk := hk
  habs := habs
  hq := hq
  hdep := hdep
  h512 := shdU1Coins_h512
  visSpec := visSpec
  hkCount := hkCount
  kOf := fun _ _ i => (sched i).kind
  hkind := fun x H s i => by
    cases hsi : sched i with
    | leaf id =>
      obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s i id hsi
      rw [hpt, shdQKind_leaf]; rfl
    | node L R hLR =>
      obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s i L R hLR hsi
      rw [hpt, shdQKind_node hsep]; rfl
    | tr tk m ext =>
      cases tk with
      | squeeze =>
        obtain ⟨ctr, hs, hpt, _⟩ := hsm.hsqueeze_pt x H s i m ext hsi
        rw [hpt, shdQKind_key hsep]; rfl
      | absorb =>
        obtain ⟨st, label, data, ha, _, _, hpt, _⟩ := (hsm.habsorb_pt x H i m ext hsi).1 s
        rw [hpt, shdQKind_key hsep]; rfl
      | pad =>
        rw [(hsm.hpad_pt x H s i m ext hsi).1, shdQKind_zkPad]; rfl
  hcntT := fun _ _ => hsm.hcntT
  hcntL := fun _ _ => hsm.hcntL
  hcntN := fun _ _ => hsm.hcntN
  hcntD := fun _ _ => by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h => ?_)
    exact ShdU1PtSpec.kind_ne_dep (sched i) h
  hfreshT := fun x H i hki z => by
    cases hsi : sched i with
    | leaf _ => rw [hsi] at hki; cases hki
    | node _ _ _ => rw [hsi] at hki; cases hki
    | tr tk m ext =>
      refine exposed_card_dig (fun s => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) m ext (fun s => ?_) z
      cases tk with
      | squeeze => exact (hsm.hsqueeze_pt x H s i m ext hsi).choose_spec.choose_spec.2
      | absorb => exact ((hsm.habsorb_pt x H i m ext hsi).1 s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
      | pad => exact (hsm.hpad_pt x H s i m ext hsi).2
  hfreshL := fun x H i hki z => by
    cases hsi : sched i with
    | leaf id =>
      refine freshU1LeafSalt_card (fun s => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) id qTailDig (fun s => ?_) z
      obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s i id hsi
      rw [hpt, qTailDig_digPair]
    | node _ _ _ => rw [hsi] at hki; cases hki
    | tr _ _ _ => rw [hsi] at hki; cases hki
  hfreshN := fun x H i hki z => by
    cases hsi : sched i with
    | leaf _ => rw [hsi] at hki; cases hki
    | node L R hLR =>
      have h512 : 2 ^ 512 = Fintype.card Dig * Fintype.card Dig := by rw [card_dig_eq, ← pow_add]
      rw [h512]
      refine exposed2_card (fun s => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i)
        L R hLR qHeadDig qTailDig (fun s => ?_) (fun s => ?_) z
      · obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s i L R hLR hsi
        rw [hpt, qHeadDig_digPair]
      · obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s i L R hLR hsi
        rw [hpt, qTailDig_digPair]
    | tr _ _ _ => rw [hsi] at hki; cases hki
  hpairs := fun x H i j hij => by
    have hpt_kind : ∀ (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) r,
        shdQKind tag key (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 r) = (sched r).kind := by
      intro s r
      cases hsr : sched r with
      | leaf id => obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s r id hsr; rw [hpt, shdQKind_leaf]; rfl
      | node L R hLR => obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s r L R hLR hsr; rw [hpt, shdQKind_node hsep]; rfl
      | tr tk m ext =>
        cases tk with
        | squeeze => obtain ⟨ctr, hs, hpt, _⟩ := hsm.hsqueeze_pt x H s r m ext hsr; rw [hpt, shdQKind_key hsep]; rfl
        | absorb => obtain ⟨st, lab, dat, ha, _, _, hpt, _⟩ := (hsm.habsorb_pt x H r m ext hsr).1 s; rw [hpt, shdQKind_key hsep]; rfl
        | pad => rw [(hsm.hpad_pt x H s r m ext hsr).1, shdQKind_zkPad]; rfl
    by_cases hkeq : (sched i).kind = (sched j).kind
    · cases hsi : sched i with
      | leaf id₁ =>
        cases hsj : sched j with
        | leaf id₂ =>
          have hid : id₁ ≠ id₂ := hsm.hleaf_inj i j id₁ id₂ hsi hsj hij
          refine coll_pair_twoU1LeafSalts_card
            (fun s r => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 r) hid qTailDig
            (fun s => ?_) (fun s => ?_)
          · obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s i id₁ hsi; rw [hpt, qTailDig_digPair]
          · obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s j id₂ hsj; rw [hpt, qTailDig_digPair]
        | node _ _ _ => rw [hsi, hsj] at hkeq; cases hkeq
        | tr _ _ _ => rw [hsi, hsj] at hkeq; cases hkeq
      | node L₁ R₁ h₁ =>
        cases hsj : sched j with
        | leaf _ => rw [hsi, hsj] at hkeq; cases hkeq
        | node L₂ R₂ h₂ =>
          have hL : L₁ ≠ L₂ := hsm.hnode_inj i j L₁ R₁ h₁ L₂ R₂ h₂ hsi hsj hij
          rw [← card_dig_eq]
          refine coll_pair_diff_exposed_card
            (fun s r => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 r) hL qHeadDig
            (fun s => ?_) (fun s => ?_)
          · obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s i L₁ R₁ h₁ hsi; rw [hpt, qHeadDig_digPair]
          · obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s j L₂ R₂ h₂ hsj; rw [hpt, qHeadDig_digPair]
        | tr _ _ _ => rw [hsi, hsj] at hkeq; cases hkeq
      | tr tk₁ m₁ ext₁ =>
        cases hsj : sched j with
        | leaf _ => rw [hsi, hsj] at hkeq; cases hkeq
        | node _ _ _ => rw [hsi, hsj] at hkeq; cases hkeq
        | tr tk₂ m₂ ext₂ =>
          have hord : ∀ (a b : Fin shdU1_zkResPts) tka ma exta tkb mb extb,
              a.val < b.val → sched a = .tr tka ma exta → sched b = .tr tkb mb extb →
              2 ^ 256 * (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
                PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 a
                  = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 b)).card
                ≤ Fintype.card (ShdU1Coins × (Fin shdU1_zkResPts → Dig)) := by
            intro a b tka ma exta tkb mb extb hab hsa hsb
            rcases hsm.htr_order a b tka ma exta tkb mb extb hab hsa hsb with rfl | hle | ⟨rfl, rfl⟩
            · have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
                  PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 a
                    = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 b)).card = 0 := by
                refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ heq => ?_)
                rw [(hsm.hpad_pt x H s b mb extb hsb).1] at heq
                cases tka with
                | squeeze =>
                  obtain ⟨ctr, hs, hpta, _⟩ := hsm.hsqueeze_pt x H s a ma exta hsa
                  rw [hpta] at heq
                  exact shdP_zkPad_ne_squeeze Lq hL20 b.val (s.2 mb) key (s.2 ma) ctr hs heq.symm
                | absorb =>
                  obtain ⟨st, lab, dat, ha, _, _, hpta, _⟩ := (hsm.habsorb_pt x H a ma exta hsa).1 s
                  rw [hpta] at heq
                  exact shdP_zkPad_ne_absorb Lq hL20 b.val (s.2 mb) key st lab dat ha heq.symm
                | pad =>
                  rw [(hsm.hpad_pt x H s a ma exta hsa).1] at heq
                  have hlt64 := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.2
                  have hEqIdx := (shdP_zkPad_injective_idx Lq hL20 (lt_trans a.isLt hlt64) (lt_trans b.isLt hlt64) heq).1
                  omega
              rw [h0, Nat.mul_zero]; exact Nat.zero_le _
            · rw [← card_dig_eq]
              refine coll_pair_causal_exposed_card
                (fun c v r => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v r)
                (fun c => PProg.ptsOf_causal (shdP_zkPad Lq hL20) (prog x c) H) hle extb (fun c v => ?_)
              cases tkb with
              | squeeze => exact (hsm.hsqueeze_pt x H (c, v) b mb extb hsb).choose_spec.choose_spec.2
              | absorb => exact ((hsm.habsorb_pt x H b mb extb hsb).1 (c, v)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
              | pad => exact (hsm.hpad_pt x H (c, v) b mb extb hsb).2
            · have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
                  PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 a
                    = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 b)).card = 0 := by
                refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ heq => ?_)
                obtain ⟨ctr, hs, hpta, _⟩ := hsm.hsqueeze_pt x H s a ma exta hsa
                obtain ⟨st, lab, dat, ha, _, _, hptb, _⟩ := (hsm.habsorb_pt x H b mb extb hsb).1 s
                rw [hpta, hptb] at heq
                exact squeeze_ne_absorb_qb_u1 key key (s.2 ma) st ctr lab dat hs ha heq
              rw [h0, Nat.mul_zero]; exact Nat.zero_le _
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact hord i j tk₁ m₁ ext₁ tk₂ m₂ ext₂ hlt hsi hsj
          · have hsymm : univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
                PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
                  = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 j)
                = univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
                  PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 j
                    = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) := by
              ext s; simp [eq_comm]
            rw [hsymm]
            exact hord j i tk₂ m₂ ext₂ tk₁ m₁ ext₁ hgt hsj hsi
    · have h0 := coll_pair_disjoint_kind_card tag key
        (fun (s : ShdU1Coins × (Fin shdU1_zkResPts → Dig)) r =>
          PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 r)
        (i := i) (j := j) (fun s => by rw [hpt_kind s i, hpt_kind s j]; exact hkeq)
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  hdeps := fun x H i => by
    cases hsi : sched i with
    | leaf id =>
      have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
          PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
            ∈ ShdRunDepSet Lq tag key domain shape)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hmem => ?_)
        obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H s i id hsi
        rw [hpt] at hmem; exact leaf_notMem_depSet hsep domain shape cd _ hl hmem
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    | node L R hLR =>
      have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
          PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
            ∈ ShdRunDepSet Lq tag key domain shape)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hmem => ?_)
        obtain ⟨hn, hpt⟩ := hsm.hnode_pt x H s i L R hLR hsi
        rw [hpt] at hmem; exact node_notMem_depSet hsep domain shape _ _ hn hmem
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    | tr tk m ext =>
      cases tk with
      | squeeze =>
        have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
            PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
              ∈ ShdRunDepSet Lq tag key domain shape)).card = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hmem => ?_)
          obtain ⟨ctr, hs, hpt, _⟩ := hsm.hsqueeze_pt x H s i m ext hsi
          rw [hpt] at hmem; exact squeeze_notMem_depSet hsep domain shape hdom35 _ ctr hs hmem
        rw [h0, Nat.mul_zero]; exact Nat.zero_le _
      | absorb =>
        rcases (hsm.habsorb_pt x H i m ext hsi).2 with habs_vm | hnot_mem
        · exact absorb_hit_depSet_card hsep domain shape
            (fun s => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) m habs_vm
        · have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
              PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
                ∈ ShdRunDepSet Lq tag key domain shape)).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hmem => hnot_mem s hmem)
          rw [h0, Nat.mul_zero]; exact Nat.zero_le _
      | pad =>
        have h0 : (univ.filter (fun s : ShdU1Coins × (Fin shdU1_zkResPts → Dig) =>
            PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
              ∈ ShdRunDepSet Lq tag key domain shape)).card = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hmem => ?_)
          rw [(hsm.hpad_pt x H s i m ext hsi).1] at hmem
          exact shdP_zkPad_notMem_depSet Lq hL20 tag key domain shape hdom37 i.val (s.2 m) hmem
        rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  hleaf_hid := fun x H v hg c i hni => by
    obtain ⟨id, hsi⟩ := hhid_leaf v hg i hni
    obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H (c, v) i id hsi
    rw [hpt, shdQKind_leaf]
  hhid_card := fun v hg => by
    have hsub : univ.filter (fun i : Fin shdU1_zkResPts => ¬ visSpec.vis v i)
        ⊆ univ.filter (fun i : Fin shdU1_zkResPts => (sched i).kind = .leaf) := by
      intro i hi
      obtain ⟨id, hsi⟩ := hhid_leaf v hg i (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hsi]; rfl⟩
    exact (Finset.card_le_card hsub).trans hsm.hcntL
  hcond_hid := fun x H v hg i hni o z => by
    obtain ⟨id, hsi⟩ := hhid_leaf v hg i hni
    have h := cond_freshU1LeafSalt_card id (fun c => PProg.outOf (prog x c) v)
      (hhid_inv x v hg i id hni hsi)
      (fun c => PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i) qTailDig
      (fun c => by
        obtain ⟨cd, hl, hpt⟩ := hsm.hleaf_pt x H (c, v) i id hsi
        rw [hpt, qTailDig_digPair])
      o z
    convert h

end ScheduleBuilderU1

end ZK60.HonestShieldU1
