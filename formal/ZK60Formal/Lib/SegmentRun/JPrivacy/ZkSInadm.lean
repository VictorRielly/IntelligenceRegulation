/-
Route (b1), D110, finding b1-inadm-2, option (b): **a static-visibility receipt model for inadmissible inputs**
(`inadmFM`) and its joint exposure specification (`inadmSpecJ : JB1SpecJ (inadmFM ..) x H`, every input `x`, every
oracle `H`).

On an inadmissible input the deployed prover asks no oracle question and publishes one constant output `oI`. The
model has `jZKShape.pts` points, none of which reads the oracle:
* point `0`: the pad query `jPadQ 0 s`, where `s` is the leaf salt of token-plane column `0`; hidden at every `v`;
* points `1 .. nSplit - 1` (`nSplit = chain + leaves`): single pads `jPadQ i (v (i - 1))`, visible at every `v`;
* the last `nodes` points: pair pads `pairQ i (v (i - 2)) (v (i - 1))` (key `none`, message
  `le64 i ++ v (i - 2) ++ v (i - 1)`, 72 bytes), visible at every `v`.

Every answer vector is accepting (`accepts := True`), so the refusal fields are vacuous (`refDep = ∅`). Point `0` is
exposed by its salt, the single pads by `v (i - 1)`, the pair pads by `(v (i - 2), v (i - 1))`; two different points
always differ (their first eight bytes are `le64` of their index). Counts: `nS = chain + leaves`, `nD = nodes`,
`nH = 1`, `depF = ∅`; the caps of `JB1SpecJ` hold with `k = jZKShape.pts`.

The visibility is static, so it cannot serve inside the unchanged `FSModelD` together with the admissible model
(finding b1-inadm-2); it is the inadmissible branch of the output-reading twin framework.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): two different digest pairs give different pair pads; failure control
(`nonVacuity_discriminates`): equal pairs do not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1SliceCore

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSInadm

open Finset
open ZK60 ZK60.Exec ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.J (blocks)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jZKShape_counts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JLeafId jLeafSalt jCoinsSetLeaf)
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore
  (jPadQ jPadQ_qLastDig qLastDig_append_dig jSaltLens jJointSaltLens jJointVCoordLens jJointVPairLens)

/-! ## 1. Queries and their index tag -/

section Queries

/-- The salted leaf whose salt the hidden point `0` carries (token-plane column `0`). -/
def inLeaf0 : JLeafId := ⟨.inl .te, ⟨0, by decide⟩⟩

/-- Points below `nSplit` are single pads (and point `0`); the rest are pair pads. -/
def nSplit : ℕ := jZKShape.chain + jZKShape.leaves

theorem pts_eq_split : jZKShape.pts = nSplit + jZKShape.nodes := by
  obtain ⟨hl, hn, hc, hp, -⟩ := jZKShape_counts
  unfold nSplit; omega

theorem two_le_split : 2 ≤ nSplit := by
  obtain ⟨hl, hn, hc, hp, -⟩ := jZKShape_counts
  unfold nSplit; omega

theorem pts_lt_2_64 : jZKShape.pts < 2 ^ 64 := by
  obtain ⟨hl, hn, hc, hp, -⟩ := jZKShape_counts
  rw [hp]; decide

/-- **Pair pad**: key `none`, message `le64 j ++ a ++ b` (72 bytes). -/
def pairQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (a b : Dig) : QB Lq :=
  (none, ⟨le64 (UInt64.ofNat j) ++ (a.toList ++ b.toList), by
    rw [List.length_append, List.length_append, le64_length, List.Vector.toList_length,
      List.Vector.toList_length]; omega⟩)

/-- The index tag of a query: its first eight bytes. -/
def qTag {Lq : ℕ} (q : QB Lq) : List UInt8 := q.2.1.take 8

theorem qTag_le64 {Lq : ℕ} (key : Option Dig) (j : ℕ) (rest : List UInt8)
    (h : (le64 (UInt64.ofNat j) ++ rest).length ≤ Lq) :
    qTag ((key, ⟨le64 (UInt64.ofNat j) ++ rest, h⟩) : QB Lq) = le64 (UInt64.ofNat j) := by
  unfold qTag
  dsimp only
  rw [List.take_append_of_le_length (by rw [le64_length]), List.take_of_length_le (by rw [le64_length])]

theorem qTag_jPadQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (d : Dig) :
    qTag (jPadQ Lq hL20 j d) = le64 (UInt64.ofNat j) :=
  qTag_le64 none j d.toList _

theorem qTag_pairQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (a b : Dig) :
    qTag (pairQ Lq hL20 j a b) = le64 (UInt64.ofNat j) :=
  qTag_le64 none j (a.toList ++ b.toList) _

theorem le64_ofNat_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : le64 (UInt64.ofNat a) = le64 (UInt64.ofNat b)) : a = b := by
  have h1 := congrArg leNat h
  rwa [leNat_le64_ofNat ha, leNat_le64_ofNat hb] at h1

theorem pairQ_qLastDig (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (a b : Dig) :
    qLastDig (pairQ Lq hL20 j a b) = b := by
  have hm : le64 (UInt64.ofNat j) ++ (a.toList ++ b.toList) = (le64 (UInt64.ofNat j) ++ a.toList) ++ b.toList :=
    (List.append_assoc _ _ _).symm
  have hq : pairQ Lq hL20 j a b = (none, ⟨(le64 (UInt64.ofNat j) ++ a.toList) ++ b.toList, by
      rw [← hm]; exact (pairQ Lq hL20 j a b).2.2⟩) :=
    Prod.ext rfl (Subtype.ext hm)
  rw [hq]
  exact qLastDig_append_dig none _ b _

/-- A pair pad determines both digests. -/
theorem pairQ_inj (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (a b a' b' : Dig)
    (h : pairQ Lq hL20 j a b = pairQ Lq hL20 j a' b') : a = a' ∧ b = b' := by
  have hm : le64 (UInt64.ofNat j) ++ (a.toList ++ b.toList) = le64 (UInt64.ofNat j) ++ (a'.toList ++ b'.toList) :=
    congrArg (fun q : QB Lq => q.2.1) h
  have hab := List.append_cancel_left hm
  have hlen : a.toList.length = a'.toList.length := by
    rw [List.Vector.toList_length, List.Vector.toList_length]
  obtain ⟨h1, h2⟩ := List.append_inj hab hlen
  exact ⟨List.Vector.toList_injective h1, List.Vector.toList_injective h2⟩

end Queries

/-! ## 2. The model -/

section Model

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The points read from the values only (point `0` gets a placeholder; it is never visible). -/
def ptsV (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) : QB Lq :=
  if 1 ≤ i.val then
    if i.val < nSplit then jPadQ Lq hL20 i.val (v ⟨i.val - 1, by have := i.isLt; omega⟩)
    else pairQ Lq hL20 i.val (v ⟨i.val - 2, by have := i.isLt; omega⟩) (v ⟨i.val - 1, by have := i.isLt; omega⟩)
  else jPadQ Lq hL20 0 default

/-- **The points of the inadmissible model**: point `0` carries the salt of `inLeaf0`. -/
def ptsI (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig)
    (i : Fin jZKShape.pts) : QB Lq :=
  if i.val = 0 then jPadQ Lq hL20 0 (jLeafSalt c inLeaf0) else ptsV Lq hL20 v i

theorem ptsI_zero (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig)
    (i : Fin jZKShape.pts) (hi : i.val = 0) : ptsI Lq hL20 c v i = jPadQ Lq hL20 0 (jLeafSalt c inLeaf0) := by
  unfold ptsI; rw [ite_eq_left hi]

theorem ptsI_pos (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig)
    (i : Fin jZKShape.pts) (hi : 1 ≤ i.val) : ptsI Lq hL20 c v i = ptsV Lq hL20 v i := by
  unfold ptsI; rw [ite_eq_right (by omega)]

theorem ptsV_single (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts)
    (h1 : 1 ≤ i.val) (hs : i.val < nSplit) :
    ptsV Lq hL20 v i = jPadQ Lq hL20 i.val (v ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  unfold ptsV; rw [ite_eq_left h1, ite_eq_left hs]

theorem ptsV_pair (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts)
    (hs : nSplit ≤ i.val) :
    ptsV Lq hL20 v i = pairQ Lq hL20 i.val (v ⟨i.val - 2, by have := i.isLt; omega⟩)
      (v ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  have h1 : 1 ≤ i.val := by have := two_le_split; omega
  unfold ptsV; rw [ite_eq_left h1, ite_eq_right (by omega)]

/-- The index tag of every point is `le64` of its index. -/
theorem qTag_ptsI (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig)
    (i : Fin jZKShape.pts) : qTag (ptsI Lq hL20 c v i) = le64 (UInt64.ofNat i.val) := by
  by_cases h0 : i.val = 0
  · rw [ptsI_zero Lq hL20 c v i h0, qTag_jPadQ, h0]
  · rw [ptsI_pos Lq hL20 c v i (by omega)]
    by_cases hs : i.val < nSplit
    · rw [ptsV_single Lq hL20 v i (by omega) hs, qTag_jPadQ]
    · rw [ptsV_pair Lq hL20 v i (by omega), qTag_pairQ]

/-- Two different points never coincide. -/
theorem ptsI_ne (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c c' : JFullSaltedCoins rJ tJ rB tB) (v v' : Fin jZKShape.pts → Dig)
    (i' i : Fin jZKShape.pts) (hne : i'.val ≠ i.val) : ptsI Lq hL20 c v i' ≠ ptsI Lq hL20 c' v' i := by
  intro h
  have ht := congrArg qTag h
  rw [qTag_ptsI, qTag_ptsI] at ht
  exact hne (le64_ofNat_inj (lt_trans i'.isLt pts_lt_2_64) (lt_trans i.isLt pts_lt_2_64) ht)

theorem ptsI_causal (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) :
    Causal (ptsI (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 c) := by
  intro v v' i hvv
  by_cases h0 : i.val = 0
  · rw [ptsI_zero Lq hL20 c v i h0, ptsI_zero Lq hL20 c v' i h0]
  rw [ptsI_pos Lq hL20 c v i (by omega), ptsI_pos Lq hL20 c v' i (by omega)]
  have hlt : ∀ m (hm : m < i.val), v ⟨m, by have := i.isLt; omega⟩ = v' ⟨m, by have := i.isLt; omega⟩ :=
    fun m hm => hvv _ hm
  by_cases hs : i.val < nSplit
  · rw [ptsV_single Lq hL20 v i (by omega) hs, ptsV_single Lq hL20 v' i (by omega) hs, hlt (i.val - 1) (by omega)]
  · rw [ptsV_pair Lq hL20 v i (by omega), ptsV_pair Lq hL20 v' i (by omega), hlt (i.val - 1) (by omega),
      hlt (i.val - 2) (by omega)]

/-- **The static-visibility inadmissible model**: constant output `oI`, no oracle dependency, point `0` hidden,
every other point visible. -/
def inadmFM {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) :
    FSModelD (QB Lq) Dig X (JFullSaltedCoins rJ tJ rB tB) Out where
  k := jZKShape.pts
  dep _ _ _ := ∅
  pts _ c _ v i := ptsI Lq hL20 c v i
  out _ _ _ := oI
  vis _ i := 1 ≤ i.val
  vp _ _ v i := ptsV Lq hL20 v i
  causal _ c _ := ptsI_causal Lq hL20 c
  dep_sep _ _ _ _ _ := rfl
  sep _ _ _ _ _ _ := rfl
  vis_pts _ c _ v i h := ptsI_pos Lq hL20 c v i h

theorem inadmFM_k {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) :
    (inadmFM (X := X) (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI).k = jZKShape.pts := rfl

/-- The honest prover of the inadmissible model publishes `oI`. -/
theorem inadmFM_prove {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) (H : QB Lq → Dig) (x : X)
    (c : JFullSaltedCoins rJ tJ rB tB) : (inadmFM Lq hL20 oI).prove H x c = oI := rfl

theorem inadmFM_out {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) (x : X)
    (c : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig) :
    (inadmFM Lq hL20 oI).out x c v = oI := rfl

end Model

/-! ## 3. The joint exposure specification -/

section Spec

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem pts1 : 1 < jZKShape.pts := by
  have := two_le_split; have := pts_eq_split; omega

/-- The fallback pair lens on `(v 0, v 1)`. -/
private def f0 : Fin jZKShape.pts := ⟨0, by have := pts1; omega⟩
private def f1 : Fin jZKShape.pts := ⟨1, pts1⟩
private theorem f01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this

private theorem upd_at (v : Fin jZKShape.pts → Dig) (m : Fin jZKShape.pts) (e : Dig) (n : ℕ)
    (h : n < jZKShape.pts) (hn : n = m.val) : Function.update v m e ⟨n, h⟩ = e := by
  have : (⟨n, h⟩ : Fin jZKShape.pts) = m := Fin.ext hn
  rw [this, Function.update_self]

private theorem upd_ne (v : Fin jZKShape.pts → Dig) (m : Fin jZKShape.pts) (e : Dig) (n : ℕ)
    (h : n < jZKShape.pts) (hn : n ≠ m.val) : Function.update v m e ⟨n, h⟩ = v ⟨n, h⟩ :=
  Function.update_of_ne (fun he => hn (congrArg Fin.val he)) e v

/-- Single-coordinate selector: the salt of `inLeaf0` at point `0`, the value `v (i - 1)` elsewhere. -/
def selI (i : Fin jZKShape.pts) :
    B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) Dig :=
  if i.val = 0 then jJointSaltLens jZKShape.pts inLeaf0
  else jJointVCoordLens ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Pair selector: `(v (i - 2), v (i - 1))` on the pair pads, `(v 0, v 1)` elsewhere. -/
def sel₂I (i : Fin jZKShape.pts) :
    B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) (Dig × Dig) :=
  if h : nSplit ≤ i.val then
    jJointVPairLens ⟨i.val - 2, by have := i.isLt; omega⟩ ⟨i.val - 1, by have := i.isLt; omega⟩
      (fun he => by have := congrArg Fin.val he; dsimp only at this; have := two_le_split; omega)
  else jJointVPairLens f0 f1 f01

/-- The salt lens of `inLeaf0` exposes point `0` (as a pad query `jPadQ 0`). -/
theorem salt0_exposes (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (c : JFullSaltedCoins rJ tJ rB tB) (e₁ e₂ : Dig)
    (h : jPadQ Lq hL20 0 (jLeafSalt (jCoinsSetLeaf c inLeaf0 e₁) inLeaf0) =
      jPadQ Lq hL20 0 (jLeafSalt (jCoinsSetLeaf c inLeaf0 e₂) inLeaf0)) : e₁ = e₂ := by
  have hq := congrArg qLastDig h
  rw [jPadQ_qLastDig, jPadQ_qLastDig] at hq
  have g1 : jLeafSalt (jCoinsSetLeaf c inLeaf0 e₁) inLeaf0 = e₁ :=
    (jSaltLens (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) inLeaf0).get_set c e₁
  have g2 : jLeafSalt (jCoinsSetLeaf c inLeaf0 e₂) inLeaf0 = e₂ :=
    (jSaltLens (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) inLeaf0).get_set c e₂
  exact g1.symm.trans (hq.trans g2)

/-- **Every point is exposed by its single selector.** -/
theorem selI_exposes (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (i : Fin jZKShape.pts) :
    Exposes (fun _ : JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig) => selI i)
      (fun ω => ptsI Lq hL20 ω.1 ω.2 i) := by
  intro ω e₁ e₂ heq
  dsimp only at heq
  by_cases h0 : i.val = 0
  · have hs : selI (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) i = jJointSaltLens jZKShape.pts inLeaf0 := by
      unfold selI; rw [ite_eq_left h0]
    rw [hs] at heq
    change ptsI Lq hL20 (jCoinsSetLeaf ω.1 inLeaf0 e₁) ω.2 i = ptsI Lq hL20 (jCoinsSetLeaf ω.1 inLeaf0 e₂) ω.2 i at heq
    rw [ptsI_zero _ _ _ _ i h0, ptsI_zero _ _ _ _ i h0] at heq
    exact salt0_exposes Lq hL20 ω.1 e₁ e₂ heq
  · have hm : i.val - 1 < jZKShape.pts := by have := i.isLt; omega
    have hs : selI (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) i = jJointVCoordLens ⟨i.val - 1, hm⟩ := by
      unfold selI; rw [ite_eq_right h0]
    rw [hs] at heq
    change ptsI Lq hL20 ω.1 (Function.update ω.2 ⟨i.val - 1, hm⟩ e₁) i =
      ptsI Lq hL20 ω.1 (Function.update ω.2 ⟨i.val - 1, hm⟩ e₂) i at heq
    rw [ptsI_pos _ _ _ _ i (by omega), ptsI_pos _ _ _ _ i (by omega)] at heq
    by_cases hsp : i.val < nSplit
    · rw [ptsV_single _ _ _ i (by omega) hsp, ptsV_single _ _ _ i (by omega) hsp] at heq
      have hq := congrArg qLastDig heq
      rwa [jPadQ_qLastDig, jPadQ_qLastDig, upd_at _ _ _ _ _ rfl, upd_at _ _ _ _ _ rfl] at hq
    · rw [ptsV_pair _ _ _ i (by omega), ptsV_pair _ _ _ i (by omega)] at heq
      have hq := congrArg qLastDig heq
      rwa [pairQ_qLastDig, pairQ_qLastDig, upd_at _ _ _ _ _ rfl, upd_at _ _ _ _ _ rfl] at hq

/-- **Every pair pad is exposed by its pair selector.** -/
theorem sel₂I_exposes (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (i : Fin jZKShape.pts) (hd : nSplit ≤ i.val)
    (ω : JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) (e e' : Dig × Dig)
    (heq : ptsI Lq hL20 ((sel₂I i).set ω e).1 ((sel₂I i).set ω e).2 i =
      ptsI Lq hL20 ((sel₂I i).set ω e').1 ((sel₂I i).set ω e').2 i) : e = e' := by
  have h2 : 2 ≤ i.val := by have := two_le_split; omega
  have ha : i.val - 2 < jZKShape.pts := by have := i.isLt; omega
  have hb : i.val - 1 < jZKShape.pts := by have := i.isLt; omega
  have hab : (⟨i.val - 2, ha⟩ : Fin jZKShape.pts) ≠ ⟨i.val - 1, hb⟩ :=
    fun he => by have := congrArg Fin.val he; dsimp only at this; omega
  have hs : sel₂I (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) i = jJointVPairLens ⟨i.val - 2, ha⟩ ⟨i.val - 1, hb⟩ hab := by
    unfold sel₂I; rw [dite_eq_left hd]
  rw [hs] at heq
  change ptsI Lq hL20 ω.1 (Function.update (Function.update ω.2 ⟨i.val - 2, ha⟩ e.1) ⟨i.val - 1, hb⟩ e.2) i =
    ptsI Lq hL20 ω.1 (Function.update (Function.update ω.2 ⟨i.val - 2, ha⟩ e'.1) ⟨i.val - 1, hb⟩ e'.2) i at heq
  rw [ptsI_pos _ _ _ _ i (by omega), ptsI_pos _ _ _ _ i (by omega), ptsV_pair _ _ _ i hd,
    ptsV_pair _ _ _ i hd] at heq
  obtain ⟨h1, h2'⟩ := pairQ_inj Lq hL20 _ _ _ _ _ heq
  rw [upd_at _ _ _ _ _ rfl, upd_at _ _ _ _ _ rfl] at h2'
  have hn : i.val - 2 ≠ (⟨i.val - 1, hb⟩ : Fin jZKShape.pts).val := by dsimp only; omega
  rw [upd_ne (Function.update ω.2 ⟨i.val - 2, ha⟩ e.1) ⟨i.val - 1, hb⟩ e.2 (i.val - 2) ha hn,
    upd_ne (Function.update ω.2 ⟨i.val - 2, ha⟩ e'.1) ⟨i.val - 1, hb⟩ e'.2 (i.val - 2) ha hn,
    upd_at ω.2 ⟨i.val - 2, ha⟩ e.1 (i.val - 2) ha rfl, upd_at ω.2 ⟨i.val - 2, ha⟩ e'.1 (i.val - 2) ha rfl] at h1
  exact Prod.ext h1 h2'

/-- At most `nSplit` points lie below `nSplit`. -/
theorem card_low (s : Finset (Fin jZKShape.pts)) (hs : ∀ i ∈ s, i.val < nSplit) : s.card ≤ nSplit := by
  refine (card_le_card_of_injOn (fun i : Fin jZKShape.pts => i.val) (t := range nSplit) ?_ ?_).trans
    (card_range nSplit).le
  · intro i hi; exact mem_coe.mpr (mem_range.mpr (hs i (mem_coe.mp hi)))
  · intro a _ b _ h; exact Fin.ext h

/-- At most `nodes` points lie at or above `nSplit`. -/
theorem card_high (s : Finset (Fin jZKShape.pts)) (hs : ∀ i ∈ s, nSplit ≤ i.val) : s.card ≤ jZKShape.nodes := by
  have h3 := pts_eq_split
  refine (card_le_card_of_injOn (fun i : Fin jZKShape.pts => i.val - nSplit) (t := range jZKShape.nodes) ?_ ?_).trans
    (card_range _).le
  · intro i hi
    have h1 := hs i (mem_coe.mp hi)
    have h2 := i.isLt
    exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
  · intro a ha b hb h
    have h1 := hs a (mem_coe.mp ha)
    have h2 := hs b (mem_coe.mp hb)
    dsimp only at h
    exact Fin.ext (by omega)

/-- At most one point lies below `1`. -/
theorem card_zero (s : Finset (Fin jZKShape.pts)) (hs : ∀ i ∈ s, ¬ 1 ≤ i.val) : s.card ≤ 1 := by
  refine (card_le_card_of_injOn (fun _ : Fin jZKShape.pts => (0 : ℕ)) (t := range 1) ?_ ?_).trans
    (card_range 1).le
  · intro i _; exact mem_coe.mpr (mem_range.mpr Nat.one_pos)
  · intro a ha b hb _
    have h1 := hs a (mem_coe.mp ha)
    have h2 := hs b (mem_coe.mp hb)
    exact Fin.ext (by omega)

theorem card_low' (P : Fin jZKShape.pts → Prop) (inst : DecidablePred P) (hP : ∀ i, P i → i.val < nSplit) :
    (@Finset.filter _ P inst univ).card ≤ nSplit :=
  card_low _ fun i hi => hP i (mem_filter.mp hi).2

theorem card_high' (P : Fin jZKShape.pts → Prop) (inst : DecidablePred P) (hP : ∀ i, P i → nSplit ≤ i.val) :
    (@Finset.filter _ P inst univ).card ≤ jZKShape.nodes :=
  card_high _ fun i hi => hP i (mem_filter.mp hi).2

theorem card_zero' (P : Fin jZKShape.pts → Prop) (inst : DecidablePred P) (hP : ∀ i, P i → ¬ 1 ≤ i.val) :
    (@Finset.filter _ P inst univ).card ≤ 1 :=
  card_zero _ fun i hi => hP i (mem_filter.mp hi).2

/-- The hidden point `0` is exposed by the salt of `inLeaf0` at every `v`. -/
theorem hidden_exposes (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (i : Fin jZKShape.pts) (v : Fin jZKShape.pts → Dig)
    (hnv : ¬ 1 ≤ i.val) :
    Exposes (fun _ : JFullSaltedCoins rJ tJ rB tB => jSaltLens inLeaf0) (fun c => ptsI Lq hL20 c v i) := by
  intro c e₁ e₂ heq
  have h0 : i.val = 0 := by omega
  change ptsI Lq hL20 (jCoinsSetLeaf c inLeaf0 e₁) v i = ptsI Lq hL20 (jCoinsSetLeaf c inLeaf0 e₂) v i at heq
  rw [ptsI_zero _ _ _ _ i h0, ptsI_zero _ _ _ _ i h0] at heq
  exact salt0_exposes Lq hL20 c e₁ e₂ heq

/-- **The joint exposure specification of the inadmissible model** at every input and oracle. -/
def inadmSpec {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) (x : X) (H : QB Lq → Dig) :
    B1ExposureSpecJ (inadmFM (X := X) (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI) x H where
  sel i _ := selI i
  sel_line _ _ _ := rfl
  exposes i := selI_exposes Lq hL20 i
  pair i' i hlt _ := Or.inr fun _ => ptsI_ne Lq hL20 _ _ _ _ i' i (Nat.ne_of_lt hlt)
  depF := ∅
  dep_sub _ := Set.empty_subset _
  dbl i _ := nSplit ≤ i.val
  sel₂ i _ := sel₂I i
  sel₂_line _ _ _ := rfl
  exposes₂ i ω hd e e' heq := sel₂I_exposes Lq hL20 i hd ω e e' heq
  dbl_line _ _ _ := Iff.rfl
  dbl_line₂ _ _ _ := Iff.rfl
  nS := nSplit
  nD := jZKShape.nodes
  cntS _ := card_low' _ _ fun _ h => Nat.lt_of_not_le h
  cntD _ := card_high' _ _ fun _ h => h
  accepts _ := True
  hsel _ _ _ := jSaltLens inLeaf0
  hsel_line _ _ _ _ := rfl
  hexposes i v _ hnv := hidden_exposes Lq hL20 i v hnv
  hout _ _ _ _ _ _ := rfl
  nH := 1
  cntH _ _ := card_zero' _ _ fun _ h => h
  refDep := ∅
  oR _ := oI
  pR _ := H
  href _ _ hna := absurd trivial hna
  hsel_ref _ _ _ h := absurd trivial h.choose_spec.1
  hsel₂_ref _ _ _ h := absurd trivial h.choose_spec.1

/-- **`JB1SpecJ` for the inadmissible model** at every input and oracle: `nS = chain + leaves`, `nD = nodes`,
`nH = 1`, `depF = ∅`. -/
def inadmSpecJ {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) (x : X) (H : QB Lq → Dig) :
    JB1SpecJ (inadmFM (X := X) (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI) x H where
  S := inadmSpec Lq hL20 oI x H
  hS := le_rfl
  hD := le_rfl
  hH := by obtain ⟨hl, -⟩ := jZKShape_counts; show 1 ≤ jZKShape.leaves; omega
  hdep := by show 2 * (∅ : Finset (QB Lq)).card ≤ jZKShape.pts; simp

theorem inadmSpecJ_counts {X Out : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (oI : Out) (x : X) (H : QB Lq → Dig) :
    (inadmSpecJ (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI x H).S.nS = jZKShape.chain + jZKShape.leaves ∧
    (inadmSpecJ (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI x H).S.nD = jZKShape.nodes ∧
    (inadmSpecJ (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI x H).S.nH = 1 ∧
    (inadmSpecJ (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) Lq hL20 oI x H).S.depF = ∅ :=
  ⟨rfl, rfl, rfl, rfl⟩

end Spec

/-! ## 4. Non-vacuity -/

section NonVac

private def dA : Dig := List.Vector.replicate 32 0
private def dB : Dig := List.Vector.replicate 32 1

/-- Premise: two different digest pairs; honest: their pair pads differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (Dig × Dig) × (Dig × Dig)
  premises p := p.1 ≠ p.2
  honestAccepts p := pairQ (2 ^ 20) le_rfl 5 p.1.1 p.1.2 ≠ pairQ (2 ^ 20) le_rfl 5 p.2.1 p.2.2

private theorem dA_ne_dB : dA ≠ dB := by
  intro h
  have := congrArg (fun d : Dig => d.toList.headD 7) h
  simp [dA, dB] at this

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨((dA, dA), (dA, dB)), ?_, ?_⟩
  · intro h; exact dA_ne_dB (congrArg Prod.snd h)
  · intro h
    exact dA_ne_dB (pairQ_inj (2 ^ 20) le_rfl 5 _ _ _ _ h).2

/-- Failure control: equal pairs give equal pair pads. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts ((dA, dB), (dA, dB)) := fun h => h rfl

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSInadm
