/-
J8 completeness, the squeeze-freshness premise, part 15 (item 1 of the session-44 brief, block stage `hblk`, piece 5):
**the block tower fork**: the prover's tower (`QLBlock.towerOpenOC`, a fork from `afterMask` whose transcript is
dropped) asks no run-key squeeze at or above the counter at which the verifier's tower step (`QLBlock.towerStepOC`,
from the SAME `afterMask`) ends.

Under the run key `k`, the tower asks only the bind's four absorbs and `|va| + |vh|` field draws on the run transcript
(`TermPos.jcBindBlockOC_eq`), and, in the verifier, the terminal's two absorbs; everything else is under `some K_open`
or the roles' tag keys (`FreshKeyJ`, `FreshKeyPJ`). Here:

* DiscU composition: `discU_bind_ko`, `discU_obind_ko`, `discU_jcOBind_ko`, `discU_jcOGuard`, `discU_shift`,
  **`discU_obindX`** / **`discU_jcOBindX`** (an exact prefix, then upper discipline from its end), `discU_of_repP`;
  DiscX composition: `discX_jcOBind_free`, `discX_jcOBind`;
* the bind: **`discX_jcBindBlockOC`** (exactly `|va| + |vh|` on a bind) and **`discU_jcBindBlockOC`** (below that,
  whatever it returns);
* the verifier: **`discX_towerVerifyOC`**, **`discU_towerVerifyOC`**; the prover: **`discU_produceBlockTowerOC`**
  (below `|claims.a| + |claims.h|`: its own bind and its inner verifier re-run from the SAME outer transcript);
* the stage's wrappers: **`discU_towerOpenOC`** (below `|va| + |vh|`: the opener refuses unless the claims' values are
  `va` and `vh`), **`discX_towerStepOC`** (exactly `|ac| + |hc|` on acceptance), and `openingInput_lenJ` (the opening
  input's value lists have `|csA| + |csH|` entries, the counts the step reads), `splitLast_len`.

The prover's draws therefore equal the verifier's at the same transcript (no FINDING).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `splitLast` of a two-element list keeps one element; failure control: of
the empty list it is `none` (the step refuses a claim list with no LogUp balance).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshKeyPJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshOpenJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshTowerJ

open ZK60 ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_err opSq_append)
open ZK60.Lib.SegmentRun.JHonest.FreshOpenJ (DiscU discU_mono discU_ret discU_bindT discU_bind_ret discU_of_discX)
open ZK60.Lib.SegmentRun.JHonest.FreshKeyJ
open ZK60.Lib.SegmentRun.JHonest.FreshKeyPJ
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ KQ TagK RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (repP_drawFields jcBindBlockOC_eq bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOGuard)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (absTermOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceBlockTowerOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (towerOpenOC towerStepOC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Composition -/

section Gen

variable {L : ℕ} {α β : Type} {k : Option Dig} {G : QB L → Dig}

theorem discU_bind_ko {n d : ℕ} {Q : α → Prop} {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hx : KO G k Q x) (hf : ∀ a, Q a → DiscU k G n d (fun _ => True) (f a)) :
    DiscU k G n d (fun _ => True) (x.bind f) := by
  intro _ hw
  rw [OC.queries_bind, List.length_append] at hw
  exact logBelow_bind (hx.1 _) (hf _ hx.2 trivial (by omega))

theorem discU_obind_ko {n d : ℕ} {P : α → Prop} {x : OC (QB L) Dig (Option α)} {f : α → OC (QB L) Dig (Option β)}
    (hx : KO G k (OQJ P) x) (hf : ∀ a, P a → DiscU k G n d (fun _ => True) (f a)) :
    DiscU k G n d (fun _ => True) (obind x f) := by
  unfold obind
  refine discU_bind_ko hx fun o ho => ?_
  cases o with
  | none => exact discU_ret _
  | some a => exact hf a (ho a rfl)

theorem discU_jcOBind_ko {n d : ℕ} {P : α → Prop} {x : OC (QB L) Dig (Option α)}
    {f : α → OC (QB L) Dig (Option β)} (hx : KO G k (OQJ P) x) (hf : ∀ a, P a → DiscU k G n d (fun _ => True) (f a)) :
    DiscU k G n d (fun _ => True) (jcOBind x f) := by
  unfold jcOBind
  refine discU_bind_ko hx fun o ho => ?_
  cases o with
  | none => exact discU_ret _
  | some a => exact hf a (ho a rfl)

theorem discU_jcOGuard {n d : ℕ} (p : Prop) [Decidable p] {x : OC (QB L) Dig (Option α)}
    (h : p → DiscU k G n d (fun _ => True) x) : DiscU k G n d (fun _ => True) (jcOGuard p x) := by
  unfold jcOGuard
  split_ifs with hp
  · exact h hp
  · exact discU_ret _

/-- An upper discipline from `n` with advance `d` is one from `c = n + d` with advance `0`. -/
theorem discU_shift {n d c : ℕ} {x : OC (QB L) Dig α} (h : DiscU k G n d (fun _ => True) x) (hc : c = n + d) :
    DiscU k G c 0 (fun _ => True) x := fun _ hw => by
  rw [hc, Nat.add_zero]
  exact h trivial (by omega)

/-- **An exact optional prefix, then upper discipline from its end.** -/
theorem discU_obindX {n d1 d2 : ℕ} {c : α → ℕ} {x : OC (QB L) Dig (Option α)} {f : α → OC (QB L) Dig (Option β)}
    (hx : DiscX k G n d1 (oC c) x) (hxu : DiscU k G n d1 (fun _ => True) x)
    (hf : ∀ a, x.run G = some a → c a = n + d1 → DiscU k G (c a) d2 (fun _ => True) (f a)) :
    DiscU k G n (d1 + d2) (fun _ => True) (obind x f) := by
  intro _ hw
  unfold obind at hw ⊢
  rw [OC.queries_bind, List.length_append] at hw
  refine logBelow_bind (logBelow_mono (by omega) (hxu trivial (by omega))) ?_
  revert hw
  cases h : x.run G with
  | none => intro _; exact logBelow_ret _
  | some a =>
    intro hw
    dsimp only at hw ⊢
    obtain ⟨hc, hdl, -⟩ := hx (c a) (by rw [h]; rfl) (by omega)
    have h2 := hf a h hc trivial (by omega)
    rw [hc, Nat.add_assoc] at h2
    exact h2

theorem discU_jcOBindX {n d1 d2 : ℕ} {c : α → ℕ} {x : OC (QB L) Dig (Option α)}
    {f : α → OC (QB L) Dig (Option β)} (hx : DiscX k G n d1 (oC c) x) (hxu : DiscU k G n d1 (fun _ => True) x)
    (hf : ∀ a, x.run G = some a → c a = n + d1 → DiscU k G (c a) d2 (fun _ => True) (f a)) :
    DiscU k G n (d1 + d2) (fun _ => True) (jcOBind x f) :=
  discU_obindX hx hxu hf

/-- **A prefix asking no squeeze under `k`**, then exact discipline. -/
theorem discX_jcOBind_free {n d : ℕ} {P : α → Prop} {cB : Option β → Option ℕ} (hcB : cB none = none)
    {x : OC (QB L) Dig (Option α)} {f : α → OC (QB L) Dig (Option β)} (hx : KO G k (OQJ P) x)
    (hf : ∀ a, P a → DiscX k G n d cB (f a)) : DiscX k G n d cB (jcOBind x f) := by
  unfold jcOBind
  refine discX_bind_free hx.1 ?_
  have h2 := hx.2
  revert h2
  cases x.run G with
  | none => intro _; exact discX_err _ hcB
  | some a => intro h2; exact hf a (h2 a rfl)

/-- **An exact optional prefix, then exact discipline from its end.** -/
theorem discX_jcOBind {n d1 d2 : ℕ} {c : α → ℕ} {cB : Option β → Option ℕ} (hcB : cB none = none)
    {x : OC (QB L) Dig (Option α)} {f : α → OC (QB L) Dig (Option β)} (hx : DiscX k G n d1 (oC c) x)
    (hf : ∀ a, x.run G = some a → DiscX k G (c a) d2 cB (f a)) : DiscX k G n (d1 + d2) cB (jcOBind x f) := by
  unfold jcOBind
  refine discX_bind hx fun m' hm' => ?_
  revert hm'
  cases h : x.run G with
  | none =>
    intro hm'
    change cB none = some m' at hm'
    rw [hcB] at hm'
    cases hm'
  | some a => intro _; exact ⟨c a, rfl, hf a h⟩

end Gen

/-! ## 2. The bind on the run transcript -/

theorem opSq_replicate : ∀ n : ℕ, opSq (List.replicate n Op.squeeze) = n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    simp only [opSq]
    rw [opSq_replicate n]

theorem oC_some_ok {α : Type} {o : Option (α × Tr)} {d : Tr} {m : ℕ}
    (h : oC (fun r : α × Tr => r.2.counter.toNat) o = some m) :
    o.isSome = true ∧ m = ((o.map Prod.snd).getD d).counter.toNat := by
  cases o with
  | none => cases h
  | some r => exact ⟨rfl, (Option.some.inj h).symm⟩


section Bind

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **A replay advances at most its squeezes**, whatever it returns. -/
theorem discU_of_repP {α : Type} {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (h : RepP G x t ops ok out) : DiscU k G t.counter.toNat (opSq ops) (fun _ => True) x := by
  intro _ hw
  obtain ⟨j, hj⟩ := h.pfx
  have hq := queries_eq_of_log G hj
  rw [hq] at hw
  have hle := opSq_le_length G h47 t (ops.take j)
  have hta : opSq ops = opSq (ops.take j) + opSq (ops.drop j) := by
    rw [← opSq_append, List.take_append_drop]
  exact logBelow_of_queries_eq G k hq (logBelow_mono (by omega) (logBelow_jOpsOC G k t _ (by omega)))

/-- The terminal's two absorbs advance nothing. -/
theorem discX_absTermOC (parent terminal : Tr) :
    DiscX k G parent.counter.toNat 0 (fun t : Tr => some t.counter.toNat) (absTermOC parent terminal) := by
  unfold absTermOC
  have h := discX_jOpsOC G k h47 parent [Op.absorb (ascii "b6b-checked-tower-terminal") terminal.state.toList,
    Op.absorb (ascii "b6b-checked-tower-draws") (le64 terminal.counter)]
  exact h

variable {k}

/-- **The bind advances exactly its draws** on the run transcript. -/
theorem discX_jcBindBlockOC (kO : Dig) (hk : some kO ≠ k) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (z : Bool) : DiscX k G outer.counter.toNat (va.length + vh.length)
      (oC fun r : Tr × Dig × List Fp2 => r.1.counter.toNat) (jcBindBlockOC kO outer aRoot hRoot va vh z) := by
  rcases hkey : outer.key with _ | key
  · unfold jcBindBlockOC
    rw [hkey]
    exact discX_err _ rfl
  rw [jcBindBlockOC_eq kO outer key hkey]
  refine discX_d_eq (Nat.zero_add _) (discX_bindT (d1 := 0)
    (discX_jOpsOC G k h47 outer (bindOps aRoot hRoot va vh)) ?_)
  refine discX_d_eq (Nat.add_zero _) (discX_bind (d2 := 0)
    (discX_d_eq (opSq_replicate _) (discX_of_repP G k h47 (repP_drawFields G _ _ z) _
      fun m hm => oC_some_ok hm)) fun m' hm' => ?_)
  split at hm'
  · cases hm'
  · next ws t heq =>
    rw [heq]
    refine ⟨t.counter.toNat, rfl, ?_⟩
    exact discX_bind_free (ko_jcNewOC hk _).1 (discX_bind_free (ko_jOpsOC hk (ko_jcNewOC hk _).2 _).1
      (discX_ret _ fun _ hm => (Option.some.inj hm).symm))

/-- **The bind's log is below its draws**, whatever it returns. -/
theorem discU_jcBindBlockOC (kO : Dig) (hk : some kO ≠ k) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (z : Bool) : DiscU k G outer.counter.toNat (va.length + vh.length) (fun _ => True)
      (jcBindBlockOC kO outer aRoot hRoot va vh z) := by
  rcases hkey : outer.key with _ | key
  · unfold jcBindBlockOC
    rw [hkey]
    exact discU_ret _
  rw [jcBindBlockOC_eq kO outer key hkey]
  refine discU_mono (le_of_eq (Nat.zero_add _)) (discU_bindT (d1 := 0)
    (discX_jOpsOC G k h47 outer (bindOps aRoot hRoot va vh)) ?_)
  intro _ hw
  rw [OC.queries_bind, List.length_append] at hw
  refine logBelow_bind (discU_mono (le_of_eq (opSq_replicate _)) (discU_of_repP G k h47
    (repP_drawFields G _ _ z)) trivial (by omega)) ?_
  split
  · exact logBelow_ret _
  · exact logBelow_bind ((ko_jcNewOC hk _).1 _) (logBelow_bind ((ko_jOpsOC hk (ko_jcNewOC hk _).2 _).1 _)
      (logBelow_ret _))

end Bind

/-! ## 3. The tower verifier and the tower prover -/

section Tower

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
  (G : QB L → Dig) {k : Option Dig} (h47 : 47 ≤ L) (tags : Role → MTag) (hR : ∀ k', RoleK tags k' → k' ≠ k)
include hlo h47 hR

/-- **The tower verifier advances exactly the bind's draws** (its terminal absorbs advance nothing). -/
theorem discX_towerVerifyOC (Gf : FirstGeo) (C : BlockCfg) (hk : some C.kOpen ≠ k) (src : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    DiscX k G outer.counter.toNat (va.length + vh.length) (oC fun t : Tr => t.counter.toNat)
      (towerVerifyOC lo tags Gf C src outer aRoot hRoot va vh bytes) := by
  unfold towerVerifyOC
  refine discX_jcOBind_free rfl (ko_mono (fun _ _ _ _ => trivial) (ko_decTowerOC lo hlo tags hR _ _ _ _ _))
    (P := fun _ => True) fun d _ => ?_
  refine discX_d_eq (Nat.add_zero _) (discX_jcOBind (c := fun r : Tr × Dig × List Fp2 => r.1.counter.toNat) rfl
    (discX_jcBindBlockOC G h47 C.kOpen hk outer aRoot hRoot va vh C.allowZero) fun r _ => ?_)
  refine discX_bind_free (ko_jcContextOC C.kOpen hk _ _).1 ?_
  refine discX_jcOBind_free rfl (ko_firstBlockReplayOC lo hlo tags hR Gf C.kOpen hk _ _ _ _ _ _ _ _)
    fun b2 hb2 => ?_
  refine discX_jcOBind_free rfl (ko_laterChainOC lo hlo tags hR hk _ _ _ _ _ hb2) fun terminal _ => ?_
  exact discX_bindT (d1 := 0) (d2 := 0) (discX_absTermOC G k h47 r.1 terminal)
    (discX_ret _ fun _ hm => (Option.some.inj hm).symm)

/-- **The tower verifier's log is below the bind's draws**, whatever it returns. -/
theorem discU_towerVerifyOC (Gf : FirstGeo) (C : BlockCfg) (hk : some C.kOpen ≠ k) (src : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    DiscU k G outer.counter.toNat (va.length + vh.length) (fun _ => True)
      (towerVerifyOC lo tags Gf C src outer aRoot hRoot va vh bytes) := by
  unfold towerVerifyOC
  refine discU_jcOBind_ko (P := fun _ => True)
    (ko_mono (fun _ _ _ _ => trivial) (ko_decTowerOC lo hlo tags hR _ _ _ _ _)) fun d _ => ?_
  refine discU_mono (le_of_eq (Nat.add_zero _)) (discU_jcOBindX (c := fun r : Tr × Dig × List Fp2 => r.1.counter.toNat)
    (discX_jcBindBlockOC G h47 C.kOpen hk outer aRoot hRoot va vh C.allowZero)
    (discU_jcBindBlockOC G h47 C.kOpen hk outer aRoot hRoot va vh C.allowZero) fun r _ _ => ?_)
  refine discU_bind_ko (ko_jcContextOC C.kOpen hk _ _) fun cx _ => ?_
  refine discU_jcOBind_ko (ko_firstBlockReplayOC lo hlo tags hR Gf C.kOpen hk _ _ _ _ _ _ _ _) fun b2 hb2 => ?_
  refine discU_jcOBind_ko (ko_laterChainOC lo hlo tags hR hk _ _ _ _ _ hb2) fun terminal _ => ?_
  exact discU_bind_ret _ (discU_of_discX (ctr := fun t : Tr => some t.counter.toNat)
    (discX_absTermOC G k h47 r.1 terminal) fun _ => ⟨_, rfl⟩)

omit hlo

/-- **The block tower prover's log is below its claims' count of run-key draws** from the outer transcript: its own
bind and its inner verifier re-run from the SAME outer transcript draw the same; the rest asks under `some K_open` and
the tag keys. -/
theorem discU_produceBlockTowerOC (Gf : FirstGeo) (C : BlockCfg) (hk : some C.kOpen ≠ k) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) :
    DiscU k G outer.counter.toNat (claims.a.length + claims.h.length) (fun _ => True)
      (produceBlockTowerOC (lrV2OC (L := L)) tags Gf C a h claims outer coins) := by
  have hX := discX_jcBindBlockOC G h47 C.kOpen hk outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
    (claims.h.map Prod.snd) C.allowZero
  have hU := discU_jcBindBlockOC G h47 C.kOpen hk outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
    (claims.h.map Prod.snd) C.allowZero
  have hV := discU_towerVerifyOC (lrV2OC (L := L)) hloV2 G h47 tags hR Gf C hk claims outer a.oracle.root
    h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)
  rw [List.length_map, List.length_map] at hX hU hV
  unfold produceBlockTowerOC
  split_ifs
  · refine discU_obind_ko (P := fun _ => True) (ko_ret _ fun _ _ => trivial) fun source _ => ?_
    refine discU_mono (le_of_eq (Nat.add_zero _)) (discU_obindX hX hU fun r _ hc => ?_)
    refine discU_bind_ko (ko_jcContextOC C.kOpen hk _ _) fun anchor _ => ?_
    refine discU_obind_ko (P := fun _ => True) (ko_ret _ fun _ _ => trivial) fun tt _ => ?_
    refine discU_obind_ko (P := fun _ => True) (ko_ret _ fun _ _ => trivial) fun coeff _ => ?_
    refine discU_obind_ko (ko_proveMaskedFoldOC hk _ _ _ _ _ _ fun sum => ko_blockStartOC C.kOpen hk _ _ _ _ _ _ sum)
      fun fs hfs => ?_
    refine discU_obind_ko (P := fun _ => True) (ko_ret _ fun _ _ => trivial) fun w2data _ => ?_
    refine discU_obind_ko (P := fun _ => True) (ko_mono (fun _ _ _ _ => trivial) (ko_commitSourceOC tags hR _ _ _))
      fun w2 _ => ?_
    refine discU_bind_ko (ko_jcAbOC hk hfs _ _) fun t ht => ?_
    refine discU_obind_ko (ko_jcChIdxOC hk ht _ _) fun pr _ => ?_
    refine discU_obind_ko (P := fun _ => True) (ko_ret _ fun _ _ => trivial) fun cols _ => ?_
    refine discU_obind_ko (ko_firstBlockReplayOC (lrV2OC (L := L)) hloV2 tags hR Gf C.kOpen hk _ _ _ _ _ _ _ _)
      fun b2 hb2 => ?_
    refine discU_obind_ko (ko_proveSuffixOC tags hR hk _ _ _ _ _ hb2) fun sfx _ => ?_
    refine discU_obind_ko (ko_firstEncodeOC (lrV2OC (L := L)) hloV2 tags hR _ _ _ _) fun b _ => ?_
    split_ifs
    · intro _ hw
      unfold obind at hw ⊢
      rw [OC.queries_bind, List.length_append] at hw
      refine logBelow_bind (discU_shift (hV _) hc trivial (by omega)) ?_
      split
      · exact logBelow_ret _
      · exact logBelow_ret _
    · exact discU_ret _
  · exact discU_ret _
  · exact discU_ret _

end Tower

/-! ## 4. The stage's tower opener and tower step -/

theorem splitLast_len {α : Type} {l hs : List α} {b : α} (h : ZK60.J.Blk.splitLast l = some (hs, b)) :
    hs.length + 1 = l.length := by
  unfold ZK60.J.Blk.splitLast at h
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.length_dropLast]
  have hne : l ≠ [] := fun h0 => by subst h0; simp at hx
  have := List.length_pos_of_ne_nil hne
  omega

/-- **The opening input's value lists have `|csA| + |csH|` entries.** -/
theorem openingInput_lenJ {SrcC : Type} (eval : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (csA csH : List Block.ZClaim) (sv : SrcC × List Fp2 × List Fp2) (h : openingInput eval csA csH = .ok sv) :
    sv.2.1.length + sv.2.2.length = csA.length + csH.length := by
  unfold openingInput at h
  rcases hs : ZK60.J.Blk.splitLast csH with _ | ⟨hs', bal⟩
  · rw [hs] at h
    cases h
  · rw [hs] at h
    have hl := splitLast_len hs
    simp only [bind, Except.bind] at h
    split_ifs at h
    rcases he : eval csA hs' bal with _ | src
    · rw [he] at h
      cases h
    · rw [he] at h
      obtain rfl := (Except.ok.inj h).symm
      simp only [List.length_map, List.length_append, List.length_singleton]
      omega

section Stage

variable {L : ℕ} (G : QB L → Dig) {k : Option Dig} (h47 : 47 ≤ L) (C : NativeConfig)
  (hR : ∀ k', RoleK C.towerTags k' → k' ≠ k) (hk : some C.blockKey ≠ k)
include h47 hR hk

/-- **The tower opener's log is below `|va| + |vh|`** from its transcript. -/
theorem discU_towerOpenOC (ms : NativeBlockSample) (ca ch : Option Committed) (ar hr : Dig) (claims : BlockSrc)
    (va vh : List Fp2) (t : Tr) : DiscU k G t.counter.toNat (va.length + vh.length) (fun _ => True)
      (towerOpenOC (lrV2OC (L := L)) C ms ca ch ar hr claims va vh t) := by
  unfold towerOpenOC
  split
  · split_ifs with h1 h2
    · exact discU_ret _
    · exact discU_ret _
    · obtain ⟨h3, h4⟩ := not_or.mp h2
      have ha : va.length = claims.a.length := by rw [← not_not.mp h3, List.length_map]
      have hh : vh.length = claims.h.length := by rw [← not_not.mp h4, List.length_map]
      rw [ha, hh]
      exact discU_bind_ret _ (discU_produceBlockTowerOC G h47 C.towerTags hR _ _ hk _ _ _ t _)
  · exact discU_ret _

/-- **The tower step advances exactly `|ac| + |hc|`** on acceptance. -/
theorem discX_towerStepOC (ar hr : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr) :
    DiscX k G t.counter.toNat (ac.length + hc.length) (oC fun t' : Tr => t'.counter.toNat)
      (towerStepOC (lrV2OC (L := L)) C ar hr ac hc bytes t) := by
  unfold towerStepOC
  split
  · exact discX_err _ rfl
  · next hs bal heq =>
    split_ifs
    · split
      · exact discX_err _ rfl
      · refine discX_d_eq ?_ (discX_towerVerifyOC (lrV2OC (L := L)) hloV2 G h47 C.towerTags hR _ _ hk _ t ar hr
          (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes)
        have := splitLast_len heq
        simp only [List.length_map, List.length_append, List.length_singleton]
        omega
    · exact discX_err _ rfl

end Stage

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a claim-value list; premise: it has two entries; conclusion: `splitLast` keeps one entry
before the last; failure control: the empty list has no last entry. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises l := l = [1, 2]
  honestAccepts l := ZK60.J.Blk.splitLast l = some ([1], 2) ∧ ZK60.J.Blk.splitLast ([] : List ℕ) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨([1, 2] : List ℕ), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.FreshTowerJ
