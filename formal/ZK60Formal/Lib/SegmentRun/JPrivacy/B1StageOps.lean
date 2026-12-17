/-
Route (b1), D110: shared stage-level fixed-schedule `PProg` combinators for Profile J v2:
1. `withAns`: threads `.pt` answers `ans : ℕ → Dig` (never `.dep` answers or query inputs) with
   identical `PtLen`, `DepInD`, `ptAt`, and `SliceSpecJ`;
2. `commitTableFixedProg` / `commitTableSliceSpecJ`: D109 salted Merkle tree `PProg` over any `Table`
   (including `mTab`) parameterized by opaque `tid : JTreeId`, with exact `rootOfR lrV2` / `pathOfR lrV2`
   and `merkleLevelsToArrays` agreement;
3. `SliceSpecJ` lifts of `HonestShieldZKFixedOps` (`slotProveSliceSpecJ`, `zkBMaskSliceSpecJ`,
   `openingAuditSliceSpecJ`) plus `lrV2` `_runR` theorems (`zkBMaskFixedProg_runR`,
   `openingAuditFixedProg_runR`, `openingAuditFixedProg_runR_ep`);
4. `ownedSlotsFixedProg`: shared fixed-schedule `OwnedSchedule.proveLoop` combinator for IN-C (`4` slots),
   interior blocks (`23` slots), and OUT-C (`8` slots), with `_run` and `SliceSpecJ`;
5. `openMAHFixedProg`: shared fixed-schedule `M + A + H` opening phase for IN-C and OUT-C, with `_run`
   and `SliceSpecJ`;
6. Pure zero-query frame encoders (`packMaskPure`, `encodeBlockJPure`, `groupPackPure`, `writeGroupsPure`,
   `encodeInJPure`, `packOutPure`, `encodeJOutPure`) agreeing with `LeafRuleRun` / `LeafRuleProver` on `.ok`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Emit
import ZK60Formal.HonestShieldZKFixedSegs

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageOps

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.HonestClassify (SlotData WProver scProve slotProve slotSP slotC slotT2 slotT4 slotRho slotN)
open ZK60.HonestOpen (Table MTable mTab mCol mCol_length ofOCol ofMO ofOZ pGroups combVec
  pVecs pProx pIdx mQw mPw mIdx qPoly pPoly polyWords)
open ZK60.Circuit (GF)
open ZK60.J
open ZK60.J.Blk (JFrame jLimit jValidates)
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (ownSlotData checkSelected OwnedRun proveOwnedSlot sourcePlane)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance proveLoop)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound)
open ZK60.Lib.SegmentRun.JHonest.OutWire (encodeInstalledJOut jOutWireGeomOk jOutWirePrefix jOutWireLimit
  jOutColumnsLimit)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open private packCandidate nativeTake rdRecord from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private orRefuse from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (leafAtR rootOfR pathOfR pcsProveR bOpenR maskProveR bMaskR
  packR packOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupPackR writeGroupsR encodeInstalledJInR packMaskR
  encodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStRouteX jStRoute_eqX jStTail)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre eiPost ebPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre ejPre ejPost)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)

/-! ## 1. Answer-Recording Wrapper (`withAns`) -/

section WithAns

private theorem run_ret {Q D α : Type} (G : Q → D) (a : α) : (PProg.ret a).run G = a := rfl

variable {Q D α : Type}

/-- Record `.pt` answers into `ans : ℕ → D` without recording `.dep` answers or query inputs,
leaving `PtLen`, `DepInD`, `ptAt`, and `SliceSpecJ` 100% invariant. -/
def withAns : PProg Q D α → ℕ → (ℕ → D) → PProg Q D (α × (ℕ → D))
  | .ret a, _, ans => .ret (a, ans)
  | .dep q k, n, ans => .dep q fun d => withAns (k d) n ans
  | .pt q k, n, ans => .pt q fun d => withAns (k d) (n + 1) (Function.update ans n d)

theorem withAns_ptLen : ∀ (p : PProg Q D α) (len n : ℕ) (ans : ℕ → D),
    p.PtLen len → (withAns p n ans).PtLen len
  | .ret _, _, _, _, h => h
  | .dep _ k, len, n, ans, h => fun d => withAns_ptLen (k d) len n ans (h d)
  | .pt _ k, _, n, _, ⟨m, hm, hk⟩ => ⟨m, hm, fun d => withAns_ptLen (k d) m (n + 1) _ (hk d)⟩

theorem withAns_depInD {S : (Q → D) → Set Q} {H : Q → D} :
    ∀ (p : PProg Q D α) (n : ℕ) (ans : ℕ → D),
      DepInD S H p → DepInD S H (withAns p n ans)
  | .ret _, _, _, _ => trivial
  | .dep _ k, n, ans, ⟨hq, hk⟩ => ⟨hq, withAns_depInD (k (H _)) n ans hk⟩
  | .pt _ k, n, _, hk => fun d => withAns_depInD (k d) (n + 1) _ (hk d)

theorem withAns_ptAt (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (n base j : ℕ) (ans : ℕ → D),
      (withAns p n ans).ptAt H v base j = p.ptAt H v base j
  | .ret _, _, _, _, _ => rfl
  | .dep _ k, n, base, j, ans => withAns_ptAt H v (k (H _)) n base j ans
  | .pt q k, n, base, j, ans => by
    unfold withAns PProg.ptAt
    by_cases hj : j = base
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact withAns_ptAt H v (k (v base)) (n + 1) (base + 1) j _

theorem withAns_res_fst (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (n base : ℕ) (ans : ℕ → D),
      ((withAns p n ans).res H v base).1 = p.res H v base
  | .ret _, _, _, _ => rfl
  | .dep _ k, n, base, ans => withAns_res_fst H v (k (H _)) n base ans
  | .pt _ k, n, base, _ => withAns_res_fst H v (k (v base)) (n + 1) (base + 1) _

theorem withAns_res_snd (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (len base : ℕ) (ans : ℕ → D),
      p.PtLen len →
      (∀ j, j < len → ((withAns p base ans).res H v base).2 (base + j) = v (base + j)) ∧
      (∀ j, j < base → ((withAns p base ans).res H v base).2 j = ans j) ∧
      (∀ j, base + len ≤ j → ((withAns p base ans).res H v base).2 j = ans j)
  | .ret _, _, base, ans, h => by
    subst h
    exact ⟨fun _ hj => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  | .dep _ k, len, base, ans, h => withAns_res_snd H v (k (H _)) len base ans (h (H _))
  | .pt _ k, _, base, ans, ⟨m, hm, hk⟩ => by
    subst hm
    have ih := withAns_res_snd H v (k (v base)) m (base + 1) (Function.update ans base (v base)) (hk (v base))
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · cases j with
      | zero =>
        rw [Nat.add_zero]
        have h1 := ih.2.1 base (by omega)
        rw [Function.update_self] at h1
        exact h1
      | succ j' =>
        have h1 := ih.1 j' (by omega)
        rw [show base + (j' + 1) = base + 1 + j' by omega]
        exact h1
    · have h1 := ih.2.1 j (by omega)
      rw [Function.update_of_ne (by omega)] at h1
      exact h1
    · have h1 := ih.2.2 j (by omega)
      rw [Function.update_of_ne (by omega)] at h1
      exact h1

theorem withAns_run_fst (G : Q → D) :
    ∀ (p : PProg Q D α) (n : ℕ) (ans : ℕ → D), ((withAns p n ans).run G).1 = p.run G
  | .ret _, _, _ => rfl
  | .dep _ k, n, ans => withAns_run_fst G (k (G _)) n ans
  | .pt _ k, n, _ => withAns_run_fst G (k (G _)) (n + 1) _

theorem withAns_run_eq_res (G : Q → D) (p : PProg Q D α) (len : ℕ) (hpt : p.PtLen len)
    (ans : ℕ → D) (v : ℕ → D)
    (hv : ∀ j < len, ∀ q, p.ptAt G v 0 j = some q → v j = G q) :
    (withAns p 0 ans).run G = (withAns p 0 ans).res G v 0 := by
  suffices hgen : ∀ (p : PProg Q D α) (len base : ℕ) (ans : ℕ → D),
      p.PtLen len →
      (∀ j < len, ∀ q, p.ptAt G v base (base + j) = some q → v (base + j) = G q) →
      (withAns p base ans).run G = (withAns p base ans).res G v base from
    hgen p len 0 ans hpt (fun j hj q hq => by rw [Nat.zero_add]; exact hv j hj q (by simpa [Nat.zero_add] using hq))
  intro p; induction p with
  | ret a => intro _ _ _ _ _; rfl
  | dep q k ih =>
    intro len base ans hpt hv'
    exact ih (G q) len base ans (hpt (G q)) hv'
  | pt q k ih =>
    intro len base ans hpt hv'
    obtain ⟨m, rfl, hk⟩ := hpt
    have h0 : v base = G q := hv' 0 (Nat.zero_lt_succ m) q (by simp [PProg.ptAt])
    unfold withAns PProg.run PProg.res
    rw [h0]
    refine ih (G q) m (base + 1) (Function.update ans base (G q)) (hk (G q)) fun j hj q' hq' => ?_
    have h1 := hv' (j + 1) (by omega) q' (by
      unfold PProg.ptAt
      rw [ite_eq_right (by omega), h0, show base + (j + 1) = base + 1 + j by omega]
      exact hq')
    rwa [show base + (j + 1) = base + 1 + j by omega] at h1

theorem withAns_sliceSpecJ
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)} {cs : JFullSaltedCoins rJ tJ rB tB}
    {p : PProg (QB Lq) Dig α} {base len nT nL nN : ℕ}
    {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (ans : ℕ → Dig)
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs (withAns p base ans) base len nT nL nN stIn stOut trees sched pre
      (fun H v r => post H v r.1 ∧
        (∀ j, j < len → r.2 (base + j) = v (base + j)) ∧
        (∀ j, j < base → r.2 j = ans j) ∧
        (∀ j, base + len ≤ j → r.2 j = ans j)) :=
  { hptLen := withAns_ptLen p len base ans h.hptLen
    hdepInD := fun H => withAns_depInD p base ans (h.hdepInD H)
    hstep := h.hstep
    hcntT := h.hcntT
    hcntL := h.hcntL
    hcntN := h.hcntN
    hleaf_tree := h.hleaf_tree
    hleaf_inj := h.hleaf_inj
    hnode_bounds := h.hnode_bounds
    hnode_disj := h.hnode_disj
    htr_lt := h.htr_lt
    htr_entry := h.htr_entry
    htr_exit := h.htr_exit
    htr_internal := h.htr_internal
    hpt_match := fun H v j hp h1 h2 => by
      rw [withAns_ptAt]; exact h.hpt_match H v j hp h1 h2
    hpost := fun H v hp => by
      rw [withAns_res_fst]
      exact ⟨h.hpost H v hp, withAns_res_snd H v p len base ans h.hptLen⟩ }

theorem sliceSpecJ_congrSched
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)} {cs : JFullSaltedCoins rJ tJ rB tB}
    {α : Type} {p : PProg (QB Lq) Dig α} {base len nT nL nN : ℕ}
    {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched₁ sched₂ : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched₁ pre post)
    (heq : ∀ j, base ≤ j → j < base + len → sched₁ j = sched₂ j) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched₂ pre post :=
  { hptLen := h.hptLen
    hdepInD := h.hdepInD
    hstep := h.hstep
    hcntT := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .tr) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .tr) := by
        refine Finset.filter_congr fun k hk => ?_
        rw [Finset.mem_range] at hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntT
    hcntL := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .leaf) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .leaf) := by
        refine Finset.filter_congr fun k hk => ?_
        rw [Finset.mem_range] at hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntL
    hcntN := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .node) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .node) := by
        refine Finset.filter_congr fun k hk => ?_
        rw [Finset.mem_range] at hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntN
    hleaf_tree := fun j id hlo hhi hs => h.hleaf_tree j id hlo hhi (by rw [heq j hlo hhi]; exact hs)
    hleaf_inj := fun i j id1 id2 hlo1 hhi1 hlo2 hhi2 h1 h2 =>
      h.hleaf_inj i j id1 id2 hlo1 hhi1 hlo2 hhi2 (by rw [heq i hlo1 hhi1]; exact h1) (by rw [heq j hlo2 hhi2]; exact h2)
    hnode_bounds := fun j nk c1 c2 hlo hhi hs => h.hnode_bounds j nk c1 c2 hlo hhi (by rw [heq j hlo hhi]; exact hs)
    hnode_disj := fun i j nk1 l1 r1 nk2 l2 r2 hlo1 hhi1 hlo2 hhi2 h1 h2 =>
      h.hnode_disj i j nk1 l1 r1 nk2 l2 r2 hlo1 hhi1 hlo2 hhi2 (by rw [heq i hlo1 hhi1]; exact h1) (by rw [heq j hlo2 hhi2]; exact h2)
    htr_lt := fun j tk hlo hhi htr => by
      rw [← heq j hlo hhi] at htr ⊢; exact h.htr_lt j tk hlo hhi htr
    htr_entry := fun j tk hlo hhi htr htip => by
      rw [← heq j hlo hhi] at htr ⊢; exact h.htr_entry j tk hlo hhi htr htip
    htr_exit := fun i tk hlo hhi htr => by
      rw [← heq i hlo hhi] at htr ⊢; exact h.htr_exit i tk hlo hhi htr
    htr_internal := fun i j tk hlo hij hhi h1 h2 => by
      rw [← heq i hlo (by omega)] at h1 ⊢
      rw [← heq j (by omega) hhi] at h2 ⊢
      exact h.htr_internal i j tk hlo hij hhi h1 h2
    hpt_match := fun H v j hp hlo hhi => by
      rw [← heq j hlo hhi]; exact h.hpt_match H v j hp hlo hhi
    hpost := h.hpost }

end WithAns

/-! ## 2. Salted Table Merkle Commitment (`commitTableFixedProg`) -/

section TableCommit

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Fixed-schedule D109 salted Merkle commitment to a `Table` at opaque `tid : JTreeId` and `jV2StageTag`. -/
def commitTableFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table) : PProg (QB Lq) Dig (MerkleLevels (jTreeDepth tid)) :=
  let d := jTreeDepth tid
  let colOf : Fin (2 ^ d) → List UInt8 := fun j =>
    (colBytes (T.cols j.val)).take (Lq - 32)
  have hfit : ∀ j : Fin (2 ^ d), ((jLeafSalt cs ⟨tid, j⟩).toList ++ colOf j).length ≤ Lq := fun j => by
    rw [List.length_append, List.Vector.toList_length, List.length_take]
    omega
  saltedMerkleFixedProg Lq (by omega) jV2StageTag d colOf (fun j => jLeafSalt cs ⟨tid, j⟩) hfit

theorem commitTableFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table)
    (hrows : ∀ j : Fin (2 ^ jTreeDepth tid), 8 * (T.cols j.val).length ≤ Lq - 32)
    (hsalt : ∀ j : Fin (2 ^ jTreeDepth tid), T.salts j.val = jLeafSalt cs ⟨tid, j⟩)
    (G : QB Lq → Dig) :
    ((commitTableFixedProg Lq hL20 cs tid T).run G).getRoot =
        rootOfR lrV2 (liftH G) jV2StageTag (jTreeDepth tid) T
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ jTreeDepth tid),
        ((commitTableFixedProg Lq hL20 cs tid T).run G).path j hj =
          pathOfR lrV2 (liftH G) jV2StageTag (jTreeDepth tid) T j := by
  unfold commitTableFixedProg
  refine saltedMerkleFixedProg_run Lq (by omega) jV2StageTag (jTreeDepth tid) _ _ _ G
    (leafAtR lrV2 (liftH G) jV2StageTag T) fun j hj => ?_
  have htake : (colBytes (T.cols j)).take (Lq - 32) = colBytes (T.cols j) :=
    List.take_of_length_le (by rw [colBytes_length]; exact hrows ⟨j, hj⟩)
  unfold leafAtR LeafRuleExec.colLeafR lrV2
  rw [htake, ← hsalt ⟨j, hj⟩]

theorem commitTableFixedProg_arrays (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table)
    (hrows : ∀ j : Fin (2 ^ jTreeDepth tid), 8 * (T.cols j.val).length ≤ Lq - 32)
    (hsalt : ∀ j : Fin (2 ^ jTreeDepth tid), T.salts j.val = jLeafSalt cs ⟨tid, j⟩)
    (G : QB Lq → Dig) :
    merkleLevelsToArrays ((commitTableFixedProg Lq hL20 cs tid T).run G) =
      (QLOpen.tableTreeOC (QLTree.lrV2OC (L := Lq)) jV2StageTag (jTreeDepth tid) T).run G := by
  unfold commitTableFixedProg
  rw [merkleLevelsToArrays_saltedMerkle Lq (by omega) jV2StageTag (jTreeDepth tid)
    (fun j => (colBytes (T.cols j.val)).take (Lq - 32)) (fun j => jLeafSalt cs ⟨tid, j⟩) _ G zeroDig,
    QLOpen.tableTreeOC_run]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < 2 ^ jTreeDepth tid := by simpa using hi1
    have htake : (colBytes (T.cols i)).take (Lq - 32) = colBytes (T.cols i) :=
      List.take_of_length_le (by rw [colBytes_length]; exact hrows ⟨i, hi⟩)
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, hi, ↓reduceDIte,
      htake, ← hsalt ⟨i, hi⟩]
    rfl

theorem commitTableSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table) (base : ℕ) (st : JTrTag → TrChainState base)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let d := jTreeDepth tid
    let len := treePtLen tid
    SliceSpecJ Lq depS cs (commitTableFixedProg Lq hL20 cs tid T)
      base len 0 (2 ^ d) (2 ^ d - 1) st (trStateKeep len st)
      (fun t => t = tid) (jMerkleSched tid jV2StageTag.node base) pre
      (fun _ v tr => tr = levelsOfV v d base ∧ tr.getRoot = v (base + len - 1)) :=
  saltedMerkleSliceSpecJ (by omega) depS jV2StageTag
    (by decide) (by decide) cs tid base st _ _ pre

end TableCommit

/-! ## 3. `SliceSpecJ` Lifts & `lrV2` `_runR` Lemmas for `HonestShieldZKFixedOps` -/

section FixedOpsLifts

private theorem tr_absorbFp2_key (H : HIn → Dig) (t : Tr) (label : List UInt8) (vals : List Fp2) :
    (t.absorbFp2 H label vals).key = t.key := rfl

private theorem tr_challengeFp2_key (H : HIn → Dig) (t : Tr) :
    (t.challengeFp2 H).2.key = t.key := rfl

private theorem tr_challengeFp2Vec_key (H : HIn → Dig) :
    ∀ (n : ℕ) (t : Tr), (t.challengeFp2Vec H n).2.key = t.key
  | 0, _ => rfl
  | n + 1, t => (tr_challengeFp2Vec_key H n (t.challengeFp2 H).2).trans (tr_challengeFp2_key H t)

private theorem tr_absorbVecs_key (H : HIn → Dig) :
    ∀ (vs : List (List Fp2)) (t : Tr), (absorbVecs H vs t).key = t.key
  | [], _ => rfl
  | _ :: rest, t => (tr_absorbVecs_key H rest _).trans (tr_absorbFp2_key H t pcsVecLabel _)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem trAbsorbFp2Keyed_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (t : Tr)
    (label : List UInt8) (hlab : label.length ≤ 64) (vals : List Fp2) :
    PurePt (trAbsorbFp2Keyed Lq hL20 key t label hlab vals) 1 :=
  trAbsorbKeyed_purePt Lq hL20 key t label hlab _

theorem scProveFixedProg_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (active : Bool) (strat : WProver n) (t : Tr),
      PurePt (scProveFixedProg Lq hL20 key n active strat t) (2 * n)
  | 0, _, _, _ => PurePt.ret _
  | n + 1, active, strat, t => by
    unfold scProveFixedProg
    exact ((trAbsorbFp2Keyed_purePt Lq hL20 key t scLabel (by decide) _).andThen fun t1 =>
      (trChallengeFp2Keyed_purePt Lq (by omega) key t1).andThen fun r =>
        (scProveFixedProg_purePt Lq hL20 key n active _ r.2).andThen fun _ => PurePt.ret _).mono (by omega)

theorem slotProveFixedProg_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (t : Tr) :
    PurePt (slotProveFixedProg Lq hL20 key P D s active hist acc t) (slotFixedLen P s) := by
  unfold slotProveFixedProg slotFixedLen
  exact ((trChallengeFp2VecKeyed_purePt Lq (by omega) key (P.draws s) t).andThen fun dr =>
    (trAbsorbKeyed_purePt Lq hL20 key dr.2 labPbSlot (by decide) _).andThen fun t2 =>
      (trChallengeFp2Keyed_purePt Lq (by omega) key t2).andThen fun ct =>
        (trAbsorbFp2Keyed_purePt Lq hL20 key ct.2 labPbScalar (by decide) _).andThen fun t4 =>
          (scProveFixedProg_purePt Lq hL20 key (slotN P s) _ _ t4).andThen fun scr =>
            (trAbsorbFp2Keyed_purePt Lq hL20 key scr.2.2 labPbTerm (by decide) _).andThen fun _ =>
              PurePt.ret _).mono (by omega)

theorem slotProveSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (t : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    SliceSpecJ Lq depS cs (slotProveFixedProg Lq hL20 JTrTag.stage.key P D s active hist acc t)
      base (slotFixedLen P s) (slotFixedLen P s) 0 0
      st (trStateUpd st .stage (trChainTip base (slotFixedLen P s) (by unfold slotFixedLen; omega)))
      (fun _ => False) (rawPtSpecToJ .stage jV2StageTag.node ∘ slotFixedSched P s base (st .stage).trTip)
      (fun _ v => t.state = v (st .stage).trTip)
      (fun _ v res => res.2.key = JTrTag.stage.key ∧ res.2.state = v (base + slotFixedLen P s - 1)) :=
  SliceSpecJ.of_r13_purePt (slotProveFixedProg_purePt Lq hL20 JTrTag.stage.key P D s active hist acc t)
    (slotProveFixedSliceSpec hL20 (jKeySep_stageTag .stage) [] [] (Classical.choice inferInstance)
      P D s active hist acc t base (st .stage) htip hnoPos)

theorem zkBMaskFixedProg_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr) :
    PurePt (zkBMaskFixedProg Lq hL20 key U hbij active M S tree fs t) (zkBMaskFixedLen S) := by
  unfold zkBMaskFixedProg zkBMaskFixedLen
  have hmQ : (mQ + 3) / 4 = 64 := by decide
  exact ((trChallengeFp2Keyed_purePt Lq (by omega) key t).andThen fun th =>
    (trAbsorbFp2Keyed_purePt Lq hL20 key th.2 maskQLabel (by decide) _).andThen fun t1 =>
      (trChallengeFp2VecKeyed_purePt Lq (by omega) key (2 * S + 2) t1).andThen fun rs =>
        (trAbsorbFp2Keyed_purePt Lq hL20 key rs.2 maskProxLabel (by decide) _).andThen fun t2 =>
          (trSqueezeVecKeyed_purePt Lq (by omega) key ((mQ + 3) / 4) t2).andThen fun _ =>
            PurePt.ret _).mono (by rw [hmQ]; omega)

theorem zkBMaskSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    SliceSpecJ Lq depS cs (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij active M S tree fs t)
      base (zkBMaskFixedLen S) (zkBMaskFixedLen S) 0 0
      st (trStateUpd st .stage (trChainTip base (zkBMaskFixedLen S) (by unfold zkBMaskFixedLen; omega)))
      (fun _ => False) (rawPtSpecToJ .stage jV2StageTag.node ∘ zkBMaskFixedSched S base (st .stage).trTip)
      (fun _ v => t.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + zkBMaskFixedLen S - 1)) :=
  SliceSpecJ.of_r13_purePt (zkBMaskFixedProg_purePt Lq hL20 JTrTag.stage.key U hbij active M S tree fs t)
    (zkBMaskFixedSliceSpec hL20 (jKeySep_stageTag .stage) [] [] (Classical.choice inferInstance)
      U hbij active M S tree fs t base (st .stage) htip hnoPos)

theorem trAbsorbVecsFixed_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (vs : List (List Fp2)) (t : Tr),
      PurePt (trAbsorbVecsFixed Lq hL20 key n vs t) n
  | 0, _, _ => PurePt.ret _
  | n + 1, vs, t => by
    unfold trAbsorbVecsFixed
    exact ((trAbsorbFp2Keyed_purePt Lq hL20 key t pcsVecLabel (by decide) _).andThen fun t1 =>
      trAbsorbVecsFixed_purePt Lq hL20 key n vs.tail t1).mono (by omega)

theorem openingAuditFixedProg_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr) :
    PurePt (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree active hdrOk cl t)
      (openingAuditFixedLen nClaims rows nGroups prm.nQ) := by
  unfold openingAuditFixedProg openingAuditFixedLen
  exact ((trChallengeFp2VecKeyed_purePt Lq (by omega) key nClaims t).andThen fun lams =>
    (trChallengeFp2VecKeyed_purePt Lq (by omega) key rows lams.2).andThen fun proxR =>
      (trAbsorbVecsFixed_purePt Lq hL20 key nGroups _ proxR.2).andThen fun t1 =>
        (trAbsorbFp2Keyed_purePt Lq hL20 key t1 pcsProxLabel (by decide) _).andThen fun t2 =>
          (trSqueezeVecKeyed_purePt Lq (by omega) key ((prm.nQ + 3) / 4) t2).andThen fun _ =>
            PurePt.ret _).mono (by omega)

theorem openingAuditSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    SliceSpecJ Lq depS cs
      (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaims rows nGroups g T tree active hdrOk cl t)
      base (openingAuditFixedLen nClaims rows nGroups prm.nQ) (openingAuditFixedLen nClaims rows nGroups prm.nQ) 0 0
      st (trStateUpd st .stage (trChainTip base (openingAuditFixedLen nClaims rows nGroups prm.nQ)
        (by unfold openingAuditFixedLen; omega)))
      (fun _ => False)
      (rawPtSpecToJ .stage jV2StageTag.node ∘ openingAuditFixedSched nClaims rows nGroups prm.nQ base (st .stage).trTip)
      (fun _ v => t.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + openingAuditFixedLen nClaims rows nGroups prm.nQ - 1)) :=
  SliceSpecJ.of_r13_purePt
    (openingAuditFixedProg_purePt Lq hL20 JTrTag.stage.key prm depth nClaims rows nGroups g T tree active hdrOk cl t)
    (openingAuditFixedSliceSpec hL20 (jKeySep_stageTag .stage) [] [] (Classical.choice inferInstance)
      prm depth nClaims rows nGroups g T tree active hdrOk cl t base (st .stage) htip hnoPos)

/-- `lrV2` run equality for `zkBMaskFixedProg`: matches `bMaskR lrV2` when `tree` holds `pathOfR lrV2`. -/
theorem zkBMaskFixedProg_runR (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (htKey : t.key = key) (G : QB Lq → Dig)
    (hfitQ : 48 + maskQLabel.length + (polyWords U hbij (qPoly U (algebraMap GF K (rootFp 9).toGF) M S (fs.map toMF)
        ((t.challengeFp2 (liftH G)).1.toK U))).length * 16 ≤ Lq)
    (hfitP : 48 + maskProxLabel.length + (polyWords U hbij (pPoly U M S
        ((((t.challengeFp2 (liftH G)).2.absorbFp2 (liftH G) maskQLabel
          (polyWords U hbij (qPoly U (algebraMap GF K (rootFp 9).toGF) M S (fs.map toMF)
            ((t.challengeFp2 (liftH G)).1.toK U)))).challengeFp2Vec (liftH G) (2 * S + 2)).1))).length * 16 ≤ Lq)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ 12), tree.path j hj = pathOfR lrV2 (liftH G) tag 12 (mTab S (cosetPt (rootFp 12)) M) j) :
    (zkBMaskFixedProg Lq hL20 key U hbij true M S tree fs t).run G
      = bMaskR lrV2 (liftH G) tag U hbij M S fs t := by
  unfold zkBMaskFixedProg
  simp only [↓reduceIte]
  rw [PProg.run_andThen, trChallengeFp2Keyed_run Lq (by omega) key t htKey G,
    PProg.run_andThen, trAbsorbFp2Keyed_run Lq hL20 key (t.challengeFp2 (liftH G)).2
      (by rw [tr_challengeFp2_key, htKey]) maskQLabel (by decide) _ hfitQ G,
    PProg.run_andThen, trChallengeFp2VecKeyed_run Lq (by omega) key G (2 * S + 2) _
      (by rw [tr_absorbFp2_key, tr_challengeFp2_key, htKey]),
    PProg.run_andThen, trAbsorbFp2Keyed_run Lq hL20 key _
      (by rw [tr_challengeFp2Vec_key, tr_absorbFp2_key, tr_challengeFp2_key, htKey]) maskProxLabel (by decide) _ hfitP G,
    PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) key G ((mQ + 3) / 4) _
      (by rw [tr_absorbFp2_key, tr_challengeFp2Vec_key, tr_absorbFp2_key, tr_challengeFp2_key, htKey]),
    run_ret]
  unfold bMaskR maskProveR ofMO
  have hchIdx : (mIdx (liftH G) U hbij (rootFp 9) M S (fs.map toMF) t) =
      (idxOf mDom mQ (sqDs (liftH G) (HonestOpen.mT2 (liftH G) U hbij (rootFp 9) M S (fs.map toMF) t) ((mQ + 3) / 4)),
       runOps (liftH G) (HonestOpen.mT2 (liftH G) U hbij (rootFp 9) M S (fs.map toMF) t) (List.replicate ((mQ + 3) / 4) Op.squeeze)) := by
    have hsq := challengeIndices_sqDs (liftH G) mQ mDom (HonestOpen.mT2 (liftH G) U hbij (rootFp 9) M S (fs.map toMF) t)
      (HonestOpen.isPow2_two_pow 12) (by decide)
    unfold mIdx; rw [hsq]; rfl
  rw [hchIdx]
  dsimp only [mQw, mPw, HonestOpen.mT2, HonestOpen.mT1, HonestOpen.mRs]
  congr 1
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hjLt : j < 2 ^ 12 := idxOf_lt mDom mQ (by decide) _ j hj
  simp only [Function.comp_apply, MerkleLevels.pathD, dite_eq_left hjLt, htree j hjLt]

/-- `lrV2` core run equality for `openingAuditFixedProg`: matches `bOpenR lrV2` when `tree` holds `pathOfR lrV2`. -/
theorem openingAuditFixedProg_runR_core (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (g : OpenGeom) (T : Table) (hrows : rows = T.rows.length) (_hgr : g.rows = rows)
    (tree : MerkleLevels depth) (cl : List Exec.Block.ZClaim) (t : Tr) (htKey : t.key = key) (G : QB Lq → Dig)
    (hfit : 48 + pcsVecLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (hfitP : 48 + pcsProxLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (hsum : ((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)).sum = nClaims)
    (hglen : (pGroups prm T (cl.map toZClaim)).length = nGroups)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ depth), tree.path j hj = pathOfR lrV2 (liftH G) tag depth T j) :
    let lams := t.challengeFp2Vec (liftH G) nClaims
    let proxR := lams.2.challengeFp2Vec (liftH G) rows
    (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree true true cl t).run G =
      if openingAuditOk lams.1 proxR.1 g.rows g.prox then
        (some (bOpenR lrV2 (liftH G) tag prm depth T cl t).1, (bOpenR lrV2 (liftH G) tag prm depth T cl t).2)
      else
        (none, ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree true true cl t).run G).2) := by
  dsimp only
  split_ifs with hok
  · unfold openingAuditFixedProg
    simp only [Bool.true_and, hsum, hglen, decide_true]
    rw [PProg.run_andThen, trChallengeFp2VecKeyed_run Lq (by omega) key G nClaims t htKey,
      PProg.run_andThen, trChallengeFp2VecKeyed_run Lq (by omega) key G rows _ (by rw [tr_challengeFp2Vec_key, htKey])]
    rw [hok]
    simp only [↓reduceIte]
    have hkey2 : ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).2.key = key := by
      rw [tr_challengeFp2Vec_key, tr_challengeFp2Vec_key, htKey]
    have hrhos := groupRhosAux_eq_zkRhosAux (liftH G) rows (pGroups prm T (cl.map toZClaim)) t
    rw [hsum] at hrhos
    have hvecLen : ((groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (t.challengeFp2Vec (liftH G) nClaims).1).map
        (fun rho => combVec (prm.n + prm.qPad) rho T.rows)).length = nGroups := by
      rw [List.length_map, groupRhosAux_length, hglen]
    have hfitV : ∀ v ∈ (groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (t.challengeFp2Vec (liftH G) nClaims).1).map
        (fun rho => combVec (prm.n + prm.qPad) rho T.rows), 48 + pcsVecLabel.length + v.length * 16 ≤ Lq := by
      intro v hv
      obtain ⟨rho, _, rfl⟩ := List.mem_map.mp hv
      have hcl : (combVec (prm.n + prm.qPad) rho T.rows).length = prm.n + prm.qPad := by unfold combVec; simp
      rwa [hcl]
    have hfitPr : 48 + pcsProxLabel.length +
        (combVec (prm.n + prm.qPad) ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 T.rows).length * 16 ≤ Lq := by
      have hcl : (combVec (prm.n + prm.qPad) ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 T.rows).length =
          prm.n + prm.qPad := by unfold combVec; simp
      rwa [hcl]
    rw [PProg.run_andThen, trAbsorbVecsFixed_run Lq hL20 key G nGroups _ _ hvecLen hkey2 hfitV,
      PProg.run_andThen, trAbsorbFp2Keyed_run Lq hL20 key _ (by rw [tr_absorbVecs_key, hkey2]) pcsProxLabel (by decide) _ hfitPr G,
      PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) key G ((prm.nQ + 3) / 4) _
        (by rw [tr_absorbFp2_key, tr_absorbVecs_key, hkey2]),
      run_ret]
    unfold bOpenR pcsProveR ofOZ
    have hpRhos1 : (HonestOpen.pRhos (liftH G) prm T (cl.map toZClaim) t).1 =
        groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (t.challengeFp2Vec (liftH G) nClaims).1
          ++ [((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1] := by
      unfold HonestOpen.pRhos; rw [← hrows]; exact hrhos.1.symm
    have hpRhos2 : (HonestOpen.pRhos (liftH G) prm T (cl.map toZClaim) t).2.2 =
        ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).2 := by
      unfold HonestOpen.pRhos; rw [← hrows]; exact hrhos.2.symm
    have hallVecs : HonestOpen.pAll (liftH G) prm T (cl.map toZClaim) t =
        (groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (t.challengeFp2Vec (liftH G) nClaims).1).map
          (fun rho => combVec (prm.n + prm.qPad) rho T.rows)
          ++ [combVec (prm.n + prm.qPad) ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 T.rows] := by
      unfold HonestOpen.pAll; rw [hpRhos1, List.map_append, List.map_singleton]
    have hpVecs : (groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (t.challengeFp2Vec (liftH G) nClaims).1).map
        (fun rho => combVec (prm.n + prm.qPad) rho T.rows) = pVecs (liftH G) prm T (cl.map toZClaim) t := by
      unfold pVecs; rw [hallVecs]
      exact (List.take_left' (by rw [List.length_map, groupRhosAux_length])).symm
    have hpProx : combVec (prm.n + prm.qPad) ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 T.rows =
        pProx (liftH G) prm T (cl.map toZClaim) t := by
      unfold pProx; rw [hallVecs, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_map, groupRhosAux_length])]
      simp [List.length_map, groupRhosAux_length]
    have hpT2 : (absorbVecs (liftH G) (pVecs (liftH G) prm T (cl.map toZClaim) t)
        ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).2).absorbFp2 (liftH G)
          pcsProxLabel (pProx (liftH G) prm T (cl.map toZClaim) t) =
        HonestOpen.pT2 (liftH G) prm T (cl.map toZClaim) t := by
      unfold HonestOpen.pT2; rw [hpRhos2]
    rw [hpVecs, hpProx, hpT2]
    have hpIdx : pIdx (liftH G) prm T (cl.map toZClaim) t =
        (idxOf prm.nn prm.nQ (sqDs (liftH G) (HonestOpen.pT2 (liftH G) prm T (cl.map toZClaim) t) ((prm.nQ + 3) / 4)),
         runOps (liftH G) (HonestOpen.pT2 (liftH G) prm T (cl.map toZClaim) t) (List.replicate ((prm.nQ + 3) / 4) Op.squeeze)) := by
      have hsq := challengeIndices_sqDs (liftH G) prm.nQ prm.nn (HonestOpen.pT2 (liftH G) prm T (cl.map toZClaim) t)
        (by rw [hnn]; exact HonestOpen.isPow2_two_pow depth) hnQ
      unfold pIdx; rw [hsq]; rfl
    rw [hpIdx]
    dsimp only
    congr 1; congr 1; congr 1
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hjLt : j < 2 ^ depth := by
      rw [← hnn]; exact idxOf_lt prm.nn prm.nQ (by rw [hnn]; exact Nat.two_pow_pos depth) _ j hj
    simp only [Function.comp_apply, MerkleLevels.pathD, dite_eq_left hjLt, htree j hjLt]
  · unfold openingAuditFixedProg
    simp only [Bool.true_and, hsum, hglen, decide_true, PProg.run_andThen, run_ret]
    rw [trChallengeFp2VecKeyed_run Lq (by omega) key G nClaims t htKey,
      trChallengeFp2VecKeyed_run Lq (by omega) key G rows _ (by rw [tr_challengeFp2Vec_key, htKey])]
    rw [ite_eq_right hok]

theorem openingAuditFixedProg_runR (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (g : OpenGeom) (T : Table) (hrows : rows = T.rows.length) (hgr : g.rows = rows) (hgg : g.groups = nGroups)
    (tree : MerkleLevels depth) (cl : List Exec.Block.ZClaim) (t : Tr) (htKey : t.key = key) (G : QB Lq → Dig)
    (hfit : 48 + pcsVecLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (hfitP : 48 + pcsProxLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (hsumOk : ∀ og, auditClaims cl (2 ^ prm.logCols) g.rows g.siteRows g.sumRows g.prox = .ok () →
      openingGroupsAt cl prm.logCols = .ok og → og.length = g.groups → (og.map Prod.snd).sum = nClaims)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ depth), tree.path j hj = pathOfR lrV2 (liftH G) tag depth T j) :
    let res := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree true
      (openingHdrOk g prm.logCols cl) cl t).run G
    match checkOpeningExec (liftH G) g prm.logCols cl t with
    | .ok () => res = (some (bOpenR lrV2 (liftH G) tag prm depth T cl t).1, (bOpenR lrV2 (liftH G) tag prm depth T cl t).2)
    | .error _ => res.1 = none := by
  dsimp only
  unfold checkOpeningExec openingHdrOk
  cases haud : auditClaims cl (2 ^ prm.logCols) g.rows g.siteRows g.sumRows g.prox with
  | error e =>
    dsimp only [Bind.bind, Except.bind]
    unfold openingAuditFixedProg
    simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
  | ok u =>
    cases u
    cases hog : openingGroupsAt cl prm.logCols with
    | error e =>
      dsimp only [Bind.bind, Except.bind]
      unfold openingAuditFixedProg
      simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
    | ok og =>
      dsimp only [Bind.bind, Except.bind]
      by_cases hgl : og.length ≠ g.groups
      · rw [ite_eq_left hgl, decide_eq_false (fun h => hgl h)]
        unfold openingAuditFixedProg
        simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte,
          throw, throwThe, MonadExceptOf.throw]
      · have hgle : og.length = g.groups := not_not.mp hgl
        rw [ite_eq_right hgl, decide_eq_true hgle]
        have hcounts : og.map Prod.snd = (pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length) :=
          openingGroupsAt_counts_eq_groupZclaims cl T.rows.length prm.logCols og
            (auditClaims_parts_nonempty cl (2 ^ prm.logCols) g.rows g.siteRows g.sumRows g.prox haud) hog
        have hsum : ((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)).sum = nClaims := by
          rw [← hcounts]; exact hsumOk og haud hog hgle
        have hglen : (pGroups prm T (cl.map toZClaim)).length = nGroups := by
          have h1 := congrArg List.length hcounts; simp only [List.length_map] at h1; omega
        have hcore := openingAuditFixedProg_runR_core Lq hL20 tag key prm depth nClaims rows nGroups hnn hnQ
          g T hrows hgr tree cl t htKey G hfit hfitP hsum hglen htree
        dsimp only at hcore
        have hchIff := openingChallenges_ok_iff (liftH G) (og.map Prod.snd) g.rows g.prox t
        rw [hcounts, hsum] at hchIff
        cases hch : Exec.Block.openingChallenges (liftH G) (og.map Prod.snd) g.rows g.prox t with
        | ok u' =>
          cases u'
          have hch' : Exec.Block.openingChallenges (liftH G) ((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)) g.rows g.prox t = .ok () := by
            rw [← hcounts]; exact hch
          have hok : openingAuditOk (t.challengeFp2Vec (liftH G) nClaims).1
              ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 g.rows g.prox = true := by
            rw [← hgr]; exact hchIff.mp hch'
          rw [ite_eq_left hok] at hcore; exact hcore
        | error e =>
          have hbad : openingAuditOk (t.challengeFp2Vec (liftH G) nClaims).1
              ((t.challengeFp2Vec (liftH G) nClaims).2.challengeFp2Vec (liftH G) rows).1 g.rows g.prox ≠ true := by
            intro ht; rw [← hgr] at ht
            have h1 := hchIff.mpr ht
            rw [← hcounts, hch] at h1; cases h1
          rw [ite_eq_right hbad] at hcore; exact congrArg Prod.fst hcore

theorem openingAuditFixedProg_runR_ep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (data n : ℕ) (g : OpenGeom) (hgr : g.rows = data + Exec.StageV.epMaskRows) (hgp : g.prox = data + 2)
    (T : Table) (hrows : data + Exec.StageV.epMaskRows = T.rows.length)
    (tree : MerkleLevels depth) (cl : List Exec.Block.ZClaim) (t : Tr) (htKey : t.key = key) (G : QB Lq → Dig)
    (hfit : 48 + pcsVecLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (hfitP : 48 + pcsProxLabel.length + (prm.n + prm.qPad) * 16 ≤ Lq)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ depth), tree.path j hj = pathOfR lrV2 (liftH G) tag depth T j) :
    let res := (openingAuditFixedProg Lq hL20 key prm depth 1 (data + Exec.StageV.epMaskRows) 1 g T tree true
      (tokenEpHdrOk cl data n) cl t).run G
    match Exec.StageV.checkTokenEp (liftH G) cl data n t with
    | .ok () => res = (some (bOpenR lrV2 (liftH G) tag prm depth T cl t).1, (bOpenR lrV2 (liftH G) tag prm depth T cl t).2)
    | .error _ => res.1 = none := by
  dsimp only
  unfold Exec.StageV.checkTokenEp tokenEpHdrOk
  cases cl with
  | nil =>
    unfold openingAuditFixedProg
    simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
  | cons c cs =>
    cases cs with
    | cons _ _ =>
      unfold openingAuditFixedProg
      simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
    | nil =>
      cases hp : c.parts with
      | nil =>
        dsimp only; rw [hp]; unfold openingAuditFixedProg
        simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
      | cons p0 ps1 =>
        cases ps1 with
        | nil =>
          dsimp only; rw [hp]; unfold openingAuditFixedProg
          simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
        | cons p1 ps2 =>
          cases ps2 with
          | nil =>
            dsimp only; rw [hp]; unfold openingAuditFixedProg
            simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
          | cons p2 ps3 =>
            cases ps3 with
            | cons _ _ =>
              dsimp only; rw [hp]; unfold openingAuditFixedProg
              simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]
            | nil =>
              dsimp only; rw [hp]; dsimp only
              by_cases hcnd : Exec.StageV.partRows p0 n = (0, data) ∧ Exec.StageV.partRows p1 n = (data, data + 1) ∧
                  Exec.StageV.partRows p2 n = (data + 1, data + 2) ∧ [p0, p1, p2].all (fun p => !p.coef.isZero) = true
              · rw [ite_eq_left hcnd, decide_eq_true hcnd]
                have hpg : (pGroups prm T ([c].map toZClaim)).length = 1 ∧
                    ((pGroups prm T ([c].map toZClaim)).map (fun x => x.2.length)).sum = 1 := by
                  unfold pGroups groupZclaims groupStep keyIdx
                  simp [List.map, toZClaim, hp]
                have hcore := openingAuditFixedProg_runR_core Lq hL20 tag key prm depth 1 (data + Exec.StageV.epMaskRows) 1
                  hnn hnQ g T hrows hgr tree [c] t htKey G hfit hfitP hpg.2 hpg.1 htree
                dsimp only at hcore
                have hchIff := openingChallenges_ok_iff (liftH G) [1] g.rows g.prox t
                rw [hgr, hgp] at hchIff
                simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hchIff
                cases hch : Exec.Block.openingChallenges (liftH G) [1] (data + Exec.StageV.epMaskRows) (data + 2) t with
                | ok u =>
                  cases u
                  have hok : openingAuditOk (t.challengeFp2Vec (liftH G) 1).1
                      ((t.challengeFp2Vec (liftH G) 1).2.challengeFp2Vec (liftH G) (data + Exec.StageV.epMaskRows)).1 g.rows g.prox = true := by
                    rw [hgr, hgp]; exact hchIff.mp hch
                  rw [ite_eq_left hok] at hcore; exact hcore
                | error e =>
                  have hbad : openingAuditOk (t.challengeFp2Vec (liftH G) 1).1
                      ((t.challengeFp2Vec (liftH G) 1).2.challengeFp2Vec (liftH G) (data + Exec.StageV.epMaskRows)).1 g.rows g.prox ≠ true := by
                    intro ht; rw [hgr, hgp] at ht
                    have h1 := hchIff.mpr ht
                    rw [hch] at h1; cases h1
                  rw [ite_eq_right hbad] at hcore; exact congrArg Prod.fst hcore
              · rw [ite_eq_right hcnd, decide_eq_false hcnd]
                unfold openingAuditFixedProg
                simp only [Bool.and_false, Bool.false_and, PProg.run_andThen, run_ret, Bool.false_eq_true, ↓reduceIte]

end FixedOpsLifts

/-! ## 4. Shared Owned Slot Loop (`ownedSlotsFixedProg`) -/

section OwnedSlots

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Pure post-processing of one owned slot step (`jStRouteX`, `jStTail`, `checkSelected`, `pushAll`, `appendSlot`). -/
private def ownedSlotPost (P : BlockParams) (sel : Option Lane) (stage : Stage)
    (prepared : PreparedPairSource) (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (res : Option (SlotProof × SlotRec × Acc) × Tr) : Option (SlotProof × SlotCursor) :=
  match res.1 with
  | none => none
  | some (sp, rec_, acc') =>
    let hist := histOf beta gamma alpha cur.recs
    match jStRouteX P sel s hist rec_.draws with
    | .error _ => none
    | .ok _ =>
      match jStTail P sel s hist cur.acc (.ok (sp, rec_, acc', res.2)) with
      | .error _ => none
      | .ok r =>
        match sel with
        | none => some (appendSlot cur r cur.pairs cur.census)
        | some lane =>
          match cur.pairs.take stage lane with
          | none => none
          | some (pair, next) =>
            let plane := sourcePlane prepared cur.pairs.next
            match checkSelected P plane pair lane s hist r with
            | .error _ => none
            | .ok _ =>
              match pushAll cur.census stage r.2.2.2.1 with
              | none => none
              | some c' => some (appendSlot cur r next c')

/-- Single fixed-schedule owned slot step wrapping `slotProveFixedProg`. -/
def ownedSlotStepProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) :
    PProg (QB Lq) Dig (Option (SlotProof × SlotCursor) × Tr) :=
  let Ps := atLog P (elog s)
  let pairInfo : Option (Lane × Fp2 × List Fp) :=
    match sel s with
    | none => none
    | some lane =>
      (cur.pairs.take stage lane).map fun pn => (lane, pn.1, sourcePlane prepared cur.pairs.next)
  let slotActive : Bool :=
    active && match sel s with | none => true | some _ => pairInfo.isSome
  let slotD : SlotData Ps :=
    match pairInfo with
    | none => D s Fp2.zero
    | some (lane, pair, plane) => ownSlotData Ps (D s) lane plane pair
  (slotProveFixedProg Lq hL20 JTrTag.stage.key Ps slotD s slotActive
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr).andThen fun r =>
    .ret (if slotActive then ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha r else none, r.2)

/-- Fixed-schedule `OwnedSchedule.proveLoop` over `m` consecutive slots starting at `s`. -/
def ownedSlotsFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) :
    ℕ → Bool → ℕ → SlotCursor → PProg (QB Lq) Dig (Option (List SlotProof × SlotCursor) × Tr)
  | 0, active, _, cur => .ret (if active then some ([], cur) else none, cur.tr)
  | m + 1, active, s, cur =>
    (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).andThen fun r =>
      match r.1 with
      | none =>
        (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m false (s + 1)
            { cur with tr := r.2 }).andThen fun rest =>
          .ret (none, rest.2)
      | some (sp, cur') =>
        (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1) cur').andThen fun rest =>
          match rest.1 with
          | none => .ret (none, rest.2)
          | some (sps, cur'') => .ret (some (sp :: sps, cur''), rest.2)

theorem ownedSlotStepProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (cur : SlotCursor) (G : QB Lq → Dig) :
    ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s false cur).run G).1 = none := by
  unfold ownedSlotStepProg
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, PProg.run_andThen, run_ret]

theorem ownedSlotsFixedProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (G : QB Lq → Dig) :
    ∀ (m s : ℕ) (cur : SlotCursor),
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m false s cur).run G).1 = none
  | 0, _, _ => rfl
  | m + 1, s, cur => by
    unfold ownedSlotsFixedProg
    rw [PProg.run_andThen, ownedSlotStepProg_run_inactive]
    dsimp only; rw [PProg.run_andThen, PProg.run]

private theorem ownSlotData_terms_len (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane)
    (plane : List Fp) (pair : Fp2) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (full : List Fp2) :
    ((ownSlotData P D lane plane pair).terms s hist acc df c full).length =
      ((D pair).terms s hist acc df c full).length := by
  unfold ownSlotData; dsimp only
  cases OwnedSlot.selectedPrivate lane 0 df.tabs with
  | none => rfl
  | some ip =>
    obtain ⟨idx, p⟩ := ip
    dsimp only
    cases OwnedSlot.terminalFor plane p (full.take (slotShape P s).1) (full.drop (slotShape P s).1) with
    | none => rfl
    | some t => exact List.length_set

private theorem slotProve_draws (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (sp0 : SlotProof) (r0 : SlotRec) (acc0 : Acc) (t0 : Tr)
    (hsp0 : slotProve H P D s hist acc t = .ok (sp0, r0, acc0, t0)) :
    r0.draws = (t.challengeFp2Vec H (P.draws s)).1 := by
  rw [QLSlot.slotProve_eq] at hsp0
  cases hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
  | error _ => rw [hdf] at hsp0; cases hsp0
  | ok df =>
    rw [hdf] at hsp0; dsimp only at hsp0
    by_cases hc : (slotC H P s t).isZero = true
    · rw [ite_eq_left hc] at hsp0; cases hsp0
    · rw [ite_eq_right hc] at hsp0
      unfold QLSlot.slotFin at hsp0
      by_cases hr : ((slotRho H P D s hist acc t df).drop (slotShape P s).1).any
          (fun x => x.isZero || decide (x = Fp2.one)) = true
      · rw [ite_eq_left hr] at hsp0; cases hsp0
      · rw [ite_eq_right hr] at hsp0
        cases h1 : slotDefChecks P s acc df with
        | error _ => rw [h1] at hsp0; cases hsp0
        | ok _ =>
          rw [h1] at hsp0; dsimp only at hsp0
          cases h2 : hostedSum acc.scalars _ df.hosted with
          | error _ => rw [h2] at hsp0; cases hsp0
          | ok _ =>
            rw [h2] at hsp0; dsimp only at hsp0
            cases h3 : tabVals _ _ _ df.tabs 0 with
            | error _ => rw [h3] at hsp0; cases hsp0
            | ok _ => rw [h3] at hsp0; cases hsp0; rfl

theorem ownedSlotStepProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (cur : SlotCursor) (htKey : cur.tr.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (hfitSc : ∀ pair df,
      (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs)
        (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      ∀ r_list, r_list ∈ (scProve (liftH G) (slotN (atLog P (elog s)) s)
        ((D s pair).strat s (histOf beta gamma alpha cur.recs) cur.acc df (slotC (liftH G) (atLog P (elog s)) s cur.tr))
        (slotT4 (liftH G) (atLog P (elog s)) s cur.tr
          ((D s pair).scalar s (histOf beta gamma alpha cur.recs) cur.acc df (slotC (liftH G) (atLog P (elog s)) s cur.tr)))).1 →
        48 + scLabel.length + r_list.length * 16 ≤ Lq)
    (hfitTerms : ∀ pair df,
      (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs)
        (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      Exec.Block.slotDefChecks (atLog P (elog s)) s cur.acc df = .ok () →
      48 + labPbTerm.length +
        ((D s pair).terms s (histOf beta gamma alpha cur.recs) cur.acc df
          (slotC (liftH G) (atLog P (elog s)) s cur.tr)
          (slotRho (liftH G) (atLog P (elog s)) (D s pair) s (histOf beta gamma alpha cur.recs) cur.acc cur.tr df)).length * 16 ≤ Lq) :
    let res := (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s true cur).run G
    match OwnedSchedule.advance (liftH G) P elog sel D prepared stage beta gamma alpha s cur with
    | .ok (sp, cur') => res = (some (sp, cur'), cur'.tr) ∧ cur'.tr.key = JTrTag.stage.key
    | .error () => res.1 = none := by
  dsimp only
  unfold ownedSlotStepProg OwnedSchedule.advance
  cases hsel : sel s with
  | none =>
    simp only [Bool.true_and, ↓reduceIte, PProg.run_andThen, run_ret]
    have hsp := slotProveFixedProg_run Lq hL20 JTrTag.stage.key (atLog P (elog s)) (D s Fp2.zero) s
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr htKey G
      (hfitSc Fp2.zero) (hfitTerms Fp2.zero)
    dsimp only at hsp
    unfold jStSlotProve
    rw [jStRoute_eqX]
    cases hrt : jStRouteX (atLog P (elog s)) none s (histOf beta gamma alpha cur.recs)
        (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 with
    | error _ =>
      dsimp only [Bind.bind, Except.bind, orRefuse]
      cases hsp0 : slotProve (liftH G) (atLog P (elog s)) (D s Fp2.zero) s (histOf beta gamma alpha cur.recs) cur.acc cur.tr with
      | error _ => rw [hsp0] at hsp; unfold ownedSlotPost; rw [hsp]; rfl
      | ok v0 =>
        obtain ⟨sp0, r0, acc0, t0⟩ := v0
        rw [hsp0] at hsp
        have hdr := slotProve_draws (liftH G) _ _ s _ _ cur.tr sp0 r0 acc0 t0 hsp0
        unfold ownedSlotPost; rw [hsp]; dsimp only; rw [hdr, hrt]; rfl
    | ok _ =>
      dsimp only [Bind.bind, Except.bind, orRefuse]
      cases hsp0 : slotProve (liftH G) (atLog P (elog s)) (D s Fp2.zero) s (histOf beta gamma alpha cur.recs) cur.acc cur.tr with
      | error _ => rw [hsp0] at hsp; unfold ownedSlotPost; rw [hsp]; rfl
      | ok v0 =>
        obtain ⟨sp0, r0, acc0, t0⟩ := v0
        rw [hsp0] at hsp
        have hdr := slotProve_draws (liftH G) _ _ s _ _ cur.tr sp0 r0 acc0 t0 hsp0
        have ht0Key : t0.key = JTrTag.stage.key := (slotProve_key (liftH G) _ _ _ _ _ _ _ _ _ _ hsp0).trans htKey
        unfold ownedSlotPost; rw [hsp]; dsimp only; rw [hdr, hrt]
        unfold jStTail; dsimp only [atLog]; rw [hdr]
        cases hdf : P.define s (histOf beta gamma alpha cur.recs)
            (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 with
        | error _ => rfl
        | ok df =>
          dsimp only [Except.map]
          cases hcl : ZK60.J.Blk.jSlotClaims (atLog P (elog s)) none r0.rho r0.es r0.terms df.tabs 0 cur.acc.claims [] with
          | error _ => rfl
          | ok cn => exact ⟨rfl, ht0Key⟩
  | some lane =>
    unfold OwnedSlot.proveFromPrepared proveOwnedSlot
    dsimp only [Bind.bind, Except.bind, orRefuse, Pure.pure, Except.pure]
    cases htake : cur.pairs.take stage lane with
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        PProg.run_andThen, run_ret, Except.map]
    | some pn =>
      obtain ⟨pair, next⟩ := pn
      simp only [Option.map_some, Option.isSome_some, Bool.and_true, ↓reduceIte, PProg.run_andThen, run_ret]
      have hsp := slotProveFixedProg_run Lq hL20 JTrTag.stage.key (atLog P (elog s))
        (ownSlotData (atLog P (elog s)) (D s) lane (sourcePlane prepared cur.pairs.next) pair) s
        (histOf beta gamma alpha cur.recs) cur.acc cur.tr htKey G
        (hfitSc pair)
        (fun df hdf hchk => by
          unfold slotSP; dsimp only
          rw [ownSlotData_terms_len]
          exact hfitTerms pair df hdf hchk)
      dsimp only at hsp
      unfold jStSlotProve
      rw [jStRoute_eqX]
      cases hrt : jStRouteX (atLog P (elog s)) (some lane) s (histOf beta gamma alpha cur.recs)
          (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 with
      | error _ =>
        dsimp only [Bind.bind, Except.bind, orRefuse]
        cases hsp0 : slotProve (liftH G) (atLog P (elog s))
            (ownSlotData (atLog P (elog s)) (D s) lane (sourcePlane prepared cur.pairs.next) pair)
            s (histOf beta gamma alpha cur.recs) cur.acc cur.tr with
        | error _ => rw [hsp0] at hsp; unfold ownedSlotPost; rw [hsp]; rfl
        | ok v0 =>
          obtain ⟨sp0, r0, acc0, t0⟩ := v0
          rw [hsp0] at hsp
          have hdr := slotProve_draws (liftH G) _ _ s _ _ cur.tr sp0 r0 acc0 t0 hsp0
          unfold ownedSlotPost; rw [hsp]; dsimp only; rw [hdr, hrt]; rfl
      | ok _ =>
        dsimp only [Bind.bind, Except.bind, orRefuse]
        cases hsp0 : slotProve (liftH G) (atLog P (elog s))
            (ownSlotData (atLog P (elog s)) (D s) lane (sourcePlane prepared cur.pairs.next) pair)
            s (histOf beta gamma alpha cur.recs) cur.acc cur.tr with
        | error _ => rw [hsp0] at hsp; unfold ownedSlotPost; rw [hsp]; rfl
        | ok v0 =>
          obtain ⟨sp0, r0, acc0, t0⟩ := v0
          rw [hsp0] at hsp
          have hdr := slotProve_draws (liftH G) _ _ s _ _ cur.tr sp0 r0 acc0 t0 hsp0
          have ht0Key : t0.key = JTrTag.stage.key := (slotProve_key (liftH G) _ _ _ _ _ _ _ _ _ _ hsp0).trans htKey
          unfold ownedSlotPost; rw [hsp]; dsimp only; rw [hdr, hrt, htake]
          unfold jStTail; dsimp only [atLog]; rw [hdr]
          cases hdf : P.define s (histOf beta gamma alpha cur.recs)
              (cur.tr.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 with
          | error _ => rfl
          | ok df =>
            dsimp only [Except.map]
            cases hcl : ZK60.J.Blk.jSlotClaims (atLog P (elog s)) (some lane) r0.rho r0.es r0.terms df.tabs 0 cur.acc.claims [] with
            | error _ => rfl
            | ok cn =>
              dsimp only
              cases hchk : checkSelected (atLog P (elog s)) (sourcePlane prepared cur.pairs.next) pair lane s
                  (histOf beta gamma alpha cur.recs) (sp0, r0, { acc0 with claims := cn.1 }, cn.2, t0) with
              | error _ => rfl
              | ok _ =>
                dsimp only
                cases hpu : pushAll cur.census stage cn.2 with
                | none => rfl
                | some c' => exact ⟨rfl, ht0Key⟩

theorem ownedSlotsFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) (G : QB Lq → Dig)
    (hfitSc : ∀ s pair hist acc t df,
      (atLog P (elog s)).define s hist (t.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      ∀ r_list, r_list ∈ (scProve (liftH G) (slotN (atLog P (elog s)) s)
        ((D s pair).strat s hist acc df (slotC (liftH G) (atLog P (elog s)) s t))
        (slotT4 (liftH G) (atLog P (elog s)) s t
          ((D s pair).scalar s hist acc df (slotC (liftH G) (atLog P (elog s)) s t)))).1 →
        48 + scLabel.length + r_list.length * 16 ≤ Lq)
    (hfitTerms : ∀ s pair hist acc t df,
      (atLog P (elog s)).define s hist (t.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      Exec.Block.slotDefChecks (atLog P (elog s)) s acc df = .ok () →
      48 + labPbTerm.length +
        ((D s pair).terms s hist acc df (slotC (liftH G) (atLog P (elog s)) s t)
          (slotRho (liftH G) (atLog P (elog s)) (D s pair) s hist acc t df)).length * 16 ≤ Lq) :
    ∀ (m s : ℕ) (cur : SlotCursor), cur.tr.key = JTrTag.stage.key →
      let res := (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true s cur).run G
      match OwnedSchedule.proveLoop (liftH G) P elog sel D prepared stage beta gamma alpha m s cur with
      | .ok (sps, cur') => res = (some (sps, cur'), cur'.tr) ∧ cur'.tr.key = JTrTag.stage.key
      | .error () => res.1 = none
  | 0, _, cur, htKey => ⟨rfl, htKey⟩
  | m + 1, s, cur, htKey => by
    dsimp only
    unfold ownedSlotsFixedProg OwnedSchedule.proveLoop
    rw [PProg.run_andThen]
    have hstep := ownedSlotStepProg_run Lq hL20 P elog sel D prepared stage beta gamma alpha s cur htKey G
      (fun pair df => hfitSc s pair _ _ _ df) (fun pair df => hfitTerms s pair _ _ _ df)
    dsimp only at hstep
    cases hadv : OwnedSchedule.advance (liftH G) P elog sel D prepared stage beta gamma alpha s cur with
    | error e =>
      cases e; rw [hadv] at hstep; rw [hstep]
      dsimp only [Bind.bind, Except.bind]
      rw [PProg.run_andThen, run_ret]
    | ok v1 =>
      obtain ⟨sp, cur1⟩ := v1
      rw [hadv] at hstep; obtain ⟨hstepEq, hkey1⟩ := hstep
      rw [hstepEq]; dsimp only [Bind.bind, Except.bind]
      rw [PProg.run_andThen]
      have ih := ownedSlotsFixedProg_run Lq hL20 P elog sel D prepared stage beta gamma alpha G hfitSc hfitTerms
        m (s + 1) cur1 hkey1
      dsimp only at ih
      cases hrest : OwnedSchedule.proveLoop (liftH G) P elog sel D prepared stage beta gamma alpha m (s + 1) cur1 with
      | error e =>
        cases e; rw [hrest] at ih; rw [ih]; rfl
      | ok v2 =>
        obtain ⟨sps, cur2⟩ := v2
        rw [hrest] at ih; obtain ⟨ihEq, hkey2⟩ := ih
        rw [ihEq]; exact ⟨rfl, hkey2⟩

theorem ownedSlotStepSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    SliceSpecJ Lq depS cs (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur)
      base (slotFixedLen P s) (slotFixedLen P s) 0 0
      st (trStateUpd st .stage (trChainTip base (slotFixedLen P s) (by unfold slotFixedLen; omega)))
      (fun _ => False) (rawPtSpecToJ .stage jV2StageTag.node ∘ slotFixedSched P s base (st .stage).trTip)
      (fun _ v => cur.tr.state = v (st .stage).trTip)
      (fun _ v res => res.2.key = JTrTag.stage.key ∧ res.2.state = v (base + slotFixedLen P s - 1) ∧
        ∀ sp cur', res.1 = some (sp, cur') → cur'.tr = res.2) := by
  unfold ownedSlotStepProg
  let pairInfo : Option (Lane × Fp2 × List Fp) :=
    match sel s with
    | none => none
    | some lane => (cur.pairs.take stage lane).map fun pn => (lane, pn.1, sourcePlane prepared cur.pairs.next)
  let slotActive : Bool :=
    active && match sel s with | none => true | some _ => pairInfo.isSome
  let slotD : SlotData (atLog P (elog s)) :=
    match pairInfo with
    | none => D s Fp2.zero
    | some (lane, pair, plane) => ownSlotData (atLog P (elog s)) (D s) lane plane pair
  have h1 := (slotProveSliceSpecJ hL20 depS cs (atLog P (elog s)) slotD s slotActive
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr base st htip hnoPos).congr
    (stOut' := trStateUpd st .stage (trChainTip base (slotFixedLen P s) (by unfold slotFixedLen; omega)))
    (slotFixedLen_atLog P (elog s) s) (by rw [slotFixedLen_atLog]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, slotFixedLen_atLog]
      · dsimp only [trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by rwa [slotFixedLen_atLog] at hr)
  rw [slotFixedSched_atLog] at h1
  refine sliceSpecJ_congrSched (h1.seq (fun r =>
    retSliceSpecJ
      (if slotActive then ownedSlotPost (atLog P (elog s)) (sel s) stage prepared s cur beta gamma alpha r else none, r.2)
      (base + slotFixedLen P s)
      (trStateUpd st .stage (trChainTip base (slotFixedLen P s) (by unfold slotFixedLen; omega)))
      (fun _ v => r.2.key = JTrTag.stage.key ∧ r.2.state = v (base + slotFixedLen P s - 1))
      (fun _ v res => res.2.key = JTrTag.stage.key ∧ res.2.state = v (base + slotFixedLen P s - 1) ∧
        ∀ sp cur', res.1 = some (sp, cur') → cur'.tr = res.2)
      (fun _ _ hr => ⟨hr.1, hr.2, fun sp cur' heq => by
        split_ifs at heq with ha
        unfold ownedSlotPost at heq
        cases h1' : r.1 with
        | none => rw [h1'] at heq; cases heq
        | some x =>
          rw [h1'] at heq; dsimp only at heq
          cases h2' : jStRouteX _ _ _ _ _ with
          | error _ => rw [h2'] at heq; cases heq
          | ok _ =>
            rw [h2'] at heq; dsimp only at heq
            cases h3' : jStTail _ _ _ _ _ _ with
            | error _ => rw [h3'] at heq; cases heq
            | ok rt =>
              rw [h3'] at heq; dsimp only at heq
              have hrtTr : rt.2.2.2.2 = r.2 := by
                unfold jStTail at h3'; dsimp only at h3'
                cases h4' : (atLog P (elog s)).define _ _ _ with
                | error _ => rw [h4'] at h3'; cases h3'
                | ok df =>
                  rw [h4'] at h3'; dsimp only at h3'
                  cases h5' : ZK60.J.Blk.jSlotClaims _ _ _ _ _ _ _ _ _ with
                  | error _ => rw [h5'] at h3'; cases h3'
                  | ok cn => rw [h5'] at h3'; cases h3'; rfl
              cases hsel' : sel s with
              | none => rw [hsel'] at heq; cases heq; exact hrtTr
              | some lane =>
                rw [hsel'] at heq; dsimp only at heq
                cases htk' : cur.pairs.take stage lane with
                | none => rw [htk'] at heq; cases heq
                | some pn =>
                  rw [htk'] at heq; dsimp only at heq
                  cases hck' : checkSelected _ _ _ _ _ _ _ with
                  | error _ => rw [hck'] at heq; cases heq
                  | ok _ =>
                    rw [hck'] at heq; dsimp only at heq
                    cases hpu' : pushAll _ _ _ with
                    | none => rw [hpu'] at heq; cases heq
                    | some c' => rw [hpu'] at heq; cases heq; exact hrtTr⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun _ => by dsimp only [trStateKeep, trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

theorem ownedSlotsSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) :
    ∀ (m s base : ℕ) (active : Bool) (cur : SlotCursor)
      (st : JTrTag → TrChainState base), (st .stage).hasTip = true → (st .stage).afterPosTag = false →
      SliceSpecJ Lq depS cs (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur)
        base (slotsFixedLen P s m) (slotsFixedLen P s m) 0 0
        st (trStateUpd st .stage (trChainAfterVec base (st .stage) (slotsFixedLen P s m)))
        (fun _ => False) (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched P s m base (st .stage).trTip)
        (fun _ v => cur.tr.state = v (st .stage).trTip)
        (fun _ v res => res.2.state = v (trChainAfterVec base (st .stage) (slotsFixedLen P s m)).trTip ∧
          ∀ sps cur', res.1 = some (sps, cur') → cur'.tr = res.2)
  | 0, s, base, active, cur, st, htip, hnoPos =>
    (retSliceSpecJ _ base st
      (fun _ v => cur.tr.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (trChainAfterVec base (st .stage) 0).trTip ∧
        ∀ sps cur', res.1 = some (sps, cur') → cur'.tr = res.2)
      (fun _ _ hp => ⟨by simpa [trChainAfterVec] using hp, fun sps cur' h => by
        dsimp only at h; split_ifs at h; cases h; rfl⟩)
      (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched P s 0 base (st .stage).trTip)).congr
      rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .stage
        · subst htk; dsimp only [trStateCast, trStateKeep]; rw [trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, slotsFixedLen, htip, hnoPos]
        · dsimp only [trStateCast, trStateKeep]; rw [trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  | m + 1, s, base, active, cur, st, htip, hnoPos => by
    let l1 := slotFixedLen P s
    let l2 := slotsFixedLen P (s + 1) m
    let b1 := base + l1
    let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base l1 (by unfold l1 slotFixedLen; omega))
    have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have h1 := ownedSlotStepSliceSpecJ hL20 depS cs P elog sel D prepared stage beta gamma alpha s active cur base st htip hnoPos
    have hlen_pos : 0 < l1 + l2 := by unfold l1 slotFixedLen; omega
    have hstEnd : trStateUpd st .stage (trChainAfterVec base (st .stage) (l1 + l2)) =
        trStateCast (by dsimp only [b1]; omega) (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) l2)) := by
      funext tk'
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        by_cases hm : l2 = 0
        · apply TrChainState.ext <;>
            simp only [TrChainState.cast, trChainAfterVec, dite_eq_right (show l1 + l2 ≠ 0 by omega),
              dite_eq_left hm, trChainTip, htip1, hnoPos1, htip1_val, b1]
          omega
        · apply TrChainState.ext <;>
            simp only [TrChainState.cast, trChainAfterVec, dite_eq_right (show l1 + l2 ≠ 0 by omega),
              dite_eq_right hm, trChainTip, b1]
          omega
      · dsimp only [trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [st1, TrChainState.cast, trStateUpd_ne _ htk]
    refine sliceSpecJ_congrSched (sched₁ := spliceSchedJ b1 (rawPtSpecToJ .stage jV2StageTag.node ∘ slotFixedSched P s base (st .stage).trTip)
      (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched P (s + 1) m b1 (b1 - 1))) ?_ (fun j _ hhi => by
      dsimp only [Function.comp_apply, spliceSchedJ, b1, l1]
      change (if j < base + slotFixedLen P s then _ else _) =
        rawPtSpecToJ .stage jV2StageTag.node (spliceSched (base + slotFixedLen P s)
          (slotFixedSched P s base (st .stage).trTip)
          (spliceSched (base + slotFixedLen P s + slotsFixedLen P (s + 1) m)
            (slotsFixedSched P (s + 1) m (base + slotFixedLen P s) (base + slotFixedLen P s - 1))
            (fun _ => RawPtSpec.absorb 0)) j)
      unfold spliceSched
      by_cases h1j : j < base + slotFixedLen P s
      · rw [ite_eq_left h1j, ite_eq_left h1j]
      · have h2j : j < base + slotFixedLen P s + slotsFixedLen P (s + 1) m := by
          unfold slotsFixedLen at hhi; omega
        rw [ite_eq_right h1j, ite_eq_right h1j, ite_eq_left h2j])
    unfold ownedSlotsFixedProg
    refine SliceSpecJ.seq (len₂ := l2) (nT₂ := l2) (nL₂ := 0) (nN₂ := 0)
      (stOut₂ := trStateCast (by dsimp only [b1, l1, l2]; unfold slotsFixedLen; omega) (trStateUpd st .stage (trChainAfterVec base (st .stage) (l1 + l2))))
      h1 (fun r => ?_) (fun _ hf => False.elim hf) rfl le_rfl (by omega) (by omega)
      (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
      (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    have htipEq : (trChainAfterVec b1 (st1 .stage) l2).trTip = (trChainAfterVec base (st .stage) (l1 + l2)).trTip := by
      by_cases hm : l2 = 0
      · simp only [trChainAfterVec, dite_eq_left hm, dite_eq_right (show l1 + l2 ≠ 0 by omega),
          htip1_val, trChainTip, b1]; omega
      · simp only [trChainAfterVec, dite_eq_right hm, dite_eq_right (show l1 + l2 ≠ 0 by omega),
          trChainTip, b1]; omega
    cases hr1 : r.1 with
    | none =>
      have h2 := ownedSlotsSliceSpecJ hL20 depS cs P elog sel D prepared stage beta gamma alpha
        m (s + 1) b1 false { cur with tr := r.2 } st1 htip1 hnoPos1
      rw [htip1_val] at h2
      refine sliceSpecJ_congrSched (h2.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rest =>
        retSliceSpecJ ((none : Option (List SlotProof × SlotCursor)), rest.2) (b1 + l2)
          (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) l2))
          (fun _ v => rest.2.state = v (trChainAfterVec b1 (st1 .stage) l2).trTip ∧
            ∀ sps cur', rest.1 = some (sps, cur') → cur'.tr = rest.2)
          (fun _ v res => res.2.state = v (trChainAfterVec base (st .stage) (l1 + l2)).trTip ∧
            ∀ sps cur', res.1 = some (sps, cur') → cur'.tr = res.2)
          (fun _ _ hrest => ⟨by rw [← htipEq]; exact hrest.1, fun _ _ h => by cases h⟩)
          (fun _ => .absorb .stage 0))
        (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
        (fun tk' => by rw [hstEnd]; dsimp only [trStateCast, trStateKeep, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
        (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr))
        (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
    | some p =>
      obtain ⟨sp, cur'⟩ := p
      have h2 := ownedSlotsSliceSpecJ hL20 depS cs P elog sel D prepared stage beta gamma alpha
        m (s + 1) b1 true cur' st1 htip1 hnoPos1
      rw [htip1_val] at h2
      refine sliceSpecJ_congrSched (h2.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rest => by
          cases hro : rest.1 with
          | none =>
            exact retSliceSpecJ ((none : Option (List SlotProof × SlotCursor)), rest.2)
              (b1 + l2) (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) l2))
              (fun _ v => rest.2.state = v (trChainAfterVec b1 (st1 .stage) l2).trTip ∧
                ∀ (sps : List SlotProof) (cur'' : SlotCursor), none = some (sps, cur'') → cur''.tr = rest.2)
              (fun _ v res => res.2.state = v (trChainAfterVec base (st .stage) (l1 + l2)).trTip ∧
                ∀ sps cur'', res.1 = some (sps, cur'') → cur''.tr = res.2)
              (fun _ _ hrest => ⟨by rw [← htipEq]; exact hrest.1, fun _ _ h => by cases h⟩)
              (fun _ => .absorb .stage 0)
          | some q =>
            obtain ⟨sps0, cur0⟩ := q
            exact retSliceSpecJ (some (sp :: sps0, cur0), rest.2)
              (b1 + l2) (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) l2))
              (fun _ v => rest.2.state = v (trChainAfterVec b1 (st1 .stage) l2).trTip ∧
                ∀ (sps : List SlotProof) (cur'' : SlotCursor), some (sps0, cur0) = some (sps, cur'') → cur''.tr = rest.2)
              (fun _ v res => res.2.state = v (trChainAfterVec base (st .stage) (l1 + l2)).trTip ∧
                ∀ sps cur'', res.1 = some (sps, cur'') → cur''.tr = res.2)
              (fun _ _ hrest => ⟨by rw [← htipEq]; exact hrest.1, fun sps cur'' h => by cases h; exact hrest.2 sps0 cur0 rfl⟩)
              (fun _ => .absorb .stage 0))
        (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
        (fun tk' => by rw [hstEnd]; dsimp only [trStateCast, trStateKeep, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
        (fun _ h => by rcases h with h | h <;> exact h)
        (fun _ _ hp => by rw [hp.2.2 sp cur' rfl]; exact hp.2.1)
        (fun _ _ _ _ hr => hr))
        (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

end OwnedSlots

/-! ## 5. Shared Endpoint Opening Phase (`openMAHFixedProg`) -/

section OpenMAH

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

def openMAHFixedLen (S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH nQ : ℕ) : ℕ :=
  zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA nQ +
    openingAuditFixedLen nClaimsH rowsH nGroupsH nQ

def openMAHFixedSched (S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH nQ base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + zkBMaskFixedLen S
  let b2 := b1 + openingAuditFixedLen nClaimsA rowsA nGroupsA nQ
  spliceSchedJ b1 (rawPtSpecToJ .stage jV2StageTag.node ∘ zkBMaskFixedSched S base tip) <|
  spliceSchedJ b2 (rawPtSpecToJ .stage jV2StageTag.node ∘ openingAuditFixedSched nClaimsA rowsA nGroupsA nQ b1 (b1 - 1)) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ openingAuditFixedSched nClaimsH rowsH nGroupsH nQ b2 (b2 - 1))

/-- Shared fixed-schedule `M + A + H` opening phase for IN-C and OUT-C (`zkBMaskFixedProg` + `openingAuditFixedProg` A + H). -/
noncomputable def openMAHFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (active : Bool) (st : SlotCursor) :
    PProg (QB Lq) Dig (Option OwnedEndpoints.Opened × Tr) :=
  let fs := st.acc.fs ++ st.acc.hostFs
  let mOk := active && decide (fs.length = nF)
  let aOk := mOk && !(outStage && !st.acc.claims.out.isEmpty)
  let clH := st.acc.claims.h ++ [logup]
  (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij mOk M S treeM fs st.tr).andThen fun rM =>
  (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA treeA
      aOk (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM.2).andThen fun rA =>
  (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH treeH
      rA.1.isSome (openingHdrOk gH prm.logCols clH) clH rA.2).andThen fun rH =>
  .ret (match rA.1, rH.1 with
        | some a, some h => some ⟨rM.1, a, h, rM.2, rA.2, rH.2⟩
        | _, _ => none, rH.2)

theorem openMAHSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (stCur : SlotCursor)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    let len := openMAHFixedLen S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH prm.nQ
    SliceSpecJ Lq depS cs
      (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
        gA gH M TA TH treeM treeA treeH nF outStage logup active stCur)
      base len len 0 0
      st (trStateUpd st .stage (trChainTip base len (by unfold len openMAHFixedLen zkBMaskFixedLen; omega)))
      (fun _ => False) (openMAHFixedSched S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH prm.nQ base (st .stage).trTip)
      (fun _ v => stCur.tr.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) := by
  intro len
  let lM := zkBMaskFixedLen S
  let lA := openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ
  let lH := openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ
  let b1 := base + lM
  let b2 := b1 + lA
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base lM (by unfold lM zkBMaskFixedLen; omega))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 lA (by unfold lA openingAuditFixedLen; omega))
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len openMAHFixedLen zkBMaskFixedLen; omega))
  unfold openMAHFixedProg openMAHFixedSched
  let fs := stCur.acc.fs ++ stCur.acc.hostFs
  let mOk := active && decide (fs.length = nF)
  let aOk := mOk && !(outStage && !stCur.acc.claims.out.isEmpty)
  have h1 := zkBMaskSliceSpecJ hL20 depS cs U hbij mOk M S treeM fs stCur.tr base st htip hnoPos
  refine SliceSpecJ.seq (len₂ := lA + lH) (nT₂ := lA + lH) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len, openMAHFixedLen, lM, lA, lH]; omega) stEnd) h1
    (fun rM => ?_) (fun _ hf => False.elim hf)
    (show lM + (lA + lH) = len by dsimp only [len, openMAHFixedLen, lM, lA, lH]; omega)
    (show lM + (lA + lH) ≤ len by dsimp only [len, openMAHFixedLen, lM, lA, lH]; omega)
    (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h2 := openingAuditSliceSpecJ hL20 depS cs prm depth nClaimsA rowsA nGroupsA gA TA treeA aOk
    (openingHdrOk gA prm.logCols stCur.acc.claims.a) stCur.acc.claims.a rM.2 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h2
  refine SliceSpecJ.seq (len₂ := lH) (nT₂ := lH) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len, openMAHFixedLen, lM, lA, lH]; omega) stEnd) h2
    (fun rA => ?_) (fun _ hf => False.elim hf) rfl le_rfl (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have h3 := openingAuditSliceSpecJ hL20 depS cs prm depth nClaimsH rowsH nGroupsH gH TH treeH
    rA.1.isSome (openingHdrOk gH prm.logCols (stCur.acc.claims.h ++ [logup])) (stCur.acc.claims.h ++ [logup])
    rA.2 b2 st2 htip2 hnoPos2
  rw [htip2_val] at h3
  refine sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rH =>
    retSliceSpecJ
      ((match rA.1, rH.1 with
        | some a, some h => some (⟨rM.1, a, h, rM.2, rA.2, rH.2⟩ : OwnedEndpoints.Opened)
        | _, _ => none), rH.2)
      (b2 + lH) (trStateUpd st2 .stage (trChainTip b2 lH (by unfold lH openingAuditFixedLen; omega)))
      (fun _ v => rH.2.state = v (b2 + lH - 1))
      (fun _ v res => res.2.state = v (base + len - 1))
      (fun _ _ hr => by rw [show base + len - 1 = b2 + lH - 1 by dsimp only [len, openMAHFixedLen, b2, b1, lM, lA, lH]; omega]; exact hr)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩; simp only [trChainTip, len, openMAHFixedLen, b2, b1, lM, lA, lH]; omega
      · simp only [stEnd, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

end OpenMAH

/-! ## 6. Zero-Query Pure Frame Encoders (`packCandidate`-Based) -/

section PureEncoders

theorem packR_ok_eq_packCandidate {lr : LeafRule} (H : HIn → Dig) (tag : MTag)
    (D : Columns) (root : Dig) (native compact : List UInt8)
    (h : packR lr H tag D root native = .ok compact) :
    packCandidate D native = .ok compact := by
  unfold packR at h; dsimp only [Bind.bind, Except.bind] at h
  cases hpc : packCandidate D native with
  | error e => rw [hpc] at h; cases h
  | ok c =>
    rw [hpc] at h; dsimp only at h
    cases hex : LeafRuleProver.expandR lr H tag D root c with
    | error e => rw [hex] at h; cases h
    | ok expanded =>
      rw [hex] at h; dsimp only at h
      by_cases he : expanded = native
      · rw [ite_eq_left he] at h; cases h; rfl
      · rw [ite_eq_right he] at h; cases h

def packMaskPure (g : Geom) (opening : Block.MaskOpening) : Except String (List UInt8) := do
  let extent ← retainedMaskExtent g
  if (opening.columns.flatMap encColumn).length ≠ extent then .error "native opening length" else
  let compact ← packCandidate (maskColumns g) (opening.columns.flatMap encColumn)
  if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
  pure (encFp2s opening.q ++ encFp2s opening.prox ++ leBytes 4 compact.length ++ compact)

theorem packMaskR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag) (g : Geom)
    (root : Dig) (opening : Block.MaskOpening) (bytes : List UInt8)
    (h : packMaskR lr H tag g root opening = .ok bytes) :
    packMaskPure g opening = .ok bytes := by
  unfold packMaskR at h; unfold packMaskPure
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases he : retainedMaskExtent g with
  | error e => rw [he] at h; cases h
  | ok extent =>
    rw [he] at h; dsimp only at h ⊢
    by_cases hlen : (opening.columns.flatMap encColumn).length ≠ extent
    · rw [ite_eq_left hlen] at h; cases h
    · rw [ite_eq_right hlen] at h ⊢
      cases hp : packR lr H tag (maskColumns g) root (opening.columns.flatMap encColumn) with
      | error e => rw [hp] at h; cases h
      | ok compact =>
        rw [hp] at h; rw [packR_ok_eq_packCandidate H tag _ root _ compact hp]
        exact h

def encodeBlockJPure (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) :
    Except String (List UInt8) := do
  let limit ← jLimit g blocks (k.val + 1) rev2 blockTowerCap
  if (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true then
    .error "joint compact block opening shape"
  else
    let mask ← packMaskPure g f.maskOpen
    ebPost k f binding start endTag limit mask

theorem encodeInstalledJBlockR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag)
    (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) (bytes : List UInt8)
    (h : encodeInstalledJBlockR lr H tag g rev2 k f binding start endTag = .ok bytes) :
    encodeBlockJPure g rev2 k f binding start endTag = .ok bytes := by
  unfold encodeInstalledJBlockR at h; unfold encodeBlockJPure ebPost
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases hl : jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rw [hl] at h; cases h
  | ok limit =>
    rw [hl] at h; dsimp only at h ⊢
    by_cases hv : (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true
    · rw [ite_eq_left hv] at h; cases h
    · rw [ite_eq_right hv] at h ⊢
      cases hm : packMaskR lr H tag g f.maskRoot f.maskOpen with
      | error e => rw [hm] at h; cases h
      | ok mask =>
        rw [hm] at h; rw [packMaskR_ok_eq_pure H tag g f.maskRoot f.maskOpen mask hm]
        exact h

def groupPackPure (d : Group) (ordinary : List UInt8) : Except String (List UInt8) := do
  let (p, _) ← gpPre d ordinary
  let compact ← packCandidate d.columns p.2
  if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
  pure (p.1 ++ leBytes 4 compact.length ++ compact)

theorem groupPackR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag) (d : Group)
    (ordinary bytes : List UInt8) (h : groupPackR lr H tag d ordinary = .ok bytes) :
    groupPackPure d ordinary = .ok bytes := by
  unfold groupPackR at h; unfold groupPackPure gpPre
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases hb : groupBound d with
  | error e => rw [hb] at h; cases h
  | ok extent =>
    rw [hb] at h; dsimp only at h ⊢
    cases ht : ZK60.J.Run.jTake d.clear ordinary with
    | error e => rw [ht] at h; cases h
    | ok p =>
      rw [ht] at h; dsimp only at h ⊢
      by_cases hn : p.2.length ≠ extent
      · rw [ite_eq_left hn] at h; cases h
      · rw [ite_eq_right hn] at h ⊢
        cases hr : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth p.2 with
        | error e => rw [hr] at h; cases h
        | ok fr =>
          rw [hr] at h; dsimp only at h ⊢
          cases hp : packR lr H tag d.columns _ p.2 with
          | error e => rw [hp] at h; cases h
          | ok compact =>
            rw [hp] at h; rw [packR_ok_eq_packCandidate H tag d.columns _ p.2 compact hp]
            exact h

def writeGroupsPure (g : StageGeom) : List ℕ → List UInt8 → Except String (List UInt8 × List UInt8)
  | [], raw => .ok ([], raw)
  | i :: rest, raw => do
    let (d, plain, after) ← wgPre g i raw
    let compact ← groupPackPure d plain
    let r ← writeGroupsPure g rest after
    pure (compact ++ r.1, r.2)

theorem writeGroupsR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag) (g : StageGeom) :
    ∀ (is : List ℕ) (raw : List UInt8) (res : List UInt8 × List UInt8),
      writeGroupsR lr H tag g is raw = .ok res → writeGroupsPure g is raw = .ok res
  | [], _, _, h => h
  | i :: rest, raw, res, h => by
    unfold writeGroupsR at h; unfold writeGroupsPure wgPre
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    cases hg : groupAt g i with
    | none => rw [hg] at h; cases h
    | some d =>
      rw [hg] at h; dsimp only at h ⊢
      cases hb : groupBound d with
      | error e => rw [hb] at h; cases h
      | ok extent =>
        rw [hb] at h; dsimp only at h ⊢
        cases ht : ZK60.J.Run.jTake (d.clear + extent) raw with
        | error e => rw [ht] at h; cases h
        | ok p =>
          rw [ht] at h; dsimp only at h ⊢
          cases hp : groupPackR lr H tag d p.1 with
          | error e => rw [hp] at h; cases h
          | ok compact =>
            rw [hp] at h; rw [groupPackR_ok_eq_pure H tag d p.1 compact hp]
            dsimp only at h ⊢
            cases hw : writeGroupsR lr H tag g rest p.2 with
            | error e => rw [hw] at h; cases h
            | ok r =>
              rw [hw] at h; rw [writeGroupsR_ok_eq_pure H tag g rest p.2 r hw]
              exact h

def encodeInJPure (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) :
    Except String (List UInt8) := do
  let (header, body, afterBody) ← eiPre g s binding start endTag
  let pk ← writeGroupsPure g [0, 1, 2, 3] afterBody
  eiPost g root header body pk

theorem encodeInstalledJInR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag)
    (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) (bytes : List UInt8)
    (h : encodeInstalledJInR lr H tag g s root binding start endTag = .ok bytes) :
    encodeInJPure g s root binding start endTag = .ok bytes := by
  unfold encodeInstalledJInR at h; unfold encodeInJPure eiPre eiPost
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  by_cases h1 : (!InWire.jInWireGeomOk g) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h ⊢
    cases hv : InWire.validateStageWireShape g s with
    | error e => rw [hv] at h; cases h
    | ok _ =>
      rw [hv] at h; dsimp only at h ⊢
      by_cases hlen : (encStage g binding start s endTag).length ≠ g.len
      · rw [ite_eq_left hlen] at h; cases h
      · rw [ite_eq_right hlen] at h ⊢
        cases hth : ZK60.J.Run.jTake ZK60.J.Blk.runHeader (encStage g binding start s endTag) with
        | error e => rw [hth] at h; cases h
        | ok ph =>
          rw [hth] at h; dsimp only at h ⊢
          cases htb : ZK60.J.Run.jTake (InWire.jInWirePrefix g - ZK60.J.Blk.runHeader) ph.2 with
          | error e => rw [htb] at h; cases h
          | ok pb =>
            rw [htb] at h; dsimp only at h ⊢
            cases hw : writeGroupsR lr H tag g [0, 1, 2, 3] pb.2 with
            | error e => rw [hw] at h; cases h
            | ok pk =>
              rw [hw] at h; rw [writeGroupsR_ok_eq_pure H tag g [0, 1, 2, 3] pb.2 pk hw]
              exact h

def packOutPure (g : StageGeom) (i : ℕ) (ordinary : List UInt8) : Except String (List UInt8) := do
  let (d, head, native) ← poPre g i ordinary
  let compact ← packCandidate d native
  if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
  pure (head ++ leBytes 4 compact.length ++ compact)

theorem packOutR_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag)
    (g : StageGeom) (i : ℕ) (ordinary bytes : List UInt8)
    (h : packOutR lr H tag g i ordinary = .ok bytes) :
    packOutPure g i ordinary = .ok bytes := by
  unfold packOutR at h; unfold packOutPure poPre
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases hc : outColumns g i with
  | none => rw [hc] at h; cases h
  | some d =>
    rw [hc] at h; dsimp only at h ⊢
    cases he : jOutColumnsLimit d.count d.rows d.depth with
    | error e => rw [he] at h; cases h
    | ok extent =>
      rw [he] at h; dsimp only at h ⊢
      rcases i with _ | _ | _ <;>
        (simp only at h ⊢
         cases ht : nativeTake _ ordinary with
         | error e => rw [ht] at h; cases h
         | ok p =>
           rw [ht] at h; dsimp only at h ⊢
           by_cases hn : p.2.length ≠ extent
           · rw [ite_eq_left hn] at h; cases h
           · rw [ite_eq_right hn] at h ⊢
             cases hnr : LeafRuleProver.nativeRootR lr H tag d p.2 with
             | error e => rw [hnr] at h; cases h
             | ok root =>
               rw [hnr] at h; dsimp only at h
               cases hp : packR lr H tag d root p.2 with
               | error e => rw [hp] at h; cases h
               | ok compact =>
                 rw [hp] at h; dsimp only at h ⊢
                 rw [packR_ok_eq_packCandidate H tag d root p.2 compact hp]
                 exact h)

def encodeJOutPure (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8)
    (binding start endTag : Dig) : Except String (List UInt8) :=
  encodeInstalledJOut g J (packOutPure g) s jointBytes binding start endTag

theorem encodeInstalledJOut_ok_eq_pure {lr : LeafRule} (H : HIn → Dig) (tag : MTag)
    (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8)
    (binding start endTag : Dig) (bytes : List UInt8)
    (h : encodeInstalledJOut g J (packOutR lr H tag g) s jointBytes binding start endTag = .ok bytes) :
    encodeJOutPure g J s jointBytes binding start endTag = .ok bytes := by
  unfold encodeJOutPure; unfold encodeInstalledJOut at h ⊢
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  by_cases h1 : (!jOutWireGeomOk g) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : (s.bRoot.isSome || !s.closes.isEmpty) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h ⊢
      by_cases h3 : jointBytes.length ≠ ZK60.B6b.TowerExec.jointWireLen J
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h ⊢
        by_cases h4 : (encStage g binding start s endTag).length ≠ g.len
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h ⊢
          cases hl : ZK60.J.Run.jTake (jOutWirePrefix g) (encStage g binding start s endTag) with
          | error e => rw [hl] at h; cases h
          | ok leading =>
            rw [hl] at h; dsimp only at h ⊢
            cases hm : ZK60.J.Run.jTake g.g.maskLen leading.2 with
            | error e => rw [hm] at h; cases h
            | ok m =>
              rw [hm] at h; dsimp only at h ⊢
              cases hcm : packOutR lr H tag g 0 m.1 with
              | error e => rw [hcm] at h; cases h
              | ok cm =>
                rw [hcm] at h; rw [packOutR_ok_eq_pure H tag g 0 m.1 cm hcm]
                dsimp only at h ⊢
                cases ha : ZK60.J.Run.jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
                | error e => rw [ha] at h; cases h
                | ok a =>
                  rw [ha] at h; dsimp only at h ⊢
                  cases hca : packOutR lr H tag g 1 a.1 with
                  | error e => rw [hca] at h; cases h
                  | ok ca =>
                    rw [hca] at h; rw [packOutR_ok_eq_pure H tag g 1 a.1 ca hca]
                    dsimp only at h ⊢
                    cases hh : ZK60.J.Run.jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
                    | error e => rw [hh] at h; cases h
                    | ok hb =>
                      rw [hh] at h; dsimp only at h ⊢
                      cases hch : packOutR lr H tag g 2 hb.1 with
                      | error e => rw [hch] at h; cases h
                      | ok ch =>
                        rw [hch] at h; rw [packOutR_ok_eq_pure H tag g 2 hb.1 ch hch]
                        exact h

end PureEncoders

/-! ## 7. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

theorem b1StageOps_fixture :
    openMAHFixedLen 4 10 41 3 10 76 4 256 = 351 ∧
    openMAHFixedLen 4 10 41 3 10 76 4 256 ≠ openMAHFixedLen 8 10 76 16 10 38 5 256 ∧
    (withAns (PProg.ret (7 : ℕ) : PProg (QB (2 ^ 20)) Dig ℕ) 0 (fun _ => zeroDig)).run (fun _ => zeroDig) =
      (7, fun _ => zeroDig) := by
  refine ⟨by decide, by decide, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = openMAHFixedLen 4 10 41 3 10 76 4 256
  honestAccepts n := n = 351 ∧ n ≠ openMAHFixedLen 8 10 76 16 10 38 5 256

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨openMAHFixedLen 4 10 41 3 10 76 4 256, rfl, b1StageOps_fixture.1, b1StageOps_fixture.2.1⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1StageOps
