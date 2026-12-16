/-
Route (b1), D110, piece [D], `D2`: the code functionals of each of the 28 segments, read from the segment geometry
alone, so the deployed public half of `ZkSD2Pub` needs only the drawn values.

* `slotKindOf`, **`specBP s`**: block parameters carrying ONLY segment `s`'s geometry (slot `t` has `n t + 1`
  variables and degree `d t` of `shdP_L2Spec s`, kind `shdSegKind s t`); every other field is inert. The code's
  functional formula (`slotAcc`'s, the premise `hFsTerms` of `slotAcc_codeFuns_hW_hlay`) reads a block's parameters
  only through its slot kinds and shapes, so this carrier gives the formula of every block whose slot kinds and
  shapes are the segment's (`specBP_kind`, `specBP_slotShape`).
* `specDfs s ν`: slot definitions carrying only the hosted lists (`shdSegHosts ν s t`, coefficients through `ofK`);
  `specDfs_hosted`, from `shdSegHosts_lt` (a hosted slot precedes its host, at every segment).
* `specTerms s ν cs rhos`, `specFs`: the code's functional terms at drawn slot challenges `cs` and sumcheck
  challenges `rhos`, each functional with value `0` (the opening's public data reads the terms only); `specFs_terms`.
* **`CodeFsAt.spec`**: `CodeFsAt s ν (toK ∘ cs) (vecK ∘ rhos)` from `slotAcc_codeFuns_hW_hlay`; its only premise is
  the sumcheck challenge count per slot.
* **`SegPub.spec`**: the deployed public half from drawn values alone: `cs` (canonical and not zero, the code's
  refusal `slotProve`: `(slotC ..).isZero`), `rhos` (of the slot's variable count), `θ`, `rs`, `idx`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the all-ones slot challenges and all-zero sumcheck challenges of the
OUT-C segment, `SegPub.spec` exists and its weights vanish at every pad position; failure control
(`nonVacuity_discriminates`): the zero word is refused (`isZero` is `true`), so it cannot be a slot challenge.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Pub
import ZK60Formal.HonestShieldU1ZKProgHelpers

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Code

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.ZKLinks ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU shdP_hbij)
open ZK60.Exec.Slot.W16R2 (Kind kindOf hostsOf nSlots)
open ZK60.Exec.Block (BlockParams SlotDef SlotKind)
open ZK60.HonestClassify (ofK toK_ofK)
open ZK60.ZKHonest (w16Hosts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub

/-! ## 1. The geometry carrier -/

/-- The block verifier's slot kind of a segment slot kind. -/
def slotKindOf : Kind → SlotKind
  | .standalone => .standalone
  | .priv => .priv
  | .host => .host

/-- **Block parameters carrying only segment `s`'s slot geometry**: slot `t` is `(n t + 1, 0, d t)` with kind
`shdSegKind s t`; no other field is read below. -/
def specBP (s : Fin 28) : BlockParams where
  geom := ⟨List.ofFn (fun t : Fin (shdSegNS s) => ((shdP_L2Spec s).n t + 1, 0, (shdP_L2Spec s).d t)), [], 0, 0, 0, 0,
    0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
  logCols := 0
  endpointLogN := 0
  aRows := 0
  hRows := 0
  aPath := 0
  hPath := 0
  maskPath := 0
  preChecks := .ok ()
  kind := fun i => if h : i < shdSegNS s then slotKindOf (shdSegKind s ⟨i, h⟩) else .priv
  name := fun _ => ""
  draws := fun _ => 0
  define := fun _ _ _ => .error ""
  nFunctionals := 0
  logupSumClaim := ⟨[], Fp2.zero⟩
  maskVerify := fun _ _ _ _ _ => .error ""
  checkOpening := fun _ _ _ _ => .error ""
  pcsVerify := fun _ _ _ _ _ _ => .error ""

theorem specBP_kind (s : Fin 28) (t : Fin (shdSegNS s)) :
    (specBP s).kind t.val = match shdSegKind s t with
      | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host := by
  show (if h : t.val < shdSegNS s then slotKindOf (shdSegKind s ⟨t.val, h⟩) else .priv) = _
  rw [dite_eq_left t.isLt, Fin.eta]
  cases shdSegKind s t <;> rfl

theorem specBP_slotShape (s : Fin 28) (t : Fin (shdSegNS s)) :
    Exec.Block.slotShape (specBP s) t.val = ((shdP_L2Spec s).n t + 1, 0, (shdP_L2Spec s).d t) := by
  show (List.ofFn (fun t : Fin (shdSegNS s) => ((shdP_L2Spec s).n t + 1, 0, (shdP_L2Spec s).d t))).getD t.val
    (0, 0, 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left t.isLt, Option.getD_some]

/-! ## 2. Hosted lists -/

private theorem hostsOf_lt : ∀ t : Fin nSlots, ∀ j ∈ hostsOf t.val, j < t.val := by decide

private theorem w16Hosts_lt (ν : Fin nSlots → ℕ → shdP_K) (t : Fin nSlots) :
    ∀ q ∈ w16Hosts ν t, q.1.val < t.val := by
  intro q hq
  obtain ⟨j, hj, hjq⟩ := List.mem_filterMap.mp hq
  by_cases h : j < nSlots
  · rw [dite_eq_left h] at hjq
    have hq1 : q.1 = ⟨j, h⟩ := (congrArg Prod.fst (Option.some.inj hjq)).symm
    rw [hq1]
    exact hostsOf_lt t j hj
  · rw [dite_eq_right h] at hjq
    cases hjq

private theorem outcHosts_lt (a b : shdP_K) (t : Fin 8) : ∀ q ∈ outcHosts a b t, q.1.val < t.val := by
  intro q hq
  fin_cases t <;> simp only [outcHosts, List.mem_singleton, List.not_mem_nil] at hq <;> subst hq <;> simp

/-- **A hosted slot precedes its host**, at every segment. -/
theorem shdSegHosts_lt (ν : ShdHostCoeffs shdP_K) (s : Fin 28) (t : Fin (shdSegNS s)) :
    ∀ p ∈ shdSegHosts ν s t, p.1.val < t.val := by
  intro p hp
  by_cases h0 : s.val = 0
  · simp only [shdSegHosts, dite_eq_left h0] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [incHosts, List.not_mem_nil] at hq
  · by_cases h27 : s.val = 27
    · simp only [shdSegHosts, dite_eq_right h0, dite_eq_left h27] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact outcHosts_lt _ _ _ q hq
    · simp only [shdSegHosts, dite_eq_right h0, dite_eq_right h27] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact w16Hosts_lt _ _ q hq

/-- **Slot definitions carrying only the hosted lists** (coefficients through the canonical word `ofK`). -/
noncomputable def specDfs (s : Fin 28) (ν : ShdHostCoeffs shdP_K) : Fin (shdSegNS s) → SlotDef :=
  fun t => ⟨[], fun _ => Fp2.zero, (shdSegHosts ν s t).map (fun p => (p.1.val, ofK shdP_U shdP_hbij p.2))⟩

theorem specDfs_hosted (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (t : Fin (shdSegNS s)) (_ : shdSegKind s t = .host) :
    (specDfs s ν t).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))
        = (shdSegHosts ν s t).map (fun p => (p.1.val, p.2))
      ∧ ∀ hk ∈ (specDfs s ν t).hosted, hk.1 < t.val := by
  refine ⟨?_, fun hk hk_mem => ?_⟩
  · show ((shdSegHosts ν s t).map (fun p => (p.1.val, ofK shdP_U shdP_hbij p.2))).map
        (fun hk => (hk.1, hk.2.toK shdP_U)) = _
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show (p.1.val, (ofK shdP_U shdP_hbij p.2).toK shdP_U) = (p.1.val, p.2)
    rw [toK_ofK]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk_mem
    exact shdSegHosts_lt ν s t p hp

/-! ## 3. The code's functional terms -/

/-- **The code's functional terms** of segment `s` at drawn slot challenges `cs` and sumcheck challenges `rhos`
(`slotAcc`'s formula at the geometry carrier and the hosted lists). -/
noncomputable def specTerms (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2) : List (List (ℕ × List Fp2)) :=
  (List.finRange (shdSegNS s)).flatMap (fun t =>
      let nd := Exec.Block.slotShape (specBP s) t.val
      let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (cs t))
      let ev := [(t.val, Cfs.evalWeights (rhos t) nd.2.2)]
      match (specBP s).kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev])
    ++ (List.finRange (shdSegNS s)).filterMap (fun t =>
      let nd := Exec.Block.slotShape (specBP s) t.val
      let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (cs t))
      match (specBP s).kind t.val with
      | .host =>
        some ((t.val, sw) :: (specDfs s ν t).hosted.map fun hk =>
          (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape (specBP s) hk.1).1
              + (Exec.Block.slotShape (specBP s) hk.1).2.1) (Exec.Block.slotShape (specBP s) hk.1).2.2).map
            (fun w => w.mul (hk.2.mul (if h : hk.1 < shdSegNS s then cs ⟨hk.1, h⟩ else Fp2.zero)).neg)))
      | _ => none)

/-- The code's functionals at those terms, each with value `0`. -/
noncomputable def specFs (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2) : List Exec.Block.MaskFunctional :=
  (specTerms s ν cs rhos).map (fun ts => ⟨ts, Fp2.zero⟩)

theorem specFs_terms (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2) :
    (specFs s ν cs rhos).map Exec.Block.MaskFunctional.terms = specTerms s ν cs rhos := by
  rw [specFs, List.map_map]
  exact List.map_id _

/-- **The code functionals of segment `s` at drawn challenges**, from `slotAcc_codeFuns_hW_hlay` at the geometry
carrier. -/
noncomputable def CodeFsAt.spec (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2) (hrhoLen : ∀ t, (rhos t).length = (shdP_L2Spec s).n t + 1) :
    CodeFsAt s ν (fun t => (cs t).toK shdP_U) (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhos t)) :=
  CodeFsAt.ofSlotAcc s (specBP s) ν (specBP_kind s)
    (fun t => by rw [specBP_slotShape]; exact ⟨rfl, rfl⟩)
    (ZK60.HonestShieldU1.shdU1_L2_slotN_lt_64 s) cs rhos hrhoLen (specDfs s ν) (specDfs_hosted s ν) (specFs s ν cs rhos)
    (specFs_terms s ν cs rhos)

theorem CodeFsAt.spec_fs (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2) (hrhoLen : ∀ t, (rhos t).length = (shdP_L2Spec s).n t + 1) :
    (CodeFsAt.spec s ν cs rhos hrhoLen).fs = specFs s ν cs rhos := rfl

/-! ## 4. The deployed public half from drawn values -/

theorem slotC_toK_ne_zero {a : Fp2} (hcan : a.Canon) (hnz : a.isZero = false) : a.toK shdP_U ≠ 0 := by
  intro h0
  have ha0 : a = Fp2.zero :=
    Fp2.toK_injective shdP_U shdP_hU hcan Fp2.canon_zero (h0.trans (Fp2.toK_zero shdP_U).symm)
  rw [ha0] at hnz
  cases hnz

/-- **The deployed public half of segment `s` from the drawn values**: slot challenges `cs` (canonical, not zero),
sumcheck challenges `rhos`, the mask opener's `θ`, its row coefficients `rs` and its `256` drawn column indices. -/
noncomputable def SegPub.spec {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (cs : Fin (shdSegNS s) → Fp2)
    (hcs : ∀ t, (cs t).Canon ∧ (cs t).isZero = false) (rhos : Fin (shdSegNS s) → List Fp2)
    (hrhoLen : ∀ t, (rhos t).length = (shdP_L2Spec s).n t + 1) (θ : Fp2) (rs : List Fp2)
    (idx : Fin 256 → Fin 4096) : SegPub s ν :=
  SegPub.ofCode (fun t => (cs t).toK shdP_U) (fun t => slotC_toK_ne_zero (hcs t).1 (hcs t).2)
    (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhos t)) (CodeFsAt.spec s ν cs rhos hrhoLen) θ rs idx

theorem SegPub.spec_P {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (cs : Fin (shdSegNS s) → Fp2)
    (hcs : ∀ t, (cs t).Canon ∧ (cs t).isZero = false) (rhos : Fin (shdSegNS s) → List Fp2)
    (hrhoLen : ∀ t, (rhos t).length = (shdP_L2Spec s).n t + 1) (θ : Fp2) (rs : List Fp2)
    (idx : Fin 256 → Fin 4096) :
    (SegPub.spec (ν := ν) cs hcs rhos hrhoLen θ rs idx).P = mPub256 s (specFs s ν cs rhos) θ rs idx := rfl

/-! ## 5. Non-vacuity -/

/-- The OUT-C segment. -/
def sOut : Fin 28 := ⟨27, by decide⟩

/-- Premise: slot challenges `1` (canonical, not zero) and sumcheck challenges `0` of the right counts at the OUT-C
segment; honest: the deployed public half exists there and its weights vanish at every pad position. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (shdSegNS sOut) → Fp2
  premises cs := ∀ t, (cs t).Canon ∧ (cs t).isZero = false
  honestAccepts cs := ∀ (h : ∀ t, (cs t).Canon ∧ (cs t).isZero = false) (t : Fin (shdSegNS sOut)) (l : Fin 256),
    let P := (SegPub.spec (ν := ⟨fun _ _ _ => 0, 1, 1⟩) cs h
      (fun t => List.replicate ((shdP_L2Spec sOut).n t + 1) Fp2.zero) (fun _ => List.length_replicate ..)
      Fp2.one [] (fun _ => 0)).P
    P.Wre t (P.π t l) = 0 ∧ P.Wim t (P.π t l) = 0

private theorem one_isZero : Fp2.one.isZero = false := by decide

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => Fp2.one, fun _ => ⟨Fp2.canon_one, one_isZero⟩, fun h t l =>
    (SegPub.spec (ν := ⟨fun _ _ _ => 0, 1, 1⟩) (fun _ => Fp2.one) h
      (fun t => List.replicate ((shdP_L2Spec sOut).n t + 1) Fp2.zero) (fun _ => List.length_replicate ..)
      Fp2.one [] (fun _ => 0)).hW t l⟩

/-- **Failure control**: the zero word is refused as a slot challenge (`isZero` is `true`). -/
theorem nonVacuity_discriminates : ¬ (Fp2.zero.Canon ∧ Fp2.zero.isZero = false) := by
  intro h
  have : Fp2.zero.isZero = true := by decide
  rw [this] at h
  exact Bool.noConfusion h.2

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Code
