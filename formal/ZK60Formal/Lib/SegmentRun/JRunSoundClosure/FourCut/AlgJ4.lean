/-
D102 step 7, lane J7 closure, the installed per-block instance's ports, part 1: **`hvR` and `hvH` on J's accepting
outcomes at the four-cut instance** (`JcBlk4N.hvR`, `JcBlk4N.hvH` in their exact field forms).

The existing `alg_hvR` / `alg_hvH` (`BlockAlgFinal.lean`) are stated on the older `AccT` (the legacy `BlockAcc` slot
loop, `A : OC … (List Op × Core)`). Their algebra is generic; only the entry point changes. On J the slot loop is the
`slotsLoop` that `JAccW` carries on J's header (`jHdr`), and `JAccW` has no `CoreCanon`/`CoreShape` (they come from the
frame decoder: `hdec`, discharged at installed J by `RunBlk4.jcDec_inst`). This file:
* `jcLoop_fns`: J's slot loop from the empty record list exposes every slot's functionals (`SlotFns`; the loop part of
  `blockSlots_fns`);
* `jcUnmask_of_fns`: `unmask_slots` from those functionals (its proof, with `blockSlots_fns` replaced by its result);
* `JcSlotsDef`, `jcSlotsDef_of`: every verified slot has a definition and is a host exactly when its hosted list is
  nonempty, on `JAccW` alone (the hypothesis `hslots` of the U1 hosts' named identities, `formAt_hosts_u1_raw`);
* `jcAccTJ_unmask`, `jcSchedVan_of_form`, `jcAlg_hvR`, `jcAlg_hvH`: `accT_unmask`, `schedVan_of_form`, `alg_hvR`,
  `alg_hvH` on `AccTJ`, with the decoder's `CoreCanon ∧ CoreShape` as the one added premise;
* **`jcHvR4`**, **`jcHvH4`**: `JcBlk4N.hvR` (at `nR := 4`, `DR := w16r2DR P (algSp …)`) and `JcBlk4N.hvH` (at
  `nH := 1`, `DH := w16r2DH P spH`) on `AccTJ4`, for an instance whose slot polynomials are masked
  (`hF4 : bi.F4 cu c4 jr rt = maskedF U (R cu rt) P (Poly4 cu c4 jr rt)`), with the hosts' (helpers') named identities
  as an adversary-free premise on `JcSlotsDef` (the form `formAt_hosts_u1_raw` proves).

Added premises, each strictly weaker than the field it serves and named: `hdec` (the decoder's guarantee, the same
premise `jrel_bound4` takes), `hF4` (the instance's definition of `F4`), `hlin`, `hN` (the unmasking's, as in
`alg_hvR`), `hform`/`hformH` (adversary-free named identities; no outcome or acceptance in them).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty slot loop accepts with no record (`jcLoop_nil`), `JcSlotsDef`
holds of the empty record list (`jcSlotsDef_nil`), and the failure fixture `jcLoop_nil_not_one`: the empty loop never
returns a record (so `jcLoop_fns`'s length equation is not vacuous).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
import ZK60Formal.BlockAlgFinal
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Circuit (gP GF)

/-! ## 1. J's slot loop, with every slot's functionals -/

section Fns

/-- **J's slot loop from the empty record list, with every slot's functionals** (the loop part of `blockSlots_fns`). -/
theorem jcLoop_fns (H : HIn → Dig) (P : BlockParams) (b g a : Fp2) (sps : List SlotProof) (t : Tr)
    (rs : List SlotRec) (acc : Acc) (t4 : Tr) (h : slotsLoop H P b g a [] 0 sps {} t = .ok (rs, acc, t4)) :
    rs.length = sps.length ∧ ∀ k sp r, sps[k]? = some sp → rs[k]? = some r →
      SlotFns P k (histOf b g a (rs.take k)) (rs.take k) sp r acc := by
  obtain ⟨-, -, rs', hrs', hlen, hall⟩ := slotsLoop_fns H P b g a sps [] 0 {} t rs acc t4 rfl rfl h
  simp only [List.nil_append] at hrs'
  subst hrs'
  refine ⟨hlen, fun k sp r hsp hr => ?_⟩
  have := hall k sp r hsp hr
  simpa using this

/-- **Every verified slot has a definition and is a host exactly when it hosts**: the hypothesis `hslots` of the
hosts' named identities, as a predicate of an outcome's records. -/
def JcSlotsDef (P : BlockParams) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) : Prop :=
  ∀ j r, rs[j]? = some r → ∃ df, P.define j (histOf bga.1 bga.2.1 bga.2.2 (rs.take j)) r.draws = .ok df
    ∧ (P.kind j = SlotKind.host ↔ df.hosted ≠ [])

variable {L : ℕ}

/-- **`JcSlotsDef` on J's acceptance with its W16R2 slot run** (no decoder premise). -/
theorem jcSlotsDef_of {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k hdrLen G out bga rs acc) : JcSlotsDef J.P bga rs := by
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, hall⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  intro j r hr
  have hk : j < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨sp, hsp⟩ : ∃ sp, out.2.slots[j]? = some sp :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hk)⟩
  obtain ⟨df, hdf, -, -, -, hkind, -, -⟩ := hall j sp r hsp hr
  exact ⟨df, hdf, hkind⟩

end Fns

/-! ## 2. The unmasking on J's acceptance -/

section K

variable {K : Type} [Field K] [Algebra GF K]

/-- **The CFS unmasking from the slots' functionals** (`unmask_slots` with its slot-loop premise replaced by
`blockSlots_fns`'s conclusion; the proof is `unmask_slots`'s). -/
theorem jcUnmask_of_fns (U : K) (hU : U ^ 2 = algebraMap GF K 7) (P : BlockParams) (core : Core)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (hlen : rs.length = core.slots.length)
    (hall : ∀ k sp r, core.slots[k]? = some sp → rs[k]? = some r →
      SlotFns P k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)) (rs.take k) sp r acc)
    (hcan : CoreCanon core)
    (ms : List (ℕ × List Fp2) → K) (R : ℕ → ℕ → K) (Wd : ℕ) (hlin : MLin U ms R Wd)
    (hm : MTrue U ms (acc.fs ++ acc.hostFs)) (Sp : ℕ → K)
    (hcl : ∀ k r, rs[k]? = some r → r.claimed.toK U = Sp k + r.c.toK U * mdot U R Wd (k, swk P k))
    (k : ℕ) (r : SlotRec) (hr : rs[k]? = some r) (df : SlotDef)
    (hdf : P.define k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)) r.draws = .ok df) :
    (P.kind k = SlotKind.standalone → Sp k = 0)
    ∧ (P.kind k = SlotKind.host → (∀ hk ∈ df.hosted, P.kind hk.1 ≠ SlotKind.host) →
        Sp k = (df.hosted.map (fun hk => hk.2.toK U * Sp hk.1)).sum) := by
  have hk : k < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨sp, hsp⟩ : ∃ sp, core.slots[k]? = some sp :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hk)⟩
  obtain ⟨df', hdf', -, hhs, hsc, hkind, hstd, hhost⟩ := hall k sp r hsp hr
  have hdd : df' = df := by
    rw [hdf] at hdf'
    exact (Except.ok.inj hdf').symm
  rw [hdd] at hhs hkind hhost
  have hspc : sp.scalar.Canon := (hcan.1 sp (List.mem_of_getElem? hsp)).1
  obtain ⟨hlt, hcs⟩ := hostedSum_spec U hU _ _ _ _ hspc hhs
  refine ⟨fun hst => ?_, fun hho hpriv => ?_⟩
  · have hne : df.hosted = [] := by
      by_contra hne
      have := hkind.mpr hne
      rw [hst] at this
      cases this
    have hΓ := hm _ (List.mem_append_left _ (hstd hst))
    rw [hlin] at hΓ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hΓ
    rw [mdot_scale U hU] at hΓ
    rw [hne] at hcs
    simp only [List.map_nil, List.sum_nil, add_zero] at hcs
    have h1 := hcl k r hr
    rw [hcs] at h1
    linear_combination -h1 - hΓ
  · have hΓ := hm _ (List.mem_append_right _ (hhost hho))
    rw [hlin] at hΓ
    simp only [List.map_cons, List.sum_cons] at hΓ
    have hterm : (df.hosted.map (fun hk => (hk.1, (swk P hk.1).map (fun w => w.mul
        (hk.2.mul (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero)).neg)))).map (mdot U R Wd)
        = df.hosted.map (fun hk => -(hk.2.toK U * (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero).toK U)
          * mdot U R Wd (hk.1, swk P hk.1)) := by
      rw [List.map_map]
      refine List.map_congr_left (fun hk _ => ?_)
      simp only [Function.comp]
      rw [mdot_scale U hU, Fp2.toK_neg U _ (Fp2.canon_mul _ _), Fp2.toK_mul U hU]
    rw [mdot_scale U hU, hterm] at hΓ
    have hsub : ∀ hk ∈ df.hosted, ((rs.take k).map SlotRec.scalar).getD hk.1 Fp2.zero
        = ((rs.take k).map SlotRec.claimed).getD hk.1 Fp2.zero := by
      intro hk hmem
      have hlt' := hlt hk hmem
      rw [List.length_map, List.length_take] at hlt'
      have hh : hk.1 < k := lt_of_lt_of_le hlt' (min_le_left _ _)
      have hhr : hk.1 < rs.length := lt_of_lt_of_le hlt' (min_le_right _ _)
      obtain ⟨sph, hsph⟩ : ∃ sp, core.slots[hk.1]? = some sp :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hhr)⟩
      have hrh : rs[hk.1]? = some rs[hk.1] := List.getElem?_eq_getElem hhr
      obtain ⟨dfh, -, -, hhsh, hsch, hkindh, -, -⟩ := hall hk.1 sph rs[hk.1] hsph hrh
      have hne : dfh.hosted = [] := by
        by_contra hne
        exact hpriv hk hmem (hkindh.mpr hne)
      rw [hne] at hhsh
      simp only [hostedSum, Except.ok.injEq] at hhsh
      have e1 : ((rs.take k).map SlotRec.scalar).getD hk.1 Fp2.zero = rs[hk.1].scalar := by
        rw [getD_eq_get _ _ _ (by simp; omega)]
        simp
      have e2 : ((rs.take k).map SlotRec.claimed).getD hk.1 Fp2.zero = rs[hk.1].claimed := by
        rw [getD_eq_get _ _ _ (by simp; omega)]
        simp
      rw [e1, e2, hsch]
      exact hhsh
    have hcl2 : ∀ hk ∈ df.hosted, (((rs.take k).map SlotRec.claimed).getD hk.1 Fp2.zero).toK U
        = Sp hk.1 + (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero).toK U * mdot U R Wd (hk.1, swk P hk.1) := by
      intro hk hmem
      have hlt' := hlt hk hmem
      rw [List.length_map, List.length_take] at hlt'
      have hh : hk.1 < k := lt_of_lt_of_le hlt' (min_le_left _ _)
      have hhr : hk.1 < rs.length := lt_of_lt_of_le hlt' (min_le_right _ _)
      have e1 : ((rs.take k).map SlotRec.claimed).getD hk.1 Fp2.zero = rs[hk.1].claimed := by
        rw [getD_eq_get _ _ _ (by simp; omega)]
        simp
      have e2 : ((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero = rs[hk.1].c := by
        rw [getD_eq_get _ _ _ (by simp; omega)]
        simp
      rw [e1, e2]
      exact hcl hk.1 rs[hk.1] (List.getElem?_eq_getElem hhr)
    have hcs' : r.claimed.toK U = sp.scalar.toK U + (df.hosted.map (fun hk => hk.2.toK U
        * (Sp hk.1 + (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero).toK U * mdot U R Wd (hk.1, swk P hk.1)))).sum := by
      rw [hcs]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun hk hmem => ?_)
      rw [hsub hk hmem, hcl2 hk hmem]
    have h1 := hcl k r hr
    rw [hcs'] at h1
    have hsplit : ∀ l : List (ℕ × Fp2), (l.map (fun hk => hk.2.toK U * Sp hk.1)).sum
        = (l.map (fun hk => hk.2.toK U * (Sp hk.1 + (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero).toK U
            * mdot U R Wd (hk.1, swk P hk.1)))).sum
          + (l.map (fun hk => -(hk.2.toK U * (((rs.take k).map SlotRec.c).getD hk.1 Fp2.zero).toK U)
            * mdot U R Wd (hk.1, swk P hk.1))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsplit]
    linear_combination -h1 - hΓ

variable {L : ℕ} {SrcC FP : Type}

/-- **The unmasking on J's accepting outcome** (`accT_unmask` on `AccTJ`; the decoder's `CoreCanon ∧ CoreShape` is the
one added premise, since `JAccW` does not carry them). -/
theorem jcAccTJ_unmask (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ U key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G bga
      rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (k : ℕ) (r : SlotRec) (hr : rs[k]? = some r) :
    ∃ df, J.P.define k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)) r.draws = .ok df
      ∧ (J.P.kind k = SlotKind.standalone →
          spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k = 0)
      ∧ (J.P.kind k = SlotKind.host → (∀ hk ∈ df.hosted, J.P.kind hk.1 ≠ SlotKind.host) →
          spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k
            = (df.hosted.map (fun hk => hk.2.toK U
                * spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs hk.1)).sum) := by
  obtain ⟨hw, ho, hcl⟩ := hT
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, hall⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  have hk : k < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨sp, hsp⟩ : ∃ sp, (A.run G).2.slots[k]? = some sp :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hk)⟩
  obtain ⟨df, hdf, -⟩ := hall k sp r hsp hr
  refine ⟨df, hdf, ?_⟩
  have hclS : ∀ j r', rs[j]? = some r' → r'.claimed.toK U
      = spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs j
        + r'.c.toK U * mdot U (R (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) Wd (j, swk J.P j) := by
    intro j r' hr'
    have hj : j < J.P.geom.slots.length := by
      rw [← hcs.2.1, ← hlen]
      exact (List.getElem?_eq_some_iff.mp hr').1
    obtain ⟨h0, h64, hW⟩ := hN j hj
    exact claimed_unmasked U hU hbij _ Wd J.P _ bga rs j r' hr' h0 h64 hW (hcl j r' hr')
  exact jcUnmask_of_fns U hU J.P (A.run G).2 bga rs acc hlen hall hcs.1 _ _ Wd (hlin _ _) ho.2.1
    (fun j => spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs j) hclS k r hr df hdf

/-- **A schedule whose slots meet their named identities vanishes on J's accepting outcome** (`schedVan_of_form`). -/
theorem jcSchedVan_of_form (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ U key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G bga
      rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (D : DefSched K L J.P)
    (hform : ∀ k ∈ D.ks, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (D.Φ (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k) :
    SchedVan U J.P D (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs := by
  intro k hk r hr
  obtain ⟨df, hdf, hst, hho⟩ := jcAccTJ_unmask U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN A G
    bga rs acc hT hcs k r hr
  rcases hform k hk r df hr hdf with ⟨hks, hΦ⟩ | ⟨hkh, hpriv, hΦ⟩
  · rw [hΦ]
    exact hst hks
  · rw [hΦ, hho hkh hpriv, sub_self]

/-- **`hvR` for the certified polynomials `algSp` on J's accepting outcome** (`alg_hvR` on `AccTJ`). -/
theorem jcAlg_hvR [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (sh : AlgShape J.P) (dt : AlgData K L sh) (hcard : 78 < Fintype.card K)
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ U key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G bga
      rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hform : ∀ k ∈ algHosts, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (fun k h => (algSp U sh dt hcard 0 (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) k h).Φ) bga rs k) :
    ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR J.P (algSp U sh dt hcard) j) (cutsOf key domain hs hL A G)
        (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (w16r2DR J.P (algSp U sh dt hcard) i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga
        rs := by
  intro i hi hprev
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl
  · have hv := jcSchedVan_of_form U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN A G bga rs acc hT
      hcs (schedOf J.P algHosts (algSp U sh dt hcard 0) (fun _ => 80)) hform
    intro k hk r hr
    have hk' : k ∈ w16r2RelKs 0 := hk
    simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv 2 (show 2 ∈ algHosts by decide) r hr
    · rfl
    · exact hv 14 (show 14 ∈ algHosts by decide) r hr
    · exact hv 15 (show 15 ∈ algHosts by decide) r hr
    · exact hv 16 (show 16 ∈ algHosts by decide) r hr
    · exact hv 17 (show 17 ∈ algHosts by decide) r hr
    · exact hv 18 (show 18 ∈ algHosts by decide) r hr
    · rfl
    · rfl
  · exact algSp_van1 U sh dt hcard _ _ bga rs (hprev 0 (by norm_num))
  · exact algSp_van2 U sh dt hcard _ _ bga rs (hprev 1 (by norm_num))
  · exact algSp_van3 U sh dt hcard _ _ bga rs (hprev 1 (by norm_num))

/-- **`hvH` for helper polynomials that meet their named identities, on J's accepting outcome** (`alg_hvH`). -/
theorem jcAlg_hvH (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut)
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (J.P.draws k))
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ U key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G bga
      rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hformH : ∀ k ∈ w16r2RelKs 0, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (fun k h => (spH (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) k h).Φ) bga rs k) :
    SchedVan U J.P (w16r2DH J.P spH 0) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs :=
  jcSchedVan_of_form U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN A G bga rs acc hT hcs
    (w16r2DH J.P spH 0) hformH

end K

/-! ## 3. `JcBlk4N.hvR` and `JcBlk4N.hvH` on `AccTJ4` -/

section Four

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- An accepting four-cut outcome is an accepting J outcome with the masked polynomials read at `G`'s fourth cut. -/
theorem jcAccTJ4_masked (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ4 U key domain hs hL k bi G bga rs acc) :
    AccTJ U key domain hs hL bi.jp k bi.hdrLen
      (fun cu rt => maskedF U (R cu rt) bi.jp.P
        (Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
      (bi.atG key domain hs hL G).csX bi.msX bi.A G bga rs acc := by
  obtain ⟨hw, ho, hcl⟩ := hT
  refine ⟨hw, ho, fun j r hr => ?_⟩
  have h := hcl j r hr
  change r.claimed.toK U = cubeSum (bi.F4 (cutsOf key domain hs hL bi.A G)
    (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) (rootsOf (bi.A.run G).2) j (seenOf bga rs j)) at h
  rw [hF4] at h
  exact h

/-- **`JcBlk4N.hvR` at `nR := 4`, `DR := w16r2DR P (algSp …)`**, in the field's exact form, for an instance whose
slot polynomials are masked (`hF4`), from the decoder's guarantee (`hdec`) and the hosts' named identities as an
adversary-free fact of the slot definitions (`hform`, the form of `formAt_hosts_u1_raw`). -/
theorem jcHvR4 [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (sh : AlgShape bi.jp.P) (dt : AlgData K L sh) (hcard : 78 < Fintype.card K)
    (hform : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ algHosts,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (algSp U sh dt hcard 0 cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR bi.jp.P (algSp U sh dt hcard) j) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (w16r2DR bi.jp.P (algSp U sh dt hcard) i) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT
  have hT' := jcAccTJ4_masked U key domain hs hL k bi R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvR U hU hbij key domain hs hL bi.jp k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A sh
    dt hcard G bga rs acc hT' (hdec G hT.1.1)
    (hform _ _ _ _ bga rs (jcSlotsDef_of key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hT.1))

/-- **`JcBlk4N.hvH` at `nH := 1`, `DH := w16r2DH P spH`**, in the field's exact form (`w16r2DH` reads no index). -/
theorem jcHvH4 (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (spH : Cuts3 L → RootsO → (j : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (bi.jp.P.draws j))
    (hformH : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ w16r2RelKs 0,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (spH cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < 1 →
      (∀ j, j < i → SchedGd (w16r2DH bi.jp.P spH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
        rs) →
      SchedVan U bi.jp.P (w16r2DH bi.jp.P spH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT i _ _
  have hT' := jcAccTJ4_masked U key domain hs hL k bi R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvH U hU hbij key domain hs hL bi.jp k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A spH
    G bga rs acc hT' (hdec G hT.1.1)
    (hformH _ _ _ _ bga rs (jcSlotsDef_of key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hT.1))

end Four

/-! ## Non-vacuity -/

section NonVac

/-- The empty slot loop accepts with no record. -/
theorem jcLoop_nil (H : HIn → Dig) (P : BlockParams) (b g a : Fp2) (t : Tr) :
    slotsLoop H P b g a [] 0 [] {} t = .ok ([], {}, t) := by
  simp only [slotsLoop]

/-- **Failure fixture**: the empty slot loop never returns a record. -/
theorem jcLoop_nil_not_one (H : HIn → Dig) (P : BlockParams) (b g a : Fp2) (t : Tr) (r : SlotRec) (acc : Acc)
    (t' : Tr) : slotsLoop H P b g a [] 0 [] {} t ≠ .ok ([r], acc, t') := by
  rw [jcLoop_nil]
  intro h
  simp at h

/-- `JcSlotsDef` holds of the empty record list. -/
theorem jcSlotsDef_nil (P : BlockParams) (bga : Fp2 × Fp2 × Fp2) : JcSlotsDef P bga [] := by
  intro j r hr
  simp at hr

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (H : HIn → Dig) (P : BlockParams) (b g a : Fp2) (t : Tr),
      slotsLoop H P b g a [] 0 [] {} t = .ok ([], {}, t))
    ∧ (∀ (H : HIn → Dig) (P : BlockParams) (b g a : Fp2) (t : Tr) (r : SlotRec) (acc : Acc) (t' : Tr),
      slotsLoop H P b g a [] 0 [] {} t ≠ .ok ([r], acc, t'))
    ∧ (∀ (P : BlockParams) (bga : Fp2 × Fp2 × Fp2), JcSlotsDef P bga [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, jcLoop_nil, jcLoop_nil_not_one, jcSlotsDef_nil⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
