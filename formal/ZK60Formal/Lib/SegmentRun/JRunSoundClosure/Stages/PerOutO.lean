/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 1 for OUT-C (profile J, `w16b6j-dev-v1`): **OUT-C's
per-outcome facts from the opening facts and the census, outside the opening and slot events.**

At a transcript `τ` with a reading of OUT-C (header `hdr0`, core `core0`) whose slot phase leaves the accumulator
`accW`, over a log `Lg`:
* **`jcspd_outc_trueAt`**: W16R2's `StgTrueAt` for OUT-C (reader `vdWout` of the constant family `fun _ => Vo`, claims at
  `stgCsv … csIO`, `M` at `stgMsv`) from OUT-C's opening facts (`OpenEv.JcsOpenOutOk`: the `A` / `H` claims and the `M`
  functionals), the census's `B_out` half (`hinp`: every `.inp` claim of `accW` true under `csIO` at every view of
  `hdr0 ++ rest`; J's `JStageIOV` supplies it) and the verifier's refusal of `.out` claims (`hout`, `jOutcVerify_ok`).
  Every other reading of `τ` has the same header and accumulator (`RdUniq.jcsu_rd_unique`, `jcsu_acc_eq`), which is
  what joins the census (a fact about the run's own accumulator) to `StgTrueAt` (a fact about every reading).
* **`jcspd_outc_defAt`**: `StgDefAtV` at W16R2's real `ΦO` (`sshΦO`) from `StgTrueAt`, `StgMAt` and the slot start
  `StgSlotStartAt` at the real slot polynomial `stgFstO` (outside `RunSl.jcsf_sl_bound`'s event,
  `jcsf_slotStart_of`), by W16R2's `ssh_defAtV` as in `ssh_hDO` (unchanged).
* **`jcspd_outc_termAt`**: `StgTermAtV` at `stgFstO` (the conjunct `jcsf_sl_bound`'s event carries) from `StgTrueAt`, by
  W16R2's `stgFR_termAt` (unchanged; OUT-C's define polynomials are canonical, `stg_hpolyOut`).
* `jcspd_ioo_value`: J's OUT-C IO semantics `jCsIOO` reads a claim's functional only (`hIOv` of `jcspd_outc_termAt`).

No new premise beyond the named opening facts (`JcsOpenOutOk`, the J7 opening lane's `εOutOpen` event) and the census.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): OUT-C's opening facts and `StgTrueAt` hold at the transcript with no
reading (the empty one), and `jCsIOO` is `0` off `.inp` while its `.inp` value is `ioSem`'s (no claim value read).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq
import ZK60Formal.RunStgShieldInst
import ZK60Formal.RunStgShieldClaims
import ZK60Formal.RunStgAlgHost
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV)
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenOutOk jcsoe_ok_nil jcsoe_noRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq (jcsu_rd_unique jcsu_acc_eq)

section Facts

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S `StgTrueAt` FROM ITS OPENING FACTS AND THE CENSUS.** -/
theorem jcspd_outc_trueAt (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hok : JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg τ)
    (hdr0 : List Op) (core0 : Block.Core) (ch0 : List Fp2) (rs0 : List Block.SlotRec)
    (h0 : StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr0 core0 ch0 rs0)
    (accW : Block.Acc) (t4 : Tr)
    (hW : StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga core0
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok (ch0, rs0, accW, t4))
    (hout : accW.claims.out = [])
    (hinp : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
      csIO (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr0 ++ rest))) .inp c = c.value.toK U) :
    StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ := by
  refine ssh_trueAt_of_split U key domain _ 2 hdrLen OutcV.bga _ _ _ _ G Lg τ
    (ssh_readO key domain (fun _ => Vo) Vo.bp hdrLen n0 _ G Lg τ rfl hgt) ?_ hok.2.1
  refine ssh_claimsAt_of_split U key domain _ 2 hdrLen OutcV.bga _ _ G Lg τ
    (fun hdr core ch rs hrd acc t' hacc k q hq => hok.1 hdr core ch rs hrd acc t' hacc k q hq) ?_
  intro hdr core ch rs hrd acc t' hacc k q hq
  have hh := (jcsu_rd_unique key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ (fun _ => hgt) hdr core ch rs hdr0
    core0 ch0 rs0 hrd h0).1
  obtain ⟨-, hacc'⟩ := jcsu_acc_eq key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ (fun _ => hgt) hdr core ch rs
    hdr0 core0 ch0 rs0 hrd h0 acc accW t' t4 hacc hW
  subst hacc'
  subst hh
  refine ⟨fun z hz => ?_, fun z hz => by rw [hout] at hz; cases hz⟩
  have e := hinp (StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k)
    ++ Block.slotPreOps Vo.bp k q) z hz
  simp only [List.append_assoc] at e ⊢
  exact e

/-- **OUT-C'S `StgDefAtV` AT THE REAL `ΦO`** from `StgTrueAt`, `StgMAt` and the slot start at the real slot polynomial
(W16R2's `ssh_hDO`'s last step, unchanged). -/
theorem jcspd_outc_defAt (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hd : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hhost : ∀ k hist dr df, Vo.bp.define k hist dr = .ok df →
      df.hosted = (stgHostOut P0 k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0) absOf
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ)
    (hM : StgMAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    StgDefAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen lc h Q e rA rH csIO) G Lg τ :=
  ssh_defAtV U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen _ (stgHostOut P0) _ _ _
    (stgRv U tag h64 S (hdrLen + 3)) (stgMsv U tag h64 S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
    (fun _ => hd) (fun _ => hhost) (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩)
    (stgMsv_mlin U tag h64 S (hdrLen + 3)) (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout (fun _ => Vo) n0 _ (by omega))
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inr (ssh_hostAt_of_M U key domain _ 2 hdrLen OutcV.bga _ _ G Lg τ hM))

/-- **OUT-C'S `StgTermAtV` AT THE REAL SLOT POLYNOMIAL** from `StgTrueAt` (W16R2's `stgFR_termAt`, unchanged). -/
theorem jcspd_outc_termAt (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 Vo.bp) (hd : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hIOv : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2), csIO v cm { z with value := a } = csIO v cm z)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    StgTermAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ :=
  stgFR_termAt U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf _
    (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3))
    (stgRv U tag h64 S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hd) hN
    (fun _ => stg_hpolyOut (fun (_ : Unit) (_ : ℕ) => Vo) () 0)
    (stgCsv_value U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO hIOv)
    (fun v => stgMsv_mlin U tag h64 S (hdrLen + 3) v) htrue

/-- J's OUT-C IO semantics reads a claim's functional only. -/
theorem jcspd_ioo_value (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (U : K) : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2),
      jCsIOO U ev xJ pos v cm { z with value := a } = jCsIOO U ev xJ pos v cm z := by
  intro v cm z a
  cases cm <;> rfl

end Facts

/-! ## Non-vacuity -/

section NonVac

theorem jcspd_true_nil (Vo : OutcV) (G : QB 64 → Dig) (csIO : StgVw 64 → Block.Cm → Block.ZClaim → GF)
    (domain : List UInt8) (absOf : QB 64 → Option (List UInt8)) :
    StgTrueAt (0 : GF) none domain (fun _ => Vo.bp) 2 0 OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take 0)).bp)
      (stgCsv (0 : GF) MTag.legacy le_rfl 0 0 0 0 0 0 0 (0 + 4 + 2) csIO) (stgMsv (0 : GF) MTag.legacy le_rfl 0 (0 + 3))
      G [] [] := by
  intro hdr core ch rs hrd
  exact absurd hrd (jcsoe_noRd none domain _ _ _ _ G hdr core ch rs)

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV) (G : QB 64 → Dig),
    JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G [] []
  honestAccepts _ := ∀ (Vo : OutcV) (G : QB 64 → Dig) (csIO : StgVw 64 → Block.Cm → Block.ZClaim → GF)
    (domain : List UInt8) (absOf : QB 64 → Option (List UInt8)),
    StgTrueAt (0 : GF) none domain (fun _ => Vo.bp) 2 0 OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take 0)).bp)
      (stgCsv (0 : GF) MTag.legacy le_rfl 0 0 0 0 0 0 0 (0 + 4 + 2) csIO) (stgMsv (0 : GF) MTag.legacy le_rfl 0 (0 + 3))
      G [] []

theorem jcspd_ok_nil (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV) (G : QB 64 → Dig) :
    JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G [] [] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hdr core ch rs hrd <;>
    exact absurd hrd (jcsoe_noRd none domain _ _ _ _ G hdr core ch rs)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcspd_ok_nil, jcspd_true_nil⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO
