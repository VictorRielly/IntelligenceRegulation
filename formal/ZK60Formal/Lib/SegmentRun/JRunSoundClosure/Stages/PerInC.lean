/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 2, first piece (profile J, `w16b6j-dev-v1`): **IN-C's
per-slot IO claims (`StgClaimsIOS`, the IO part of W16R2's `StgTrueAtC`) at every reading, from the input endpoint's
opening facts and the census.**

* **`jcspi_ios`**: at a transcript `τ` with a reading of IN-C (header `hdr0`, core `core0`, challenges `ch0`, records
  `rs0`) whose slot loop at the code's widths (`stSlotsLoop … incElog …`, J's `IncV.slots`) accepts with the records `rs0`
  and the accumulator `accW`: every slot's IO claims, built at the code's width, are true at every reading of `τ`:
  the `.inp` ones (the input endpoint's) by the opening facts' `StgClaimsEpS` (`OpenEv.JcsOpenInOk`'s second conjunct),
  the `.out` ones (`B_in`'s) because each is a claim of `accW` (`ssh_stSlotsLoop_mem`), true at every view of
  `hdr0 ++ rest` (`hout`, the census's `B_in` half, `JStageIOV`). Every reading has the trace reading's header,
  challenges, records and slot proofs (`RdUniq.jcsu_rd_unique`, `jcsu_acc_eq`).
  This replaces W16R2's route through `rsAccInc` (`ssh_iosOfIOC`), whose accumulator is the run's, by the reading's own.

* **`jcspi_inc_trueAtC`**: W16R2's `StgTrueAtC` for IN-C (`ssh_trueAtC_of_split`: the reader `ssh_readI` of the constant
  family, the `A`/`H` claims and `M` from `JcsOpenInOk`'s `JcsOpenOk`, the IO claims by `jcspi_ios`; premise `hcI`: the
  IO semantics' `.inp` is the endpoint's functional, `rfl` at `jCsIOI … endpointClaim`).
* **`jcspi_inc_defAt`**: `StgDefAtV` at W16R2's real `ΦI` (`sshΦIC`) from the slot start at `stgFstIC` and
  `StgTrueAtC` (`ssh_defAtVC`, as in `ssh_hDIC`; IN-C hosts nothing).
* **`jcspi_inc_termAt`**: `StgTermAtV` at `stgFstIC` from `StgTrueAtC` (`stgFR_termAtC`; premise `hIOv`: the IO
  semantics reads a claim's functional only).

* `jcspi_inc_zero`: at a reading whose drawing define states are alive, `sshΦIC` vanishes at every draw at `τ`'s view
  (`hz1`/`hz2` of `InCSat.jcsi_inc_qt`).
* **`jcspi_inc_lkAt`**: `StgLkAtV` at J's IN-C LogUp predicate `jcsi_ΛI` from SIC_QZC's / SIC_TZC's conclusions and the
  two sum facts (`ShdIncSumAt`) at the readings (J twin of W16R2's `shd_hLI_of_rd_w16`, at `jcsiDataK` / `jcsiLay`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `StgClaimsIOS` holds at the transcript with no reading (the empty one),
and the `.out` truth hypothesis is met by an accumulator with no `.out` claim.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq
import ZK60Formal.RunStgShieldIOTie
import ZK60Formal.RunStgShieldTrue
import ZK60Formal.RunStgShieldDefC
import ZK60Formal.RunStgAlgHost
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ
import ZK60Formal.RunStgShieldLuK
import ZK60Formal.RunStgShieldIncJoin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV incHeadDraws incCtx incElog)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (StgClaimsEpS jcsoe_noRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq (jcsu_rd_unique jcsu_acc_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.StageX ZK60.TokenRun
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.StageV (IncPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiDataK jcsiLay jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ (jcsf_vwLoc_dataK jcsf_vwLoc_ΦIC)

section Ios

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C'S PER-SLOT IO CLAIMS AT EVERY READING** from the endpoint's opening facts (`.inp`) and the census (`.out`). -/
theorem jcspi_ios (U : K) (key : Option Dig) (domain : List UInt8) (Vi : IncV) (hdrLen : ℕ)
    (absOf : QB L → Option (List UInt8)) (elogv : StgVw L → ℕ → ℕ)
    (hel : ∀ v k, elogv v k = incElog Vi.pub Vi.geo.bLogN k)
    (csv : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hep : StgClaimsEpS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun v _ z => csv v .inp z) G Lg τ)
    (hdr0 : List Op) (core0 : Block.Core) (ch0 : List Fp2) (rs0 : List Block.SlotRec)
    (h0 : StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr0 core0 ch0 rs0)
    (accW : Block.Acc) (t4 : Tr)
    (hloop : StageV.stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub ch0)) (incElog Vi.pub Vi.geo.bLogN) Fp2.zero
      Fp2.zero Fp2.zero [] 0 core0.slots {} (Vi.slotT (liftH G) core0
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0)) = .ok (rs0, accW, t4))
    (hout : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      csv (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr0 ++ rest))) .out c
        = c.value.toK U) :
    StgClaimsIOS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      absOf elogv csv G Lg τ := by
  intro hdr core ch rs hrd k q hq r df hr hdf q' hq' hio
  obtain ⟨c1, z1⟩ := q'
  cases c1 with
  | a => rcases hio with h | h <;> cases h
  | h => rcases hio with h | h <;> cases h
  | inp =>
    have hq'' : (Block.Cm.inp, z1) ∈ Block.slotClaimList (StageV.atLog (Vi.bp (incCtx Vi.pub ch))
        (incElog Vi.pub Vi.geo.bLogN k)) r.rho r.es q.terms df.tabs 0 := by
      rw [← hel (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k)
          ++ Block.slotPreOps (Vi.bp (incCtx Vi.pub ch)) k q))) k]
      exact hq'
    exact hep hdr core ch rs hrd k q hq r df hr hdf (Block.Cm.inp, z1) hq'' rfl
  | out =>
    obtain ⟨hh, hc, hsl, -, -, -⟩ := jcsu_rd_unique key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hgt hdr core ch rs hdr0 core0 ch0 rs0 hrd h0
    obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
    obtain ⟨acc0, t0', hacc0⟩ := h0.2.2.2.2.1
    obtain ⟨hrs, -⟩ := jcsu_acc_eq key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hgt hdr core ch rs hdr0 core0 ch0 rs0 hrd h0 acc acc0 t' t0' hacc
      hacc0
    subst hh
    subst hc
    subst hrs
    obtain ⟨-, rs', hrs', hall⟩ := StageV.ssh_stSlotsLoop_mem (liftH G) _ _ _ _ _ core0.slots [] 0 {} _ rs accW t4
      hloop
    rw [List.nil_append] at hrs'
    subst hrs'
    have hq0 : core0.slots[k]? = some q := by rw [← hsl]; exact hq
    obtain ⟨df', hdf', hmem⟩ := hall k q r hq0 hr
    rw [Nat.zero_add, List.nil_append] at hdf'
    rw [Nat.zero_add] at hmem
    have hdd : (Except.ok df' : Except String Block.SlotDef) = .ok df := hdf'.symm.trans hdf
    cases hdd
    have hq'' : (Block.Cm.out, z1) ∈ Block.slotClaimList (StageV.atLog (Vi.bp (incCtx Vi.pub ch))
        (incElog Vi.pub Vi.geo.bLogN k)) r.rho r.es q.terms df.tabs 0 := by
      rw [← hel (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k)
          ++ Block.slotPreOps (Vi.bp (incCtx Vi.pub ch)) k q))) k]
      exact hq'
    have hz : z1 ∈ accW.claims.out := hmem (Block.Cm.out, z1) hq''
    have e := hout (StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
      ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k)
      ++ Block.slotPreOps (Vi.bp (incCtx Vi.pub ch)) k q) z1 hz
    simp only [List.append_assoc] at e ⊢
    exact e

/-- **IN-C'S `StgTrueAtC` FROM ITS OPENING FACTS AND THE CENSUS** (W16R2's split `ssh_trueAtC_of_split`: the reader of
the constant family, `ssh_readI`; the `A`/`H` claims and `M` from `JcsOpenOk`; the IO claims by `jcspi_ios`). -/
theorem jcspi_inc_trueAtC (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (hcI : ∀ v z, csIO v .inp z = endpointClaim tag L h64 key domain hs hL U v z)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hok : OpenEv.JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen lc h Q e rA rH S G Lg τ)
    (hdr0 : List Op) (core0 : Block.Core) (ch0 : List Fp2) (rs0 : List Block.SlotRec)
    (h0 : StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr0 core0 ch0 rs0)
    (accW : Block.Acc) (t4 : Tr)
    (hloop : StageV.stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub ch0)) (incElog Vi.pub Vi.geo.bLogN) Fp2.zero
      Fp2.zero Fp2.zero [] 0 core0.slots {} (Vi.slotT (liftH G) core0
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0)) = .ok (rs0, accW, t4))
    (hout : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      csIO (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr0 ++ rest))) .out c = c.value.toK U) :
    StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ := by
  refine ssh_trueAtC_of_split U key domain _ 15 hdrLen _ _ _ _ _ _ G Lg τ
    (ssh_readI key domain (fun _ : Unit => Vi) Vi (fun _ => rfl) () 15 hdrLen n0 _ _ G Lg τ)
    (fun hdr core ch rs hrd acc t' hacc k q hq => hok.1.1 hdr core ch rs hrd acc t' hacc k q hq) ?_ hok.1.2.1
  refine jcspi_ios U key domain Vi hdrLen _ _ (fun _ _ => rfl) _ G Lg τ hgt ?_ hdr0 core0 ch0 rs0 h0 accW t4 hloop hout
  intro hdr core ch rs hrd k q hq r df hr hdf q' hq' hio
  have e := hok.2 hdr core ch rs hrd k q hq r df hr hdf q' hq' hio
  show csIO _ .inp q'.2 = _
  rw [hcI]
  exact e

/-- **IN-C'S `StgDefAtV` AT THE REAL `ΦI`** (`sshΦIC`) from the slot start at the real slot polynomial (`stgFstIC`, outside
`RunSl.jcsf_sl_bound`'s event) and `StgTrueAtC` (W16R2's `ssh_hDIC`'s last step, `ssh_defAtVC`, unchanged; IN-C hosts
nothing). -/
theorem jcspi_inc_defAt (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (τ : List (TItem × Dig))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hd : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn absOf
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    StgDefAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      absOf (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) G Lg τ :=
  ssh_defAtVC U hbij hU key domain P0 _ 15 hdrLen _ stgHostIn _ _ _ _ (stgRv U tag h64 S (hdrLen + 3))
    (stgMsv U tag h64 S (hdrLen + 3)) 512 G Lg τ hP hgt hd
    (fun ch => stg_hhIn (fun _ : Unit => Vi) () (incCtx Vi.pub ch)) (fun _ _ _ => rfl)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
    (hdrLen + (7 + 15)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inl (fun _ => rfl))

/-- **IN-C'S `StgTermAtV` AT THE REAL SLOT POLYNOMIAL** (`stgFstIC`) from `StgTrueAtC` (W16R2's `stgFR_termAtC`,
unchanged; IN-C's define polynomials canonical by `stg_hpolyIn`). -/
theorem jcspi_inc_termAt (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (τ : List (TItem × Dig))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hd : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hIOv : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2), csIO v cm { z with value := a } = csIO v cm z)
    (htrue : StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    StgTermAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      absOf (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO) G Lg τ :=
  stgFR_termAtC U hbij hU key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf _ _
    (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsv U tag h64 S (hdrLen + 3))
    (stgRv U tag h64 S (hdrLen + 3)) 512 G Lg τ hP hd hN
    (fun _ => stg_hpolyIn (fun (_ : Unit) => Vi) () _)
    (stgCsv_value U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO hIOv)
    (fun v => stgMsv_mlin U tag h64 S (hdrLen + 3) v) htrue

/-- **At a reading whose drawing define states are alive, IN-C's define polynomial vanishes at every draw at `τ`'s view**
(slot `k`; `stg_def_zero_of_alive` moved by `stg_rd_def` and `vw_take`, the real `ΦI` reading the view below
`hdrLen + (7 + 15)`, `RunFSJ.jcsf_vwLoc_ΦIC`). -/
theorem jcspi_inc_zero (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
    (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hn0 : n0 ≤ hdrLen + (7 + 15)) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hd : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr core ch rs)
    (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hal : (stgDefSqV P0 15 hdrLen absOf (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI k).St
      Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []) :
    ∀ y, sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO (stgVw absOf Lg τ) k
      (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
  intro y
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← (hP ch).2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  have hz := stg_def_zero_of_alive key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO)
    sshDgI G Lg τ hdr core ch rs hrd (hP ch) (hd ch) (hgt ch) k hkl.le hal y
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd (hgt ch) k q hq
  have hmv := vw_take absOf Lg (hdrLen + (7 + 15)) (stgDefPos (Vi.bp (incCtx Vi.pub ch)) 15 hdrLen k)
    (by unfold stgDefPos; omega) _
    (jcsf_vwLoc_ΦIC U tag h64 hbij P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO (hdrLen + (7 + 15)) hIOl (by omega) hn0 k
      (ch, (rs.take k).map Block.SlotRec.draws)) τ
  rw [← hmv, h1]
  exact hz

/-- **IN-C'S `StgLkAtV` AT J'S LogUp PREDICATE** (`jcsi_ΛI`) from SIC_QZC's and SIC_TZC's conclusions and the two sum facts
at the readings (the J twin of W16R2's `shd_hLI_of_rd_w16`, at J's unprojected data `jcsiDataK` and layout `jcsiLay`;
`stgLkAtV_of_luInK` ∘ `shdLuInAtK_of_slotsT`; J's root before the head's end, `hpos`). -/
theorem jcspi_inc_lkAt [DecidableEq K] (U : K) (tag : MTag) (h64 : 64 ≤ L) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen rH iH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hpos : pos < hdrLen + 4)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB L → Option (List UInt8))
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hqt : ∀ hdr core ch rs, StgRd key domain L Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (jcsiLay U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((jcsiLay U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq).g (incChalOf U ch))
        (jcsiLay U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq).bos
      ∧ TzcHolds (incT (jcsiLay U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq)
          (incChalOf U ch) (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2)
    (hsum : ∀ hdr core ch rs, StgRd key domain L Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ShdIncSumAt U tag h64 I rH iH (stgVw absOf Lg τ)) :
    StgLkAtV U key domain Pof 15 hdrLen bgaOf absOf (jcsi_ΛI U tag h64 P I Epad hdrLen xJ pos) G Lg τ :=
  stgLkAtV_of_luInK U key domain Pof hdrLen bgaOf absOf (jcsiDataK U tag h64 P I Epad hdrLen xJ pos) G Lg τ
    (shdLuInAtK_of_slotsT U key domain Pof hdrLen bgaOf absOf (jcsiDataK U tag h64 P I Epad hdrLen xJ pos)
      (stgVw absOf Lg τ) (jcsiLay U tag h64 P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq)
      (shdIncHd U tag h64 I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)) G Lg τ
      (fun hdr core ch rs hrd => by
        obtain ⟨hl, hq, ht⟩ := hqt hdr core ch rs hrd
        exact ⟨hl, hq, ht, (hsum hdr core ch rs hrd).1, (hsum hdr core ch rs hrd).2⟩)
      (fun hdr core ch rs hrd => by
        obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
        rw [← h1]
        exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
          (jcsf_vwLoc_dataK U tag h64 P I Epad hdrLen xJ pos (hdrLen + 4) (by omega) hpos) τ))

end Ios

/-! ## Non-vacuity -/

section NonVac

theorem jcspi_ios_nil (Vi : IncV) (G : QB 64 → Dig) (csv : StgVw 64 → Block.Cm → Block.ZClaim → GF)
    (domain : List UInt8) (absOf : QB 64 → Option (List UInt8)) :
    StgClaimsIOS (0 : GF) none domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 0
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf (fun _ k => incElog Vi.pub Vi.geo.bLogN k) csv G [] [] := by
  intro hdr core ch rs hrd
  exact absurd hrd (jcsoe_noRd none domain _ _ _ _ G hdr core ch rs)

theorem jcspi_out_nil (csv : StgVw 64 → Block.Cm → Block.ZClaim → GF) (v : StgVw 64) :
    ∀ c ∈ ({} : Block.Acc).claims.out, csv v .out c = c.value.toK (0 : GF) := by
  intro c hc
  cases hc

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (csv : StgVw 64 → Block.Cm → Block.ZClaim → GF) (v : StgVw 64),
    ∀ c ∈ ({} : Block.Acc).claims.out, csv v .out c = c.value.toK (0 : GF)
  honestAccepts _ := ∀ (Vi : IncV) (G : QB 64 → Dig) (csv : StgVw 64 → Block.Cm → Block.ZClaim → GF)
    (domain : List UInt8) (absOf : QB 64 → Option (List UInt8)),
    StgClaimsIOS (0 : GF) none domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 0
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf (fun _ k => incElog Vi.pub Vi.geo.bLogN k) csv G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcspi_out_nil, jcspi_ios_nil⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC
