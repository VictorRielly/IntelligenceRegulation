/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 22: **IN-C's `StgTrueAtC` from its opening facts and
the census, at a generic column extractor and input endpoint** (the twin of `PerInC.jcspi_inc_trueAtC`).

The census-to-`StgTrueAtC` step that IN-C's opening bound needs at the extractor (the reduction lane's
`OpnIS.cbInS_open_bound`: a census-true run whose IN-C opening facts hold has IN-C's claims true, so the side event
`SWOpen.StInOpenFailG` reduces to the opening event):

* **`jcspi_inc_trueAtCG`**: `PerInC.jcspi_inc_trueAtC` with v1's pair `tag h64` replaced by an extractor `xE` and v1's
  input endpoint `RunEp.endpointClaim` by an endpoint semantics `epX`: from IN-C's opening facts
  `SWOpen.JcsOpenInOkG U xE epX …`, a reading whose slot loop accepts, the `.out` claims' truth `hout` (the census's
  `B_in` half) and `hcI` (the IO semantics' `.inp` is `epX`, `rfl` at `jCsIOI … epX`), W16R2's `StgTrueAtC` at
  `SWExt.stgCsvG xE` / `stgMsvG xE`, exactly the second conjunct of `StInOpenFailG`'s negated body. Proof unchanged
  (`ssh_trueAtC_of_split`, `ssh_readI`, `PerInC.jcspi_ios`: none reads the extractor). At `cxV1` / `endpointClaim`
  its premise and conclusion are v1's (`SWOpen.jcsOpenInOkG_v1`, `SWExt.stgCsvG_v1`, `stgMsvG_v1`).

Named premises: v1's, with `hcI` against `epX`; none carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's salted extractor `cxS` and S's input endpoint
`SWEp.endpointClaimS` (deployed run key and domain, pinned stage tag, query bound `2^20`), `hcI` holds at `jCsIOI` by
`rfl` and the opening facts hold at the empty transcript (`SWOpen.jcsOpenInOkG_nil`); failure control: an `M` claim
with a non-zero value is not true of a zero table (`OpenEv.jcsoe_M_fail`), so the opening facts are a real constraint.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWEp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTru

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV incHeadDraws incCtx incElog)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (StgClaimsEpS jcsoe_noRd jcsoe_M_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC (jcspi_ios jcspi_inc_trueAtC)
open ZK60.StageX ZK60.TokenRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen

section True

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C'S `StgTrueAtC` FROM ITS OPENING FACTS AND THE CENSUS, AT A GENERIC EXTRACTOR AND INPUT ENDPOINT**
(`PerInC.jcspi_inc_trueAtC` at `xE`, `epX`). -/
theorem jcspi_inc_trueAtCG (U : K) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (hcI : ∀ v z, csIO v .inp z = epX v z)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hok : JcsOpenInOkG U xE epX key domain hs hL Vi hdrLen lc h Q e rA rH S G Lg τ)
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
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ := by
  refine ssh_trueAtC_of_split U key domain _ 15 hdrLen _ _ _ _ _ _ G Lg τ
    (ssh_readI key domain (fun _ : Unit => Vi) Vi (fun _ => rfl) () 15 hdrLen n0 _ _ G Lg τ)
    (fun hdr core ch rs hrd acc t' hacc k q hq => hok.1.1 hdr core ch rs hrd acc t' hacc k q hq) ?_ hok.1.2.1
  refine jcspi_ios U key domain Vi hdrLen _ _ (fun _ _ => rfl) _ G Lg τ hgt ?_ hdr0 core0 ch0 rs0 h0 accW t4 hloop hout
  intro hdr core ch rs hrd k q hq r df hr hdf q' hq' hio
  have e := hok.2 hdr core ch rs hrd k q hq r df hr hdf q' hq' hio
  show csIO _ .inp q'.2 = _
  rw [hcI]
  exact e

end True

/-! ## 2. Non-vacuity at S's objects -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fx_hsS fx_hLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (endpointClaimS fx_h64S fx_hrSS)

/-- Premises: `hcI` at S's IO semantics (`jCsIOI` at S's input endpoint `endpointClaimS`, by `rfl`). Honest: S's IN-C
opening facts at the salted extractor hold at the empty transcript, for every IN-C verifier and oracle; control: a
non-zero `M` claim is not true of the zero table. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := MTag
  premises tag := ∀ (xJ : List (QB (2 ^ 20) × Dig) → Option (List UInt8) → ℕ → GF) (pos : ℕ) (U : GF) v z,
    ZK60.J.Run.jCsIOI U Stages.jcsEv xJ pos (endpointClaimS tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U)
        v .inp z
      = endpointClaimS tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U v z
  honestAccepts tag := (∀ (U : GF) (Vi : IncV) (G : QB (2 ^ 20) → Dig) (Lg : List (QB (2 ^ 20) × Dig)),
      JcsOpenInOkG U (cxS tag (2 ^ 20) fx_h64S)
        (endpointClaimS tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U) fxCfgS.key
        fxCfgS.domain fx_hsS fx_hLS Vi 12 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 76 0 G Lg [])
    ∧ ¬ Block.MTrue (0 : GF) (fun _ => 1) [⟨[], Fp2.zero⟩]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxCfgS.P₀.stageTag, fun _ _ _ _ _ => rfl,
    fun U Vi G Lg => jcsOpenInOkG_nil U (cxS fxCfgS.P₀.stageTag (2 ^ 20) fx_h64S)
      (endpointClaimS fxCfgS.P₀.stageTag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U) fxCfgS.key
      fxCfgS.domain fx_hsS fx_hLS Vi 12 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 76 0 G Lg,
    jcsoe_M_fail⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTru
