/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 9: **IN-C's per-reading facts generic in the column
extractor and the input endpoint's semantics** (FINDING J7c-2; each twin its original's name with `G` appended, the
pair `tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged except as noted):

* `jcsf_vwLoc_dataKG`, `jcsf_vwLoc_ΦICG` (`Stages.RunFSJ`): IN-C's data and define polynomial read the view below `n`;
* **`jcspi_inc_defAtG`**, **`jcspi_inc_termAtG`**, `jcspi_inc_zeroG`, **`jcspi_inc_lkAtG`** (`Stages.PerInC`): IN-C's
  `StgDefAtV` at `sshΦICG`, `StgTermAtV` at `stgFstICG`, the define polynomial's zeros at alive readings, and
  `StgLkAtV` at `jcsi_ΛIG`;
* `jcsci_zs_of_phiG`, **`jcsci_inc_sumG`**, **`jcsci_inc_qtAtG`** (`Stages.ComposeI`): the two sum facts and
  SIC_QZC / SIC_TZC at every reading. Changes: `jcsci_inc_sumG`'s opening facts are `SWOpen.JcsOpenInOkG xE epX`
  (only its `JcsOpenOkG` part is read); `jcsci_inc_qtAtG` takes the input endpoint semantics `epX` with its `6`-row
  matrix `XI` and `hepX : epX v z = claimSem U 6 8 256 (XI v) z` as parameters (v1: `RunEp.endpointClaim` and
  `endpointClaim_spec`; S: the salted endpoint reader).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the salted extractor IN-C's data reads the view below
its roots (`jcsf_vwLoc_dataKG`), and the salted extraction reads the log (`SWExt.cxS_two`, `SWExt.cxS_nil`), so the
locality is not vacuous.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSatB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRun

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (StgClaimsEpS jcsoe_noRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC (jcspi_inc_trueAtC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
open Code
open scoped ENNReal

/-! ## 1. Locality -/

section Loc

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (xE : ColEx Lq)
variable (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- J's IN-C data reads the view below `n` (its `A_in` root and J's root below `n`). -/
theorem jcsf_vwLoc_dataKG (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hA : iA < n) (hp : pos < n) :
    VwLoc n (jcsiDataKG U xE P I Epad iA xJ pos) := by
  intro v v' h1 h2
  have eA : ∀ lc h Q e r, stgIOXG (K := K) xE lc h Q e r iA v = stgIOXG xE lc h Q e r iA v' :=
    fun lc h Q e r => stgIOXG_loc xE lc h Q e r iA n hA v v' h1 h2
  have eX : jXv xJ pos v = jXv xJ pos v' := vwLoc_jXv xJ pos n hp v v' h1 h2
  simp only [jcsiDataKG, jcsiDataG, stgPlKG, stgPlBG, eA, eX]

/-- **`sshΦICG` reads the view below `n`** (W16R2's `vwLoc_sshΦO` for IN-C): its `A` root `hdrLen` and `H` root
`hdrLen + 4 + m` below `n`, the IO semantics reading below `n`, the schedule's header bound `n0 ≤ n`. -/
theorem jcsf_vwLoc_ΦICG (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hIOl : VwLoc n csIO) (hH : hdrLen + 4 + m < n)
    (hn0 : n0 ≤ n) (k : ℕ) (hh : List Fp2 × List (List Fp2)) :
    VwLoc n (fun v => sshΦICG U hbij xE P0 Vi n0 hdrLen m lc h Q e rA rH csIO v k hh) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + m) n (by omega) hH csIO hIOl v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgΦRC U hbij P0 (fun v ch => (vdWin Vi (v.2.take n0)).bp (incCtx (vdWin Vi (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog (vdWin Vi (v.2.take n0)).pub (vdWin Vi (v.2.take n0)).geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) v k hh
    = stgΦRC U hbij P0 (fun v ch => (vdWin Vi (v.2.take n0)).bp (incCtx (vdWin Vi (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog (vdWin Vi (v.2.take n0)).pub (vdWin Vi (v.2.take n0)).geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) v' k hh
  unfold stgΦRC
  beta_reduce
  rw [hc, hw]

end Loc

/-! ## 2. Per-reading facts -/

section Per

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C'S `StgDefAtV` AT THE REAL `ΦI`** (`sshΦICG`) from the slot start at the real slot polynomial (`stgFstICG`, outside
`RunSl.jcsf_sl_bound`'s event) and `StgTrueAtC` (W16R2's `ssh_hDIC`'s last step, `ssh_defAtVC`, unchanged; IN-C hosts
nothing). -/
theorem jcspi_inc_defAtG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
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
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgDefAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      absOf (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) G Lg τ :=
  ssh_defAtVC U hbij hU key domain P0 _ 15 hdrLen _ stgHostIn _ _ _ _ (stgRvG U xE S (hdrLen + 3))
    (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ hP hgt hd
    (fun ch => stg_hhIn (fun _ : Unit => Vi) () (incCtx Vi.pub ch)) (fun _ _ _ => rfl)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsvG_mlin U xE S (hdrLen + 3))
    (hdrLen + (7 + 15)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
    (vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRvG U xE S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsvG U xE S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inl (fun _ => rfl))

/-- **IN-C'S `StgTermAtV` AT THE REAL SLOT POLYNOMIAL** (`stgFstICG`) from `StgTrueAtC` (W16R2's `stgFR_termAtC`,
unchanged; IN-C's define polynomials canonical by `stg_hpolyIn`). -/
theorem jcspi_inc_termAtG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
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
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgTermAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      absOf (stgFstICG U hbij xE P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO) G Lg τ :=
  stgFR_termAtC U hbij hU key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf _ _
    (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO) (stgMsvG U xE S (hdrLen + 3))
    (stgRvG U xE S (hdrLen + 3)) 512 G Lg τ hP hd hN
    (fun _ => stg_hpolyIn (fun (_ : Unit) => Vi) () _)
    (stgCsvG_value U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO hIOv)
    (fun v => stgMsvG_mlin U xE S (hdrLen + 3) v) htrue

/-- **At a reading whose drawing define states are alive, IN-C's define polynomial vanishes at every draw at `τ`'s view**
(slot `k`; `stg_def_zero_of_alive` moved by `stg_rd_def` and `vw_take`, the real `ΦI` reading the view below
`hdrLen + (7 + 15)`, `jcsf_vwLoc_ΦICG`). -/
theorem jcspi_inc_zeroG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (xE : ColEx L) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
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
    (hal : (stgDefSqV P0 15 hdrLen absOf (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI k).St
      Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
          ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []) :
    ∀ y, sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO (stgVw absOf Lg τ) k
      (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
  intro y
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← (hP ch).2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  have hz := stg_def_zero_of_alive key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) absOf (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO)
    sshDgI G Lg τ hdr core ch rs hrd (hP ch) (hd ch) (hgt ch) k hkl.le hal y
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd (hgt ch) k q hq
  have hmv := vw_take absOf Lg (hdrLen + (7 + 15)) (stgDefPos (Vi.bp (incCtx Vi.pub ch)) 15 hdrLen k)
    (by unfold stgDefPos; omega) _
    (jcsf_vwLoc_ΦICG U xE hbij P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO (hdrLen + (7 + 15)) hIOl (by omega) hn0 k
      (ch, (rs.take k).map Block.SlotRec.draws)) τ
  rw [← hmv, h1]
  exact hz

/-- **IN-C'S `StgLkAtV` AT J'S LogUp PREDICATE** (`jcsi_ΛIG`) from SIC_QZC's and SIC_TZC's conclusions and the two sum facts
at the readings (the J twin of W16R2's `shd_hLI_of_rd_w16`, at J's unprojected data `jcsiDataKG` and layout `jcsiLayG`;
`stgLkAtV_of_luInK` ∘ `shdLuInAtK_of_slotsT`; J's root before the head's end, `hpos`). -/
theorem jcspi_inc_lkAtG [DecidableEq K] (U : K) (xE : ColEx L) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (hdrLen rH iH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hpos : pos < hdrLen + 4)
    (hv : I.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : I.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, I.ctlQ t.val = decide (ctlPos P t = 1))
    (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB L → Option (List UInt8))
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hqt : ∀ hdr core ch rs, StgRd key domain L Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (jcsiLayG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq) (incChalOf U ch)
          (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((jcsiLayG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq).g (incChalOf U ch))
        (jcsiLayG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq).bos
      ∧ TzcHolds (incT (jcsiLayG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq)
          (incChalOf U ch) (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)))
        (incChalOf U ch).1.2)
    (hsum : ∀ hdr core ch rs, StgRd key domain L Pof 15 hdrLen bgaOf G τ hdr core ch rs →
      ShdIncSumAtG U xE I rH iH (stgVw absOf Lg τ)) :
    StgLkAtV U key domain Pof 15 hdrLen bgaOf absOf (jcsi_ΛIG U xE P I Epad hdrLen xJ pos) G Lg τ :=
  stgLkAtV_of_luInK U key domain Pof hdrLen bgaOf absOf (jcsiDataKG U xE P I Epad hdrLen xJ pos) G Lg τ
    (shdLuInAtK_of_slotsT U key domain Pof hdrLen bgaOf absOf (jcsiDataKG U xE P I Epad hdrLen xJ pos)
      (stgVw absOf Lg τ) (jcsiLayG U xE P I Epad hdrLen xJ pos (stgVw absOf Lg τ) hv hV htok hcq)
      (shdIncHdG U xE I ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH (stgVw absOf Lg τ)) G Lg τ
      (fun hdr core ch rs hrd => by
        obtain ⟨hl, hq, ht⟩ := hqt hdr core ch rs hrd
        exact ⟨hl, hq, ht, (hsum hdr core ch rs hrd).1, (hsum hdr core ch rs hrd).2⟩)
      (fun hdr core ch rs hrd => by
        obtain ⟨h1, -⟩ := stg_rd_head key domain Pof 15 hdrLen bgaOf G τ hdr core ch rs hrd
        rw [← h1]
        exact vw_take absOf Lg (hdrLen + 4) (hdrLen + 4) le_rfl _
          (jcsf_vwLoc_dataKG U xE P I Epad hdrLen xJ pos (hdrLen + 4) (by omega) hpos) τ))

end Per

/-! ## 3. The sum facts and SIC_QZC / SIC_TZC at every reading -/

section ZS

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **SIC_ZS: SLOT `3`'S DEFINE POLYNOMIAL `0` IS `Σ u = 0`, AT ANY IN-C VERIFIER** with `bLogN = 14` and `lt = 12`
(W16R2's `shd_zs_of_phi`, stated there at `shdP_incV`; the same proof at a generic `Vi`). -/
theorem jcsci_zs_of_phiG (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vi : IncV) (cx : IncCtx)
    (hP : StgSame P0 (Vi.bp cx)) (hGb : Vi.geo.bLogN = 14) (hlt12 : Vi.pub.lt = 12)
    (hlcl : (Vi.bp cx).logCols ≤ ogStage.lc) (hlc : 0 < (Vi.bp cx).logCols)
    (elog : ℕ → ℕ) (rA rH iA iH : ℕ) (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (v : StgVw Lq)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (hhd : hd.length = 3) (w : List Fp2)
    (hΦ : stgΦBC U hbij P0 (Vi.bp cx) elog
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) bga hd 3 w = 0) :
    ∑ j, (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH v).2.2 j = 0 := by
  have hsh : Block.slotShape (Vi.bp cx) 3 = (12, 1, 2) := by
    show (Vi.pub.lt, 1, 2) = (12, 1, 2)
    rw [hlt12]
  have hN : stgN P0 3 = 12 + 1 := by
    unfold stgN; rw [stg_slotShape hP, hsh]
  have hlt : (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0 = 12 := by
    show Vi.pub.lt = 12
    exact hlt12
  have hdef := incDefZS_ok Vi.pub Vi.geo
  have hdef' : (Vi.bp cx).define 3 ⟨bga.1, bga.2.1, bga.2.2, hd⟩ w
      = .ok ⟨[.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one),
        .priv ⟨.h, [(((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).1, Fp2.one),
          (((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).2, Block.fp2U)],
          (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0, rhoC 0 ((incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0),
          (incLay Vi.pub Vi.geo.bLogN).hMaskBase + 2 * ((incLay Vi.pub Vi.geo.bLogN).prefixH 3 + 0), 0⟩],
        (fun v => (vg v 0).mul (vg v 1)), []⟩ := hdef
  have hIOd : StgCsIODeg U hbij (elog 3) (fun _ => False) csIO := by
    intro _ _ _ _ _ _ _ _ _ hp
    exact hp.elim
  have hev := stgΦBC_sa_evalTG U hbij hU xE P0 (Vi.bp cx) elog hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
    iA iH (fun _ => False) csIO v hlcl bga hd 3 12 1 2 hIOd hhd rfl hsh w _ _ hdef'
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact tabPrivOK_pub _ _
      · exact tabPrivOK_h_rho _ _ _ _ _)
    (fun t ht pt s he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases he)
    (fun f => f 0 * f 1)
    (fun vals _ => by
      show ((vg vals 0).mul (vg vals 1)).toK U = _
      rw [Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mul (hg 0) (hg 1))
  have hfit : tabsFit 12 [.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one),
      .priv ⟨.h, [(((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).1, Fp2.one),
        (((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).2, Block.fp2U)],
        (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0, rhoC 0 ((incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0),
        (incLay Vi.pub Vi.geo.bLogN).hMaskBase + 2 * ((incLay Vi.pub Vi.geo.bLogN).prefixH 3 + 0), 0⟩] := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · show (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one).length = 2 ^ 12
      rw [List.length_replicate, hlt]
    · trivial
  rw [ite_eq_left hfit] at hev
  rw [hev] at hΦ
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hΦ
  have hNlt : 12 < stgN P0 3 := by rw [hN]; omega
  rw [cube_sel_split 12 hN _ (fun w hw => by
    have hz : stgTabK U hbij (StageV.atLog (Vi.bp cx) (elog 3))
        (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) 12 1
        (fun i => (bit (w i) : K))
        (.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one)) = 0 := by
      unfold stgTabK stgTabW
      dsimp only
      rw [ite_eq_left (by rw [List.length_replicate, hlt]), selK_ext1 12 hN w hw, zero_mul]
    rw [hz, zero_mul])] at hΦ
  rw [← hΦ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hrep : (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one).getD (msbIndex 12 b)
      Fp2.zero = Fp2.one := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt]
    simp only [show msbIndex 12 b < 2 ^ 12 from msbIndex_lt 12 b, ↓reduceIte, Option.getD_some]
  rw [stgTabK_pub_cptS U hbij _ _ 12 b hN _ (by rw [List.length_replicate, hlt]), hrep, Fp2.toK_one, one_mul]
  symm
  refine (stgTabK_priv_cptS U hbij hU _ _ rH ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH v) (by decide) 12 b hN _ (by intro _; rfl)
    (by exact List.cons_ne_nil _ _)
    (by show 0 < (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0; rw [hlt]; omega) (by simp [rhoC]) (by exact hlc)
    (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _
    [(((incLay Vi.pub 14).hOff incH_U).1, Fp2.one), (((incLay Vi.pub 14).hOff incH_U).2, Block.fp2U)] .h
    (by rw [hGb]) hlt rfl]
  rfl

end ZS

section Facts

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {L : ℕ}

/-- **IN-C'S TWO SUM FACTS AT EVERY READING** (`ShdIncSumAtG`) from its opening facts (`JcsOpenOk`'s `lsc` conjunct:
the `H` opening's value-`0` LogUp sum claim gives `IncSum`, `shd_incSum_of_lscG`), the slot start and `StgTrueAtC` (slot
`3`'s define polynomial vanishes, `ssh_defAll`, which is the zero-sum row, `jcsci_zs_of_phiG`). -/
theorem jcsci_inc_sumG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (xE : ColEx L) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hd : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (h3 : 3 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vi.geo.bLogN = 14) (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hlt12 : Vi.pub.lt = 12)
    (hlcl : ∀ cx, (Vi.bp cx).logCols ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (epX : StgVw L → Block.ZClaim → K)
    (hok : JcsOpenInOkG U xE epX key domain hs hL Vi hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ)
    (hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ShdIncSumAtG U xE Vi.pub rH (hdrLen + 4 + 15)
        (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) := by
  intro hdr core ch rs hrd
  refine ⟨?_, ?_⟩
  · have e := hok.1.2.2 hdr core ch rs hrd
    have hlay : Vi.lay = incLay Vi.pub 14 := by
      show incLay Vi.pub Vi.geo.bLogN = incLay Vi.pub 14
      rw [hGb]
    rw [hlay] at e
    have hz : ((incLay Vi.pub 14).logupSumClaim.value).toK U = 0 := Fp2.toK_zero U
    rw [hz] at e
    exact shd_incSum_of_lscG U xE hU Vi.pub hti hvoc hlt12 rH (hdrLen + 4 + 15) _ e
  · have hall := ssh_defAll U hbij hU key domain P0 _ 15 hdrLen _ stgHostIn _ _ _ _ (stgRvG U xE S (hdrLen + 3))
      (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ hP hgt hd
      (fun ch => stg_hhIn (fun _ : Unit => Vi) () (incCtx Vi.pub ch)) (fun _ _ _ => rfl)
      (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsvG_mlin U xE S (hdrLen + 3))
      (hdrLen + (7 + 15)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
      (vwLoc_stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega)
        (by omega) csIO hIOl)
      (vwLoc_stgRvG U xE S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsvG U xE S (hdrLen + 3) _ (by omega))
      hslot htrue (Or.inl (fun _ => rfl))
    obtain ⟨r, hr, -, hΦ⟩ := hall hdr core ch rs hrd 3 h3
    have hrl : 3 < rs.length := (List.getElem?_eq_some_iff.mp hr).1
    exact jcsci_zs_of_phiG U hbij xE hU P0 Vi (incCtx Vi.pub ch) (hP ch) hGb hlt12 (hlcl _) (hlc _) _ rA rH hdrLen
      (hdrLen + 4 + 15) csIO _ _ ((rs.take 3).map Block.SlotRec.draws)
      (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

/-- **SIC_QZC'S AND SIC_TZC'S CONCLUSIONS AT EVERY READING FROM ALIVE DEFINE STATES** (`jcsi_inc_qtG` with
`hz1`/`hz2` from `jcspi_inc_zeroG` at slots `1`, `2`; W16R2's `shd_inc_qt_runW` with its R0 entrant replaced by
per-reading alive define states; the input endpoint semantics `epX` a parameter with its matrix `XI`, `hepX`: at v1
`RunEp.endpointClaim` with `endpointClaim_spec`). -/
theorem jcsci_inc_qtAtG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (xE : ColEx L) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (epX : StgVw L → Block.ZClaim → K) (XI : StgVw L → Fin 6 → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U 6 8 256 (XI v) z)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (jCsIOI U jcsEv xJ pos epX))
    (hn0 : n0 ≤ hdrLen + (7 + 15))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hal : ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦICG U hbij xE P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ pos epX)) sshDgI k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []) :
    ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (jcsiLayG U xE P Vi.pub Epad hdrLen xJ pos
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((jcsiLayG U xE P Vi.pub Epad hdrLen xJ pos
          (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq).g (incChalOf U ch))
        (jcsiLayG U xE P Vi.pub Epad hdrLen xJ pos
          (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq).bos
      ∧ TzcHolds (incT (jcsiLayG U xE P Vi.pub Epad hdrLen xJ pos
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHdG U xE Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ)))
        (incChalOf U ch).1.2 := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 15 hdrLen _ G τ hdr core ch rs hrd
  have hmem : ∀ k, k < 3 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 15 hdrLen _ G τ hdr core ch rs hrd (hgt ch) (hgeom ch) acc t' hacc).1
  have hcore3 : 3 ≤ rs.length := by rw [hrsl, hslen, ← (hP ch).2]; exact hsl
  have hz1 := jcspi_inc_zeroG U hbij xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv xJ pos epX)
    hIOl hn0 G Lg τ hP hgt hgeom hdr core ch rs hrd 1 (hmem 1 (by norm_num) hd1)
    (hal hdr core ch rs hrd 1 (hmem 1 (by norm_num) hd1))
  have hz2 := jcspi_inc_zeroG U hbij xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv xJ pos epX)
    hIOl hn0 G Lg τ hP hgt hgeom hdr core ch rs hrd 2 (hmem 2 (by norm_num) hd2)
    (hal hdr core ch rs hrd 2 (hmem 2 (by norm_num) hd2))
  exact ⟨hl, jcsi_inc_qtG U hbij xE hU P P0 Vi Epad hdrLen 41 rH (hdrLen + 4 + 15) rfl xJ pos
    epX 6 _ (hepX)
    (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) ch hl hch (hP ch) hti hvoc htB hbIn hGb hlt hlc hbos
    hkap hns hVV hEmb hvP hV htok hcq ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega)
    (fun y => hz1 y) (fun y => hz2 y)⟩

end Facts

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)

/-- Premises: a query bound of at least `2^20` bytes. Honest: at the salted extractor IN-C's data with its `A_in` root
and J's root at position `0` reads the view below `1`; control: the salted extraction of a logged opening is the
column while the empty log extracts nothing (`cxS_two`, `cxS_nil`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L),
      VwLoc 1 (jcsiDataKG (K := GF) 0 (cxS tag L h64) (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0))
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6), ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1
        ∧ cxS tag L h64 1 6 [] (some root.toList) 0 = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20),
    fun tag h64 => jcsf_vwLoc_dataKG 0 (cxS tag _ h64) _ _ _ 0 _ 0 1 Nat.one_pos Nat.one_pos,
    fun tag h64 hr s ℓ sib root c hne =>
      ⟨cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne, cxS_nil tag (2 ^ 20) h64 1 6 _ 0⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRun
