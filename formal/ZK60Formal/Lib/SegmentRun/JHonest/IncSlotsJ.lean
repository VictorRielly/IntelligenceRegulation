/-
Stage IN-C's per-slot arithmetic at J's installed slot data, under the IN-C `α` guard (item 1 of the J8 lane record,
session 11), from the legacy per-slot lemmas `HonestShield.inc_slot{0,1,2,3}_arith`.

* `inc_legacy_facts`: at every slot `s < 4` and every definition `define` returns on canonical draws of the right
  count, the legacy facts on `slotPolyK` at the legacy reader `incCs TA TH TE TB` (individual degree, vanishing cube
  sum, empty hosted list, canonical circuit output). Slots `1` and `2` need the guard `incAlphaBad = false`; slot `1`
  also the run's input shape (`Rp.inp.Valid`, `V = 131072`) and an admissible token sequence.
* `inc_polyCanon`: the `polyCanon` field at every IN-C slot (it reads `df` only).
* `inc_tabs_noOut`: the unselected slots `0`, `2`, `3` name no `.out` private table.
* `jInAssign_agrees`: J's IN-C claim reader IS the legacy `incCs` on `.a`, `.h`, `.inp` at a sample whose tables are
  the legacy constructors' (`ShieldSample.fromAdmissible` builds them so, by `rfl`).
* `inc_unsel_maskArith`: `MaskTrueJ.SlotMaskArith` at the unselected slots `0`, `2`, `3`, any pair and challenge.
* `inc_edge_unsel`: `EdgeMaskArith` at those slots at every cursor.

What is left of IN-C's `LoopMaskArith` after this file: slot `1` (the selected slot, lane `.output`), whose private
`.out` word is J's plane terminal (`OwnedSlot.terminalFor`), not the legacy `TB` read: the plane bridge.

Non-vacuity: `inc_tabs_noOut` at slot `3`'s definition; failure fixture: slot `1`'s definition does name `.out`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.LoopArithJ
import ZK60Formal.Lib.SegmentRun.JHonest.ShapeOkJ
import ZK60Formal.HonestShieldStageInArith

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IncSlotsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jInAssign)
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

section Legacy

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
  (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)

/-- The legacy IN-C claim reader at the legacy tables (token endpoint with `Hdr := Unit`, as J's sampler builds it). -/
noncomputable abbrev incCsL : Block.Cm → Block.ZClaim → shdP_K :=
  incCs (shdP_incTA x rnd) (shdP_incTH Rp embDigest x rnd ch) (shdP_epTable (Hdr := Unit) tag x epR)
    (shdP_incTB Rp x rnd)

/-- IN-C's slots are standalone. -/
theorem inc_kind (cx : IncCtx) (e : ℕ) (s : ℕ) (hs : s < 4) :
    (atLog ((shdVi tag Rp embDigest bInRow).bp cx) e).kind s = .standalone := by
  interval_cases s <;> rfl

/-- **The legacy per-slot facts** at every IN-C slot (slot `1` under the run's input shape and admissibility). -/
theorem inc_legacy_facts (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdVi tag Rp embDigest bInRow).pub ch) = false)
    (s : ℕ) (hs : s < 4) (h1 : s = 1 → Rp.inp.Valid ∧ Rp.inp.V = 131072 ∧ (classifyModelP Rp).admissible x)
    (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch)).draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14 s)).define s hist dr = .ok df) :
    let V := shdVi tag Rp embDigest bInRow
    let P := V.bp (incCtx V.pub ch)
    let elog := incElog V.pub 14
    let cs := incCsL tag Rp embDigest x epR rnd ch
    IndDegLE (slotD P s) (slotPolyK P elog cs s df) ∧ cubeSum (slotPolyK P elog cs s df) = 0 ∧
      df.hosted = [] ∧ ∀ vals, (df.poly vals).Canon := by
  intro V P elog cs
  have hti : V.pub.tiLog = 12 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).1
  have hvoc : V.pub.vocLog = 17 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.1
  have hep : V.pub.inEpWords = 256 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.1
  have hlw : clog2 V.pub.inEpWords = 8 := by rw [hep]; exact shdP_clog2_256
  have hlt : V.pub.lt = 12 := rfl
  interval_cases s
  · have hsh : slotD P 0 = 3 := by
      unfold slotD; show ((incLay V.pub 14).geomSlots.getD 0 (0, 0, 0)).2.2 = 3
      simp [incLay, Lay.geomSlots, incSched, hlw]
    rw [hsh]
    exact inc_slot0_arith (Hdr := Unit) tag Rp embDigest bInRow x epR rnd ch dr hdrCan df hdef
  · obtain ⟨hP, hV, hx⟩ := h1 rfl
    have hsh : slotD P 1 = 4 := by
      unfold slotD; show ((incLay V.pub 14).geomSlots.getD 1 (0, 0, 0)).2.2 = 4
      simp [incLay, Lay.geomSlots, incSched, hti]
    have hdl : dr.length = 17 := by
      rw [hdrLen]; show incDraws V.pub 1 = 17; simp [incDraws, hti]
    rw [hsh]
    exact inc_slot1_arith (Hdr := Unit) tag Rp hP hV embDigest bInRow x hx epR rnd ch hchLen hchCan hbad dr hdl
      hdrCan df hdef
  · have hsh : slotD P 2 = 4 := by
      unfold slotD; show ((incLay V.pub 14).geomSlots.getD 2 (0, 0, 0)).2.2 = 4
      simp [incLay, Lay.geomSlots, incSched, hvoc]
    have hdl : dr.length = 20 := by
      rw [hdrLen]; show incDraws V.pub 2 = 20; simp [incDraws, hvoc]
    rw [hsh]
    exact inc_slot2_arith (Hdr := Unit) tag Rp embDigest bInRow x epR rnd ch hchCan hbad dr hdl hdrCan df hdef
  · have hsh : slotD P 3 = 2 := by
      unfold slotD; show ((incLay V.pub 14).geomSlots.getD 3 (0, 0, 0)).2.2 = 2
      simp [incLay, Lay.geomSlots, incSched, hlt]
    rw [hsh]
    exact inc_slot3_arith (Hdr := Unit) tag Rp embDigest bInRow x epR rnd ch df hdef

/-- **The unselected slots name no `.out` private table.** -/
theorem inc_tabs_noOut (cx : IncCtx) (s : ℕ) (hs : s = 0 ∨ s = 2 ∨ s = 3) (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest bInRow).bp cx).draws s) (hdrCan : ∀ a ∈ dr, a.Canon)
    (df : SlotDef) (hdef : ((shdVi tag Rp embDigest bInRow).bp cx).define s hist dr = .ok df) :
    ∀ p, Tab.priv p ∈ df.tabs → p.cm ≠ .out := by
  let I := (shdVi tag Rp embDigest bInRow).pub
  let G := shdP_incGeo bInRow
  have hvoc : I.vocLog = 17 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.1
  rcases hs with rfl | rfl | rfl
  · have hd : incDefIO I G dr = .ok df := hdef
    rw [incDefIO_ok I G dr] at hd
    cases hd
    intro p hp
    simp only [List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact fun h => by cases h
  · have hd : incDefTZC I G cx dr = .ok df := hdef
    have hl : dr.length = 20 := by
      rw [hdrLen]; show incDraws I 2 = 20; simp [incDraws, hvoc]
    rw [incDefTZC_eq_of_ok I G cx hvoc dr hl hdrCan df hd]
    intro p hp
    simp only [List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact fun h => by cases h
  · have hd : incDefZS I G = .ok df := hdef
    rw [incDefZS_ok I G] at hd
    cases hd
    intro p hp
    simp only [List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hp
    subst hp
    exact fun h => by cases h

include epR rnd in
/-- **The `polyCanon` field** at every IN-C slot. -/
theorem inc_polyCanon (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdVi tag Rp embDigest bInRow).pub ch) = false)
    (s : ℕ) (hs : s < 4) (h1 : s = 1 → Rp.inp.Valid ∧ Rp.inp.V = 131072 ∧ (classifyModelP Rp).admissible x)
    (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch)).draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14 s)).define s hist dr = .ok df) :
    ∀ vals, (df.poly vals).Canon :=
  (inc_legacy_facts tag Rp embDigest bInRow x epR rnd ch hchLen hchCan hbad s hs h1 hist dr hdrLen hdrCan df
    hdef).2.2.2

end Legacy

/-! ## J's reader -/

/-- `NativeWiring`'s table reader at a table with `n` rows is the legacy `claimSem` at `n`. -/
theorem claimSem_rows (lt : ℕ) (T : Table) (n : ℕ) (h : T.rows.length = n) (z : Block.ZClaim) :
    ZK60.Exec.Link.claimSem shdP_U T.rows.length lt 0 (tabMat T.rows.length lt T.rows) z =
      ZK60.Exec.Link.claimSem shdP_U n lt 0 (tabMat n lt T.rows) z := by
  subst h
  rfl

/-- **J's IN-C reader is the legacy `incCs` off `.out`**, at a sample with the legacy tables. -/
theorem jInAssign_agrees (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand)
    (hA : smp.input.a = shdP_incTA x rnd) (hH : smp.input.h ch = shdP_incTH P.statement P.embeddingDigest x rnd ch)
    (hT : smp.token = shdP_epTable (Hdr := Unit) P.stageTag x epR) (hist : Hist) (c : Block.Cm) (hc : c ≠ .out)
    (z : Block.ZClaim) :
    jInAssign P smp ch hist c z = incCsL P.stageTag P.statement P.embeddingDigest x epR rnd ch c z := by
  cases c with
  | a =>
    show ZK60.Exec.Link.claimSem shdP_U smp.input.a.rows.length 12 0 (tabMat smp.input.a.rows.length 12 smp.input.a.rows) z =
      ZK60.Exec.Link.claimSem shdP_U 41 12 0 (tabMat 41 12 (shdP_incTA x rnd).rows) z
    rw [hA]
    exact claimSem_rows 12 _ 41 (shdP_incTA_rows_len x rnd) z
  | h =>
    show ZK60.Exec.Link.claimSem shdP_U (smp.input.h ch).rows.length 12 0
        (tabMat (smp.input.h ch).rows.length 12 (smp.input.h ch).rows) z =
      ZK60.Exec.Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_incTH P.statement P.embeddingDigest x rnd ch).rows) z
    rw [hH]
    exact claimSem_rows 12 _ 76 (shdP_incTH_rows_len P.statement P.embeddingDigest x rnd ch) z
  | inp =>
    show ZK60.Exec.Link.claimSem shdP_U smp.token.rows.length 8 0 (tabMat smp.token.rows.length 8 smp.token.rows) z =
      ZK60.Exec.Link.claimSem shdP_U 6 8 0 (tabMat 6 8 (shdP_epTable (Hdr := Unit) P.stageTag x epR).rows) z
    rw [hT]
    exact claimSem_rows 8 _ 6 (shdP_epTable_rows_length (Hdr := Unit) P.stageTag x epR) z
  | out => exact absurd rfl hc

/-! ## The unselected slots' `SlotMaskArith` and edges -/

section Unsel

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
  (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (plane : Lane → List Fp) (a : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **`SlotMaskArith` at the unselected IN-C slots** `0`, `2`, `3`, under the guard, for any reader that agrees with
the legacy one off `.out`. -/
theorem inc_unsel_maskArith (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdVi tag Rp embDigest bInRow).pub ch) = false)
    (hcs : ∀ hist c z, c ≠ .out → assign hist c z = incCsL tag Rp embDigest x epR rnd ch c z)
    (pair : Fp2) (s : ℕ) (hs : s = 0 ∨ s = 2 ∨ s = 3) (hist : Hist) (acc : Acc) (dr : List Fp2)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch)).draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14 s)).define s hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14 s)) assign jIncSel plane pair 4 a bRe bIm uRe uIm salts
      s hist acc df c := by
  have hs4 : s < 4 := by omega
  have hsel : jIncSel s = none := by
    rcases hs with rfl | rfl | rfl <;> rfl
  have hno := inc_tabs_noOut tag Rp embDigest bInRow _ s hs hist dr hdrLen hdrCan df hdef
  have hleg := inc_legacy_facts tag Rp embDigest bInRow x epR rnd ch hchLen hchCan hbad s hs4
    (fun h => absurd h (by omega)) hist dr hdrLen hdrCan df hdef
  refine standalone_maskArith _ (incElog (shdVi tag Rp embDigest bInRow).pub 14) assign jIncSel plane pair 4 a bRe
    bIm uRe uIm salts (incCsL tag Rp embDigest x epR rnd ch) s hist acc df c hsel
    (inc_kind tag Rp embDigest bInRow _ _ s hs4) ?_ (fun p hp z => hcs hist p.cm z (hno p hp)) hleg
  obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)
  change 1 ≤ ((incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomSlots.getD s (0, 0, 0)).2.2
  rw [hsl]
  rcases hs with rfl | rfl | rfl <;> decide

/-- **`EdgeMaskArith` at the unselected IN-C slots**, at every cursor. -/
theorem inc_edge_unsel (H : HIn → Dig) (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdVi tag Rp embDigest bInRow).pub ch) = false)
    (hcs : ∀ hist c z, c ≠ .out → assign hist c z = incCsL tag Rp embDigest x epR rnd ch c z)
    (s : ℕ) (hs : s = 0 ∨ s = 2 ∨ s = 3) (before : SlotCursor) :
    EdgeMaskArith H ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14) jIncSel assign prepared stage beta gamma alpha 4 a bRe bIm uRe
      uIm salts s before := by
  have hs4 : s < 4 := by omega
  have hsel : jIncSel s = none := by
    rcases hs with rfl | rfl | rfl <;> rfl
  refine ⟨?_, ?_⟩
  · refine ShapeOkJ.shapeOk_of 4 _ s hs4 ?_
    obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)
    change ShapeOkJ.TripleOk ((incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomSlots.getD s (0, 0, 0))
    rw [hsl]
    rcases hs with rfl | rfl | rfl <;> decide
  · rw [hsel]
    intro df hdf
    exact inc_unsel_maskArith tag Rp embDigest bInRow x epR rnd ch assign (ConcreteSlots.scheduledPlane prepared stage)
      a bRe bIm uRe uIm salts hchLen hchCan hbad hcs Fp2.zero s hs _ before.acc _ (chalVec_length H _ before.tr)
      (chalVec_canon H _ before.tr) df hdf _

end Unsel

/-! ## At J's instance -/

/-- At the public pin `embeddingFold = embFoldL`, J's IN-C verifier IS the legacy `shdVi`. -/
theorem inInstanceV_eq (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
  show shdP_incV P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow = _
  rw [hEmb]

/-- **J's IN-C unselected edges**: `EdgeMaskArith` at slots `0`, `2`, `3`, at every cursor, on J's reader
`jInAssign`, at a sample with the legacy tables, under the guard. -/
theorem inc_edge_unsel_J (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (smp : NativeWiring.NativeSample) (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand)
    (hA : smp.input.a = shdP_incTA x rnd) (hH : ∀ ch, smp.input.h ch = shdP_incTH P.statement P.embeddingDigest x rnd ch)
    (hT : smp.token = shdP_epTable (Hdr := Unit) P.stageTag x epR)
    (H : HIn → Dig) (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) (ch : List Fp2)
    (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub ch) = false)
    (a : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (s : ℕ) (hs : s = 0 ∨ s = 2 ∨ s = 3) (before : SlotCursor) :
    EdgeMaskArith H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp ch) prepared stage beta gamma
      alpha 4 a bRe bIm uRe uIm salts s before := by
  rw [inInstanceV_eq P hEmb] at hbad ⊢
  exact inc_edge_unsel P.stageTag P.statement P.embeddingDigest P.inRow x epR rnd ch (jInAssign P smp ch) a bRe bIm
    uRe uIm salts H prepared stage beta gamma alpha hchLen hchCan hbad
    (fun hist c z hc => jInAssign_agrees P smp ch x epR rnd hA (hH ch) hT hist c hc z) s hs before

/-! ## Non-vacuity -/

/-- Witness: slot `3`'s private table (`.h`) is not `.out`; failure fixture: slot `1`'s `B_in` table is. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Priv
  premises p := p = ⟨.h, [], 0, [], 0, 0⟩
  honestAccepts p := p.cm ≠ .out ∧ ¬ ((⟨.out, [], 0, [], 0, 0⟩ : Priv).cm ≠ .out)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨.h, [], 0, [], 0, 0⟩, rfl, ?_⟩
  show _ ∧ _
  refine ⟨?_, fun h => h rfl⟩
  intro h
  cases h

end ZK60.Lib.SegmentRun.JHonest.IncSlotsJ
