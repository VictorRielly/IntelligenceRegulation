/-
Stage IN-C's selected slot `1` (lane `.output`): `MaskTrueJ.SlotMaskArith` at J's slot data, at ANY boundary mask row
(the deployed one is `128`), from the legacy `HonestShield.inc_slot1_arith` at mask row `32` (item 1 of the J8 lane
record, session 13).

Route. J's slot polynomial never reads the `.out` table's mask row (`SelectedRetargetJ`), so it equals the legacy
`slotPolyK` at the bInRow-`32` definition on a GHOST legacy randomness: J's `IncRand` with the `B_in` mask rows
`32`, `33` constant at the consumed pair's limbs (`ghostRnd`). There the legacy `B_in` matrix's data rows hold J's
source plane (`hPl`) and its two mask rows the pair, so the legacy claim value of the `.out` table IS J's terminal
(`PlaneTermJ.terminal_claimSem`, `a = 5`, `c = 14`, `R = 38`, `m = 32`).

* `ghostRnd`, `bY`, `bY_data`, `bY_plane`, `bY_mask0`, `bY_mask1`: the ghost matrix.
* `incDefQZC_regeo`: the slot-`1` definition returns at one mask row iff at another.
* `inc_slot1_poly_eq`: J's slot polynomial IS the ghost legacy `slotPolyK` at bInRow `32`.
* `inc_slot1_maskArith`: `SlotMaskArith` at slot `1`, any pair that is canonical.

Non-vacuity: at an all-zero `IncRand` and the pair `(0, 1)`, the ghost mask rows read the real and the imaginary limb;
failure control: those limbs differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SelectedRetargetJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSlotsJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IncSlot1J

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Exec.StageCheck (supp kI)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ (incCsL inc_kind)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (terminal_claimSem)

/-! ## 1. The ghost `B_in` matrix -/

section Ghost

variable (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ) (rnd : IncRand) (pair : Fp2)

/-- **The ghost randomness**: the `B_in` mask rows `32`, `33` constant at the pair's limbs. -/
noncomputable def ghostRnd : IncRand :=
  { rnd with bMask := fun j _ => if (j : ℕ) = 0 then pair.c0.toGF else pair.c1.toGF }

/-- A table's rows read in `K`. -/
noncomputable def bY (T : Table) : ℕ → ℕ → shdP_K :=
  fun i t => algebraMap GF shdP_K ((T.rows.getD i []).getD t Fp.zero).toGF

theorem bY_data (r t : ℕ) (hr : r < 38) (ht : t < 16384) :
    bY (shdP_incTB Rp x (ghostRnd rnd pair)) r t =
      algebraMap GF shdP_K (shdP_incTBData Rp x (ghostRnd rnd pair) ⟨r, hr⟩ ⟨t, ht⟩).toGF := by
  have h := tabMat_mkRows (K := shdP_K) 38 14 256 (shdP_incTBData Rp x (ghostRnd rnd pair))
    (ghostRnd rnd pair).bPads ⟨r, hr⟩ ⟨t, ht⟩
  unfold tabMat at h
  exact h

/-- The plane fact the bridge reads: J's `.output` plane is the input embedding, flattened token-major over `4096`
padded channels (zero past channel `3072`). -/
def PlaneIsEmb (plane : List Fp) : Prop :=
  ∀ i (hi : i < 524288), plane.getD i Fp.zero =
    if hc : i % 4096 < 3072 then Fp.fromI64 (Rp.inp.emb (x ⟨i / 4096, show i / 4096 < 128 by omega⟩) ⟨i % 4096, hc⟩)
    else Fp.zero

theorem bY_plane (plane : List Fp) (hPl : PlaneIsEmb Rp x plane) :
    ∀ r < 2 ^ 5, ∀ t < 2 ^ 14, bY (shdP_incTB Rp x (ghostRnd rnd pair)) r t =
      algebraMap GF shdP_K (plane.getD (r * 2 ^ 14 + t) Fp.zero).toGF := by
  intro r hr t ht
  have hr32 : r < 32 := hr
  have ht' : t < 16384 := ht
  rw [bY_data Rp x rnd pair r t (by omega) ht', show (2 : ℕ) ^ 14 = 16384 by norm_num,
    hPl (r * 16384 + t) (by omega)]
  unfold shdP_incTBData
  dsimp only
  rw [dif_pos hr32]

theorem bY_mask0 : ∀ t < 2 ^ 14, bY (shdP_incTB Rp x (ghostRnd rnd pair)) 32 t =
    algebraMap GF shdP_K pair.c0.toGF := by
  intro t ht
  rw [bY_data Rp x rnd pair 32 t (by omega) ht]
  unfold shdP_incTBData
  dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  simp [ghostRnd, Fp.toGF_ofGF]

theorem bY_mask1 : ∀ t < 2 ^ 14, bY (shdP_incTB Rp x (ghostRnd rnd pair)) 33 t =
    algebraMap GF shdP_K pair.c1.toGF := by
  intro t ht
  rw [bY_data Rp x rnd pair 33 t (by omega) ht]
  unfold shdP_incTBData
  dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  simp [ghostRnd, Fp.toGF_ofGF]

end Ghost

/-! ## 2. The slot-`1` definition at another mask row -/

/-- **The slot-`1` definition returns at one geometry iff at another** (its refusals read only the draws). -/
theorem incDefQZC_regeo (I : IncPub) (G G' : IncGeo) (cx : IncCtx) (dr : List Fp2) (hlen : dr.length = 17)
    (hcan : ∀ a ∈ dr, a.Canon) (hti : I.tiLog = 12) (df : SlotDef) (hdef : incDefQZC I G cx dr = .ok df) :
    ∃ df', incDefQZC I G' cx dr = .ok df' := by
  let y : Fin 17 → shdP_K := vecK shdP_U 17 dr
  have hwords : stgWords shdP_U shdP_hbij y = dr := stgWords_toK shdP_U shdP_hbij shdP_hU dr hcan 17 hlen
  have hne : ∀ i ∈ Z_range 17 I.tiLog 5, y i ≠ 0 := by
    intro i hi hy0
    obtain ⟨msg, hmsg⟩ := incDefQZC_err shdP_U shdP_hbij shdP_hU I G cx y ⟨i, hi, hy0⟩
    rw [hwords] at hmsg
    rw [hmsg] at hdef
    cases hdef
  have hok := incDefQZC_ok shdP_U shdP_hbij shdP_hU I G' cx (by omega) y hne
  dsimp only at hok
  rw [hwords] at hok
  exact ⟨_, hok⟩

/-- A word read from a canonical list (or the zero default) is canonical. -/
theorem fp2GetD_canon (l : List Fp2) (hl : ∀ a ∈ l, a.Canon) (k : ℕ) : (l.getD k Fp2.zero).Canon := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => exact Fp2.canon_zero
  | some v => exact hl v (List.mem_of_getElem? h)

/-! ## 3. J's slot-`1` polynomial is the ghost legacy one -/

section Slot1

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (b : ℕ)
  (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)

/-- The ghost legacy reader. -/
noncomputable abbrev ghostCs (pair : Fp2) : Block.Cm → Block.ZClaim → shdP_K :=
  incCs (shdP_incTA x (ghostRnd rnd pair)) (shdP_incTH Rp embDigest x (ghostRnd rnd pair) ch)
    (shdP_epTable (Hdr := Unit) tag x epR) (shdP_incTB Rp x (ghostRnd rnd pair))

theorem incCs_a (TA TH TE TB : Table) :
    incCs TA TH TE TB .a = ZK60.Exec.Link.claimSem shdP_U 41 12 0 (tabMat 41 12 TA.rows) := rfl

theorem incCs_h (TA TH TE TB : Table) :
    incCs TA TH TE TB .h = ZK60.Exec.Link.claimSem shdP_U 76 12 0 (tabMat 76 12 TH.rows) := rfl

theorem incCs_out (TA TH TE TB : Table) :
    incCs TA TH TE TB .out = ZK60.Exec.Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB.rows) := rfl

/-- The ghost leaves `TA` unchanged. -/
theorem ghost_TA (pair : Fp2) : shdP_incTA x (ghostRnd rnd pair) = shdP_incTA x rnd := by
  unfold shdP_incTA
  rw [show shdP_incTAData x (ghostRnd rnd pair) = shdP_incTAData x rnd from rfl]
  rfl

/-- The ghost leaves `TH` unchanged. -/
theorem ghost_TH (pair : Fp2) :
    shdP_incTH Rp embDigest x (ghostRnd rnd pair) ch = shdP_incTH Rp embDigest x rnd ch := by
  unfold shdP_incTH
  rw [show shdP_incTHData Rp embDigest x (ghostRnd rnd pair) ch = shdP_incTHData Rp embDigest x rnd ch from rfl]
  rfl

/-- The row logs at any mask row. -/
theorem inc_rowLog (cx : IncCtx) (e : ℕ) (c : Block.Cm) :
    rowLog (atLog ((shdVi tag Rp embDigest b).bp cx) e) c =
      match c with
      | .a | .h => (shdP_incPub Rp embDigest (embFoldL Rp.inp)).lt
      | _ => e := by
  cases c <;> rfl

/-- Slot `1`'s shape at any mask row. -/
theorem inc_slotShape1 (cx : IncCtx) : slotShape ((shdVi tag Rp embDigest b).bp cx) 1 = (12, 1, 4) := by
  obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)
  change (incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).geomSlots.getD 1 (0, 0, 0) = _
  rw [hsl]
  rfl

/-- Slot `1`'s variable count does not depend on the mask row. -/
theorem inc_slotN1 (b' : ℕ) (cx : IncCtx) :
    slotN ((shdVi tag Rp embDigest b).bp cx) 1 = slotN ((shdVi tag Rp embDigest b').bp cx) 1 := by
  simp only [slotN, inc_slotShape1]

/-- **J's slot-`1` polynomial IS the ghost legacy `slotPolyK` at mask row `32`**, re-indexed along `inc_slotN1`. -/
theorem inc_slot1_poly_eq (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (assign : Block.Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ c z, c ≠ .out → assign c z = incCsL tag Rp embDigest x epR rnd ch c z)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .output).length) (hPl : PlaneIsEmb Rp x (plane .output))
    (pair : Fp2) (hpair : pair.Canon) (dr : List Fp2) (hdl : dr.length = 17) (hdrCan : ∀ a ∈ dr, a.Canon)
    (df df' : SlotDef)
    (hd : incDefQZC (shdVi tag Rp embDigest b).pub (shdP_incGeo b) (incCtx (shdVi tag Rp embDigest b).pub ch) dr =
      .ok df)
    (hd' : incDefQZC (shdVi tag Rp embDigest b).pub (shdP_incGeo 32) (incCtx (shdVi tag Rp embDigest b).pub ch) dr =
      .ok df') :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
        (atLog ((shdVi tag Rp embDigest b).bp (incCtx (shdVi tag Rp embDigest b).pub ch))
          (incElog (shdVi tag Rp embDigest b).pub 14 1)) assign (jIncSel 1) plane pair 1 df =
      fun y : Fin (slotN ((shdVi tag Rp embDigest b).bp (incCtx (shdVi tag Rp embDigest b).pub ch)) 1) → shdP_K =>
        slotPolyK ((shdVi tag Rp embDigest 32).bp (incCtx (shdVi tag Rp embDigest b).pub ch))
          (incElog (shdVi tag Rp embDigest b).pub 14) (ghostCs tag Rp embDigest x epR rnd ch pair) 1 df'
          (fun i => y (Fin.cast (inc_slotN1 tag Rp embDigest b 32 (incCtx (shdVi tag Rp embDigest b).pub ch)).symm
            i)) := by
  let I := (shdVi tag Rp embDigest b).pub
  let cx := incCtx I ch
  let L := incLay I 14
  let Pl := atLog ((shdVi tag Rp embDigest 32).bp cx) (incElog I 14 1)
  have hti : I.tiLog = 12 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).1
  have htBits : I.tBits = 7 := by show clog2 128 = 7; exact shdP_clog2_128
  have hbInLog : I.bInLog = 19 := shdN_bIn tag Rp embDigest (embFoldL Rp.inp) b
  have hdfb := incDefQZC_eq_of_ok I (shdP_incGeo b) cx hti dr hdl hdrCan df hd
  have hdf' := incDefQZC_eq_of_ok I (shdP_incGeo 32) cx hti dr hdl hdrCan df' hd'
  let p : Priv := ⟨.out, [(0, Fp2.one)], I.bInLog, rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb, b, 0⟩
  let l : List Tab := [
      .eq (dr.take I.tiLog) 0,
      .pub (supp I.tokens (2 ^ I.tiLog)),
      .pub (supp 1 (2 ^ I.tiLog)),
      .pub ((List.range (2 ^ I.tiLog)).map (fun t => if I.isTemplate t then Fp2.one else Fp2.zero)),
      .pub ((List.range (2 ^ I.tiLog)).map (fun t => kI (I.kappa t))),
      .pub ((List.range (2 ^ I.tiLog)).map (fun t => if I.ctlQ t then cx.beta.mul cx.beta else Fp2.zero)),
      .priv ⟨.a, [(L.aOff incA_TOK, Fp2.one)], L.aLog.getD incA_TOK 0,
        rhoC 0 (L.aLog.getD incA_TOK 0), L.aMaskBase + 2 * (L.prefixA 1 + 0), 0⟩,
      .priv ⟨.h, [((L.hOff incH_Q).1, Fp2.one), ((L.hOff incH_Q).2, Block.fp2U)],
        L.hLog.getD incH_Q 0, rhoC 0 (L.hLog.getD incH_Q 0), L.hMaskBase + 2 * (L.prefixH 1 + 0), 0⟩]
  have ht : df.tabs = l ++ [.priv p] := by rw [hdfb]; rfl
  have ht' : df'.tabs = l ++ [.priv (withRow p 32)] := by rw [hdf']; rfl
  have hpoly : df.poly = df'.poly := by rw [hdfb, hdf']
  have hlcm : ∀ q, Tab.priv q ∈ l → q.cm = .a ∨ q.cm = .h := by
    intro q hq
    simp only [l, List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
    intro q hq
    rcases hlcm q hq with h | h <;> rw [h] <;> exact fun h' => by cases h'
  have hag : ∀ q, Tab.priv q ∈ l → ∀ z, assign q.cm z = ghostCs tag Rp embDigest x epR rnd ch pair q.cm z := by
    intro q hq z
    rcases hlcm q hq with h | h
    · rw [h, hcs .a z (fun h' => by cases h'), incCsL, incCs_a, ghostCs, incCs_a, ghost_TA]
    · rw [h, hcs .h z (fun h' => by cases h'), incCsL, incCs_h, ghostCs, incCs_h, ghost_TH]
  have hrow : ∀ c, rowLog (atLog ((shdVi tag Rp embDigest b).bp cx) (incElog I 14 1)) c = rowLog Pl c := by
    intro c
    rw [inc_rowLog tag Rp embDigest b cx, inc_rowLog tag Rp embDigest 32 cx]
  have hshb : slotShape (atLog ((shdVi tag Rp embDigest b).bp cx) (incElog I 14 1)) 1 =
      slotShape ((shdVi tag Rp embDigest 32).bp cx) 1 := by
    rw [inc_slotShape1 tag Rp embDigest 32 cx]
    exact inc_slotShape1 tag Rp embDigest b cx
  funext y
  unfold ConcreteSlots.slotPolynomial slotPolyK
  dsimp only
  rw [stgWords_cast _ _ (inc_slotN1 tag Rp embDigest b 32 cx) y, hshb]
  have hwc := stgWords_canon shdP_U shdP_hbij y
  have hwl := stgWords_length shdP_U shdP_hbij y
  have hsh32 := inc_slotShape1 tag Rp embDigest 32 cx
  have hes : ∀ e ∈ (stgWords shdP_U shdP_hbij y).drop (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1,
      e.Canon :=
    fun e he => hwc e (List.mem_of_mem_drop he)
  have hext : (withRow p 32).extRound <
      ((stgWords shdP_U shdP_hbij y).drop (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1).length := by
    rw [List.length_drop, hwl]
    simp only [slotN]
    rw [hshb, hsh32]
    show 0 < 12 + 1 - 12
    omega
  have hpl : (claimPoint (withRow p 32) ((stgWords shdP_U shdP_hbij y).take
      (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1)).length = 5 + 14 := by
    simp [claimPoint, withRow, p, rhoC, fixedC, cx, incCtx, hti, htBits, hchLen]
  have hpc : ∀ v ∈ claimPoint (withRow p 32) ((stgWords shdP_U shdP_hbij y).take
      (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1), v.Canon := by
    intro v hv
    simp only [claimPoint, List.mem_map] at hv
    obtain ⟨co, hco, rfl⟩ := hv
    simp only [withRow, p, List.mem_append, rhoC, fixedC, List.mem_map] at hco
    rcases hco with ⟨k, -, rfl⟩ | ⟨w, hw, rfl⟩
    · exact fp2GetD_canon _ (fun a ha => hwc a (List.mem_of_mem_take ha)) k
    · exact hchCan w (List.mem_of_mem_drop hw)
  obtain ⟨T, hT, hTc, hcl⟩ := terminal_claimSem shdP_U shdP_hU 38 5 14 32
    (bY (shdP_incTB Rp x (ghostRnd rnd pair))) Pl
    (withRow p 32) rfl (by show I.bInLog = 5 + 14; rw [hbInLog]) rfl rfl (by norm_num) (by norm_num) (by norm_num)
    (plane .output) (by norm_num; exact hfit) pair hpair _ _ hes hext hpl hpc
    (bY_plane Rp x rnd pair (plane .output) hPl) (bY_mask0 Rp x rnd pair) (bY_mask1 Rp x rnd pair)
  have hval : ofK shdP_U shdP_hbij (ghostCs tag Rp embDigest x epR rnd ch pair p.cm
      (buildClaim Pl (withRow p 32)
        (claimPoint p ((stgWords shdP_U shdP_hbij y).take (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1))
        (oneMinusProd ((stgWords shdP_U shdP_hbij y).drop (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1))
        (maskCoef ((stgWords shdP_U shdP_hbij y).drop (slotShape ((shdVi tag Rp embDigest 32).bp cx) 1).1)
          p.extRound) Fp2.zero)) =
      T.value pair := by
    refine Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) hTc ?_
    rw [toK_ofK, show p.cm = .out from rfl, ghostCs, incCs_out]
    exact hcl
  rw [show jIncSel 1 = some .output from rfl,
    privateWords_retarget _ Pl hrow assign (ghostCs tag Rp embDigest x epR rnd ch pair) .output plane pair l p 32 df
      _ _ T ht rfl hl hag (by rw [terminalFor_withRow] at hT; exact hT) hval,
    ht, tabVals_last_priv _ _ _ p (withRow p 32) l 0, ← ht', hpoly]
  rfl

end Slot1

/-! ## Non-vacuity -/

/-- An all-zero `IncRand` (a concrete fixture). -/
noncomputable def zeroRnd : IncRand :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Fp.zero, fun _ => default, fun _ _ => 0, fun _ _ => 0, fun _ => (0, 0),
    fun _ _ => Fp.zero, fun _ => default, fun _ _ => 0, fun _ _ => 0, fun _ _ => Fp.zero, fun _ => default,
    fun _ _ => Fp2.zero, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => default⟩

/-- Witness: at the pair `(0, 1)` the ghost mask rows of `zeroRnd` read the real limb (row `0`) and the imaginary
limb (row `1`); failure control: the two limbs differ, so a ghost reading the real limb on both rows is not this one. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises q := q = ⟨Fp.zero, Fp.one⟩
  honestAccepts q := (ghostRnd zeroRnd q).bMask 0 0 = q.c0.toGF ∧ (ghostRnd zeroRnd q).bMask 1 0 = q.c1.toGF ∧
    q.c1 ≠ q.c0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨Fp.zero, Fp.one⟩, rfl, ?_, ?_, ?_⟩
  · simp [ghostRnd]
  · simp [ghostRnd]
  · decide

end ZK60.Lib.SegmentRun.JHonest.IncSlot1J
