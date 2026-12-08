/-
Stage OUT-C's selected slot `0` (lane `.input`): `MaskTrueJ.SlotMaskArith` at J's slot data, at ANY boundary mask row
(the deployed one is `128`), from the legacy `HonestShield.outc_slot0_arith` at mask row `32` (item 2 of the J8 lane
record, session 14). The route is IN-C slot `1`'s (`IncSlot1J`).

J's slot polynomial never reads the `.inp` table's mask row (`SelectedRetargetJ`), so it equals the legacy `slotPolyK`
at the bOutRow-`32` definition on a GHOST boundary table: the honest legacy constructor `shdP_outcBndTable` at the
final trajectory state `w.y25`, with its mask rows `32`, `33` constant at the consumed pair's limbs (`ghostBnd`).
There the data rows hold J's source plane (`PlaneIsOut`) and the mask rows the pair, so the legacy claim value of the
`.inp` table IS J's terminal (`PlaneTermJ.terminal_claimSem`, `a = 5`, `c = 14`, `R = 38`, `m = 32`); the ghost meets
`BndTableSpec` (`shdP_outcBndTable_spec`), which `outc_slot0_arith` reads.

* `ghostBnd`, `ghostTB`, `bYo_data`, `PlaneIsOut`, `bYo_plane`, `bYo_mask0`, `bYo_mask1`: the ghost matrix.
* `outc_slot0_poly_eq`: J's slot polynomial IS the ghost legacy `slotPolyK` at bOutRow `32`.
* `outc_slot0_maskArith`: `SlotMaskArith` at slot `0`, any canonical pair.

Non-vacuity: at the pair `(0, 1)` the ghost mask rows read the real and the imaginary limb; failure control: those
limbs differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSlotsJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.OutcSlot0J

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (terminal_claimSem)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (bY fp2GetD_canon)
open ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ (outcCsL tb0)

/-! ## 1. The ghost boundary table -/

section Ghost

variable (y : shieldS0.Pos → ℤ) (pair : Fp2)

/-- **The ghost boundary randomness**: mask rows `32`, `33` constant at the pair's limbs (the rest zero). -/
noncomputable def ghostBnd : BndRand where
  bMask := fun j _ => if (j : ℕ) = 0 then pair.c0.toGF else pair.c1.toGF
  bProx := fun _ _ => 0
  bPads := fun _ _ => Fp.zero
  bSalts := fun _ => List.Vector.replicate 32 0

/-- The ghost boundary table: the honest legacy constructor at `y` and `ghostBnd`. -/
noncomputable abbrev ghostTB : Table := shdP_outcBndTable y (ghostBnd pair)

theorem bYo_data (r t : ℕ) (hr : r < 38) (ht : t < 16384) :
    bY (ghostTB y pair) r t = algebraMap GF shdP_K (shdP_outcBndData y (ghostBnd pair) ⟨r, hr⟩ ⟨t, ht⟩).toGF := by
  have h := tabMat_mkRows (K := shdP_K) 38 14 256 (shdP_outcBndData y (ghostBnd pair)) (ghostBnd pair).bPads
    ⟨r, hr⟩ ⟨t, ht⟩
  unfold tabMat at h
  exact h

/-- The plane fact the bridge reads: J's OUT-C `.input` plane is the state `y`, flattened token-major over `4096`
padded channels (zero past channel `3072`). -/
def PlaneIsOut (plane : List Fp) : Prop :=
  ∀ i (hi : i < 524288), plane.getD i Fp.zero =
    if hc : i % 4096 < 3072 then Fp.fromI64 (y (⟨i / 4096, show i / 4096 < 128 by omega⟩, ⟨i % 4096, hc⟩))
    else Fp.zero

theorem bYo_plane (plane : List Fp) (hPl : PlaneIsOut y plane) :
    ∀ r < 2 ^ 5, ∀ t < 2 ^ 14, bY (ghostTB y pair) r t =
      algebraMap GF shdP_K (plane.getD (r * 2 ^ 14 + t) Fp.zero).toGF := by
  intro r hr t ht
  have hr32 : r < 32 := hr
  have ht' : t < 16384 := ht
  rw [bYo_data y pair r t (by omega) ht', show (2 : ℕ) ^ 14 = 16384 by norm_num, hPl (r * 16384 + t) (by omega)]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_left hr32]

theorem bYo_mask0 : ∀ t < 2 ^ 14, bY (ghostTB y pair) 32 t = algebraMap GF shdP_K pair.c0.toGF := by
  intro t ht
  rw [bYo_data y pair 32 t (by omega) ht]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [ghostBnd, Fp.toGF_ofGF]

theorem bYo_mask1 : ∀ t < 2 ^ 14, bY (ghostTB y pair) 33 t = algebraMap GF shdP_K pair.c1.toGF := by
  intro t ht
  rw [bYo_data y pair 33 t (by omega) ht]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [ghostBnd, Fp.toGF_ofGF]

end Ghost

/-! ## 2. J's slot-`0` polynomial is the ghost legacy one -/

section Slot0

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (b : ℕ)
  {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x) (rnd : OutcRand)

/-- The ghost legacy reader. -/
noncomputable abbrev ghostCsO (gamma alpha pair : Fp2) : Block.Cm → Block.ZClaim → shdP_K :=
  outcCs (shdP_outcTA Rp w rnd) (shdP_outcTH Rp w rnd gamma alpha) (ghostTB w.y25 pair)

theorem outcCs_a (TA TH TB : Table) :
    outcCs TA TH TB .a = ZK60.Exec.Link.claimSem shdP_U 76 12 0 (tabMat 76 12 TA.rows) := rfl

theorem outcCs_inp (TA TH TB : Table) :
    outcCs TA TH TB .inp = ZK60.Exec.Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB.rows) := rfl

/-- The row logs at any mask row. -/
theorem outc_rowLog (v e : ℕ) (c : Block.Cm) :
    rowLog (atLog (shdVo tag Rp wDigest b v).bp e) c =
      match c with
      | .a | .h => (rcVerdict (shdP_outcPub Rp wDigest) v).lt
      | _ => e := by
  cases c <;> rfl

/-- Slot `0`'s shape at any mask row. -/
theorem outc_slotShape0 (v : ℕ) : slotShape (shdVo tag Rp wDigest b v).bp 0 = (12, 1, 2) :=
  shdP_outc_slotShape tag Rp wDigest b v 0

/-- Slot `0`'s variable count does not depend on the mask row. -/
theorem outc_slotN0 (b' v : ℕ) :
    slotN (shdVo tag Rp wDigest b v).bp 0 = slotN (shdVo tag Rp wDigest b' v).bp 0 := by
  simp only [slotN, outc_slotShape0]

/-- **J's slot-`0` polynomial IS the ghost legacy `slotPolyK` at mask row `32`**, re-indexed along `outc_slotN0`. -/
theorem outc_slot0_poly_eq (gamma alpha : Fp2) (assign : Block.Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ c z, c ≠ .inp → assign c z = outcCsL Rp w rnd gamma alpha c z)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .input).length) (hPl : PlaneIsOut w.y25 (plane .input))
    (pair : Fp2) (hpair : pair.Canon) (dr : List Fp2) (df df' : SlotDef)
    (hd : outcDefIO (rcVerdict (shdP_outcPub Rp wDigest) w.v) (shdP_outcGeo b) dr = .ok df)
    (hd' : outcDefIO (rcVerdict (shdP_outcPub Rp wDigest) w.v) (shdP_outcGeo 32) dr = .ok df') :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (shdVo tag Rp wDigest b w.v).bp 14) assign (jOutcSel 0)
        plane pair 0 df =
      fun y : Fin (slotN (shdVo tag Rp wDigest b w.v).bp 0) → shdP_K =>
        slotPolyK (shdVo tag Rp wDigest 32 w.v).bp (fun _ => 14) (ghostCsO Rp w rnd gamma alpha pair) 0
          df'
          (fun i => y (Fin.cast (outc_slotN0 tag Rp wDigest b 32 w.v).symm i)) := by
  let O := rcVerdict (shdP_outcPub Rp wDigest) w.v
  let L := outcLay O 14
  let Pl := atLog (shdVo tag Rp wDigest 32 w.v).bp 14
  have hdBits : O.dBits = 12 := (shdP_outcPub_logs Rp wDigest).2.2.2
  have htBits : O.tBits = 7 := by unfold OutcPub.tBits; exact shdP_clog2_128
  have hbOutLog : O.bOutLog = 19 := by
    show Nat.log2 (128 * 4096) = 19
    rw [show (128 * 4096 : ℕ) = 2 ^ 19 by norm_num, Nat.log2_two_pow]
  have hdfb := (Except.ok.inj ((outcDefIO_ok O (shdP_outcGeo b) dr).symm.trans hd)).symm
  have hdf' := (Except.ok.inj ((outcDefIO_ok O (shdP_outcGeo 32) dr).symm.trans hd')).symm
  let p : Priv := ⟨.inp, [(0, Fp2.one)], O.bOutLog, fixedBits O.verdictRow O.tBits ++ rhoC 0 O.dBits, b, 0⟩
  let l : List Tab := [
      .eq (dr.take O.dBits) 0,
      .priv ⟨.a, [(L.aOff ocC_X, Fp2.one)], L.aLog.getD ocC_X 0,
        fixedC (List.replicate O.lift Fp2.zero) ++ rhoC 0 O.dBits, L.aMaskBase + 2 * (L.prefixA 0 + 0), 0⟩]
  have ht : df.tabs = l ++ [.priv p] := by rw [hdfb]; rfl
  have ht' : df'.tabs = l ++ [.priv (withRow p 32)] := by rw [hdf']; rfl
  have hpoly : df.poly = df'.poly := by rw [hdfb, hdf']
  have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .input := by
    intro q hq
    simp only [l, List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hq
    subst hq
    exact fun h' => by cases h'
  have hag : ∀ q, Tab.priv q ∈ l → ∀ z, assign q.cm z = ghostCsO Rp w rnd gamma alpha pair q.cm z := by
    intro q hq z
    simp only [l, List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hq
    subst hq
    rw [hcs .a z (fun h' => by cases h')]
    rfl
  have hrow : ∀ c, rowLog (atLog (shdVo tag Rp wDigest b w.v).bp 14) c = rowLog Pl c := by
    intro c
    rw [outc_rowLog tag Rp wDigest b, outc_rowLog tag Rp wDigest 32]
  have hshb : slotShape (atLog (shdVo tag Rp wDigest b w.v).bp 14) 0 = slotShape (shdVo tag Rp wDigest 32 w.v).bp 0 := by
    rw [outc_slotShape0 tag Rp wDigest 32]
    exact outc_slotShape0 tag Rp wDigest b w.v
  funext y
  unfold ConcreteSlots.slotPolynomial slotPolyK
  dsimp only
  rw [stgWords_cast _ _ (outc_slotN0 tag Rp wDigest b 32 w.v) y, hshb]
  have hwc := stgWords_canon shdP_U shdP_hbij y
  have hwl := stgWords_length shdP_U shdP_hbij y
  have hsh32 := outc_slotShape0 tag Rp wDigest 32 w.v
  have hes : ∀ e ∈ (stgWords shdP_U shdP_hbij y).drop (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1, e.Canon :=
    fun e he => hwc e (List.mem_of_mem_drop he)
  have hext : (withRow p 32).extRound <
      ((stgWords shdP_U shdP_hbij y).drop (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1).length := by
    rw [List.length_drop, hwl]
    simp only [slotN]
    rw [hshb, hsh32]
    show 0 < 12 + 1 - 12
    omega
  have hpl : (claimPoint (withRow p 32) ((stgWords shdP_U shdP_hbij y).take
      (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1)).length = 5 + 14 := by
    simp [claimPoint, withRow, p, rhoC, fixedBits, htBits, hdBits]
  have hpc : ∀ v ∈ claimPoint (withRow p 32) ((stgWords shdP_U shdP_hbij y).take
      (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1), v.Canon := by
    intro v hv
    simp only [claimPoint, List.mem_map] at hv
    obtain ⟨co, hco, rfl⟩ := hv
    simp only [withRow, p, List.mem_append, rhoC, fixedBits, List.mem_map] at hco
    rcases hco with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
    · dsimp only
      split_ifs
      · exact Fp2.canon_one
      · exact Fp2.canon_zero
    · exact fp2GetD_canon _ (fun a ha => hwc a (List.mem_of_mem_take ha)) k
  obtain ⟨T, hT, hTc, hcl⟩ := terminal_claimSem shdP_U shdP_hU 38 5 14 32 (bY (ghostTB w.y25 pair)) Pl
    (withRow p 32) rfl (by show O.bOutLog = 5 + 14; rw [hbOutLog]) rfl rfl (by norm_num) (by norm_num)
    (by norm_num) (plane .input) (by norm_num; exact hfit) pair hpair _ _ hes hext hpl hpc
    (bYo_plane w.y25 pair (plane .input) hPl) (bYo_mask0 w.y25 pair) (bYo_mask1 w.y25 pair)
  have hval : ofK shdP_U shdP_hbij (ghostCsO Rp w rnd gamma alpha pair p.cm
      (buildClaim Pl (withRow p 32)
        (claimPoint p ((stgWords shdP_U shdP_hbij y).take (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1))
        (oneMinusProd ((stgWords shdP_U shdP_hbij y).drop (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1))
        (maskCoef ((stgWords shdP_U shdP_hbij y).drop (slotShape (shdVo tag Rp wDigest 32 w.v).bp 0).1)
          p.extRound) Fp2.zero)) =
      T.value pair := by
    refine Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) hTc ?_
    rw [toK_ofK, show p.cm = .inp from rfl, ghostCsO, outcCs_inp]
    exact hcl
  rw [show jOutcSel 0 = some .input from rfl,
    privateWords_retarget _ Pl hrow assign (ghostCsO Rp w rnd gamma alpha pair) .input plane pair l p 32 df
      _ _ T ht rfl hl hag (by rw [terminalFor_withRow] at hT; exact hT) hval,
    ht, tabVals_last_priv _ _ _ p (withRow p 32) l 0, ← ht', hpoly]
  rfl

/-- **`SlotMaskArith` at OUT-C slot `0`**, at any mask row `b`, any canonical pair, any reader agreeing with the
legacy one off `.inp`, on a plane holding the final state `w.y25`. -/
theorem outc_slot0_maskArith (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (hist : Hist)
    (hcs : ∀ c z, c ≠ .inp → assign hist c z = outcCsL Rp w rnd hist.gamma hist.alpha c z)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .input).length) (hPl : PlaneIsOut w.y25 (plane .input))
    (pair : Fp2) (hpair : pair.Canon)
    (a : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (acc : Acc) (dr : List Fp2) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (shdVo tag Rp wDigest b w.v).bp 14).define 0 hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog (shdVo tag Rp wDigest b w.v).bp 14) assign jOutcSel plane pair 8 a bRe bIm uRe uIm salts
      0 hist acc df c := by
  let O := rcVerdict (shdP_outcPub Rp wDigest) w.v
  have hd : outcDefIO O (shdP_outcGeo b) dr = .ok df := hdef
  obtain ⟨df', hd'⟩ : ∃ df', outcDefIO O (shdP_outcGeo 32) dr = .ok df' := ⟨_, outcDefIO_ok O _ dr⟩
  obtain ⟨hdeg, hz, -, hcan'⟩ := outc_slot0_arith tag Rp wDigest 32 w (ghostTB w.y25 pair)
    (shdP_outcBndTable_spec w.y25 Rp.row (ghostBnd pair)) rnd hist.gamma hist.alpha dr hdrCan df' hd'
  have hdfb := (Except.ok.inj ((outcDefIO_ok O (shdP_outcGeo b) dr).symm.trans hd)).symm
  have hdf' := (Except.ok.inj ((outcDefIO_ok O (shdP_outcGeo 32) dr).symm.trans hd')).symm
  have hpoly : df.poly = df'.poly := by rw [hdfb, hdf']
  have hfc := facts_cast _ _ (outc_slotN0 tag Rp wDigest b 32 w.v) _ 2 hdeg hz
  have hd2 : slotD (shdVo tag Rp wDigest b w.v).bp 0 = 2 := by
    unfold slotD
    rw [outc_slotShape0]
  refine standalone_maskArith_of_fun (shdVo tag Rp wDigest b w.v).bp (fun _ => 14) assign jOutcSel plane pair 8 a
    bRe bIm uRe uIm salts 0 hist acc df c _ rfl (by rw [hd2]; norm_num)
    (outc_slot0_poly_eq tag Rp wDigest b w rnd hist.gamma hist.alpha (assign hist) hcs plane hfit hPl pair hpair dr
      df df' hd hd') ⟨?_, hfc.2, by rw [hdfb], fun vals => by rw [hpoly]; exact hcan' vals⟩
  rw [hd2]
  exact hfc.1

end Slot0

/-! ## 3. At J -/

section J

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jOutAssign)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon take_pair_canon)

variable (P : NativeWiring.ShieldInstance) (hOut : P.statement.out.Valid) (smp : NativeWiring.NativeSample)
  {x : shieldS0.Tok → ℕ} (w : OutcWitness P.statement x) (rnd : OutcRand) (hwv : w.v = P.verdict)
  (hA : smp.output.a = shdP_outcTA P.statement w rnd)
  (hH : ∀ ch, smp.output.h ch = shdP_outcTH P.statement w rnd (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero))
  (hfit : 524288 ≤ (ConcreteSlots.scheduledPlane smp.prepared .outC .input).length)
  (hPl : PlaneIsOut w.y25 (ConcreteSlots.scheduledPlane smp.prepared .outC .input))
  (hPC : PairsCanon smp.prepared)
  (A : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

include hwv hA hH hfit hPl hPC in
/-- **`EdgeMaskArith` at OUT-C slot `0`** on J's reader, at every cursor that agrees with the source. -/
theorem outc_edge_sel_J (beta gamma alpha : Fp2) (before : SlotCursor) (hag : before.pairs.agrees smp.prepared) :
    EdgeMaskArith P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel (jOutAssign P smp)
      smp.prepared .outC beta gamma alpha 8 A bRe bIm uRe uIm salts 0 before := by
  have e : outInstanceV P = shdVo P.stageTag P.statement P.weightsDigest P.outRow w.v := by
    rw [hwv]
    rfl
  rw [e]
  refine ⟨OutcSlotsJ.outc_shapeOk_at P.stageTag P.statement P.weightsDigest P.outRow w 0 (by norm_num), ?_⟩
  show ∀ pair next, before.pairs.take .outC .input = some (pair, next) → _
  intro pair next ht df hdf
  exact outc_slot0_maskArith P.stageTag P.statement P.weightsDigest P.outRow w rnd (jOutAssign P smp) _
    (fun c z _ => OutcSlotsJ.jOutAssign_agrees P smp w rnd hA hH _ c z) (ConcreteSlots.scheduledPlane smp.prepared .outC)
    hfit hPl pair (take_pair_canon smp.prepared hPC before.pairs next .outC .input pair hag ht) A bRe bIm uRe uIm salts
    _ _ (chalVec_canon P.H _ before.tr) df hdf _

include hOut hwv hA hH hfit hPl hPC in
/-- **OUT-C's `LoopArithmetic` and `mTrue` conjuncts of `hOutDet`** at a head off the `α` guard, with no open input. -/
theorem outc_cursor_arith_J2 (hm : smp.output.m = mkMTable 8 A bRe bIm uRe uIm salts) (head : EndpointSlotHead)
    (hchCan : ∀ a ∈ head.draws, a.Canon) (hbad : outcAlphaBad head.draws = false)
    (pairs : LivePairs) (census : Census) (hp : pairs.agrees smp.prepared) (hc : pairs.next = census.length) :
    LoopArithmetic P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
      (OutcV.bga head.draws).2.2 shdP_U 8 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
        ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
        (OutcV.bga head.draws).2.2 8 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
            (mA shdP_U smp.output.m 8) j) :=
  OutcSlotsJ.outc_cursor_arith_J P hOut smp w rnd hwv hA hH A bRe bIm uRe uIm salts hm head hchCan hbad
    (fun cur hcp => outc_edge_sel_J P smp w rnd hwv hA hH hfit hPl hPC A bRe bIm uRe uIm salts _ _ _ cur hcp)
    pairs census hp hc

end J

/-! ## 4. The plane at `ShieldSample.prepare` -/

/-- A block of a flattened list of equal-length blocks. -/
theorem take_drop_flatten {α : Type} (n : ℕ) :
    ∀ (L : List (List α)) (k : ℕ), (∀ l ∈ L, l.length = n) → k < L.length →
      ((L.flatten).drop (k * n)).take n = L.getD k []
  | [], k, _, hk => absurd hk (by simp)
  | l :: L, 0, h, _ => by
    rw [List.flatten_cons, Nat.zero_mul, List.drop_zero]
    exact List.take_left' (h l List.mem_cons_self)
  | l :: L, k + 1, h, hk => by
    have hl : l.length = n := h l List.mem_cons_self
    rw [List.flatten_cons, show (k + 1) * n = l.length + k * n by rw [hl]; ring, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left, List.getD_cons_succ]
    exact take_drop_flatten n L k (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
      (by simp only [List.length_cons] at hk; omega)

/-- **The OUT-C `.input` plane of a prepared source is its last trajectory plane.** -/
theorem outC_plane_prepare (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2) :
    ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .outC .input =
      List.ofFn (ShieldSample.planeWord (traj ⟨26, by decide⟩)) := by
  have hmsg : (ShieldSample.prepare traj pr).message =
      (List.ofFn fun k : Fin planes => List.ofFn (ShieldSample.planeWord (traj k))).flatten := by
    simp only [ShieldSample.prepare]
  simp only [ConcreteSlots.scheduledPlane, Stage.site, OwnedSlot.sourcePlane]
  rw [hmsg, show siteRow (sites - 1) = 26 from rfl]
  rw [take_drop_flatten width _ 26 (fun l hl => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      exact List.length_ofFn) (by rw [List.length_ofFn]; decide)]
  have h26 : 26 < planes := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [h26, dite_true, Option.getD_some]

/-- **`PlaneIsOut` at a prepared source whose last plane is `y`.** -/
theorem planeIsOut_prepare (y : shieldS0.Pos → ℤ) (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2)
    (h26 : ∀ p, traj ⟨26, by decide⟩ p = y p) :
    PlaneIsOut y (ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .outC .input) ∧
      524288 ≤ (ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .outC .input).length := by
  rw [outC_plane_prepare]
  refine ⟨fun i hi => ?_, by rw [List.length_ofFn]; exact le_rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hiw : i < width := hi
  simp only [hiw, dite_true, Option.getD_some]
  unfold ShieldSample.planeWord
  dsimp only
  split_ifs with hc
  · rw [h26]
  · rfl

/-! ## Non-vacuity -/

/-- Witness: at the pair `(0, 1)` the ghost mask rows read the real limb (row `0`) and the imaginary limb (row `1`);
failure control: the two limbs differ, so a ghost reading the real limb on both rows is not this one. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises q := q = ⟨Fp.zero, Fp.one⟩
  honestAccepts q := (ghostBnd q).bMask 0 0 = q.c0.toGF ∧ (ghostBnd q).bMask 1 0 = q.c1.toGF ∧ q.c1 ≠ q.c0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨Fp.zero, Fp.one⟩, rfl, ?_, ?_, ?_⟩
  · simp [ghostBnd]
  · simp [ghostBnd]
  · decide

end ZK60.Lib.SegmentRun.JHonest.OutcSlot0J
