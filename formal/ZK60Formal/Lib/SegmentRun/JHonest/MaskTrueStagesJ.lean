/-
The `mTrue` conjunct of `CursorJ.HonestCursorJ`, stage by stage, from `MaskTrueJ.proveLoop_accTrue`.

* `fromAdmissible_masks` / `dSample_masks`: the sampler's three mask tables (IN-C, OUT-C, every block) are `mkMTable`
  (`S = 4 / 8 / 23`) of the sampled draws, by construction.
* `jInAssign`, `jOutAssign`, `jBlkAssign`: the claim readers `NativeWiring.algorithms` passes to
  `ConcreteSlots.slotData` (IN-C: `A`, `H`, token, `.out` sent to `0`; OUT-C: `A`, `H` at the history's γ / α;
  block: `NativeWiring.readBlock`).
* `inSlot_eq_loopD`, `outSlot_eq_loopD`, `blockSlot_eq_loopD`: at a mask table equal to `mkMTable S a ..`, the three
  stage slot-data functions ARE `MaskTrueJ.loopD` with those readers.
* `loop_mTrue`: the generic stage form; `inc_mTrue`, `outc_mTrue`, `blk_mTrue`: the `mTrue` conjunct of `hInDet` /
  `hOutDet` / `hBlkDet` at the slot loop's end, under `LoopMaskArith` at the loop's start cursor (the per-slot inputs,
  still to be discharged with `LoopArithmetic`).

Non-vacuity: the start accumulator is `AccTrue`; failure fixture: an accumulator holding the one-term functional with
the wrong value is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open private readTable readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. The sampled masks are `mkMTable` -/

/-- **The sampler's mask tables** are `mkMTable` of the sampled draws (by construction). -/
theorem fromAdmissible_masks (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    s.input.m = mkMTable 4 d.input.toR13.mA d.input.toR13.mBRe d.input.toR13.mBIm d.input.toR13.mURe
        d.input.toR13.mUIm d.input.toR13.mSalts ∧
      s.output.m = mkMTable 8 d.output.mA d.output.mBRe d.output.mBIm d.output.mURe d.output.mUIm d.output.mSalts ∧
      ∀ k : Fin blocks, (s.middle k).mask = mkMTable 23 (d.block k).mA (d.block k).mBRe (d.block k).mBIm
        (d.block k).mURe (d.block k).mUIm (d.block k).mSalts :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-! ## 2. The stage claim readers and the stage slot data -/

/-- IN-C's claim reader (the one `NativeWiring.algorithms` builds at draws `ch`). -/
noncomputable def jInAssign (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    Hist → Block.Cm → Block.ZClaim → shdP_K :=
  fun _ c z => match c with
    | .a => readTable shdP_U (inInstanceV P).pub.lt s.input.a z
    | .h => readTable shdP_U (inInstanceV P).pub.lt (s.input.h ch) z
    | .inp => readTable shdP_U (inInstanceV P).pub.epLogN s.token z
    | .out => 0

/-- OUT-C's claim reader (`H` at the history's γ / α). -/
noncomputable def jOutAssign (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    Hist → Block.Cm → Block.ZClaim → shdP_K :=
  fun hist c z => match c with
    | .a => readTable shdP_U (outInstanceV P).pub.lt s.output.a z
    | .h => readTable shdP_U (outInstanceV P).pub.lt (s.output.h [hist.gamma, hist.alpha]) z
    | _ => 0

/-- Block `k`'s claim reader. -/
noncomputable def jBlkAssign (s : NativeWiring.NativeSample) (k : Fin blocks) :
    Hist → Block.Cm → Block.ZClaim → shdP_K :=
  readBlock shdP_U (s.middle k)

section Eq

variable (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)

/-- **IN-C's slot data is `loopD`** at an `mkMTable` mask. -/
theorem inSlot_eq_loopD (ch : List Fp2) (a : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (hm : s.input.m = mkMTable 4 a bRe bIm uRe uIm salts) :
    (cfgAlgs P).inSlot s ch = loopD ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P s ch) s.prepared .inC
      4 a bRe bIm uRe uIm salts := by
  funext ix pair
  show ConcreteSlots.slotData shdP_U shdP_hbij _ (jInAssign P s ch) jIncSel
    (ConcreteSlots.scheduledPlane s.prepared .inC) s.input.m pair = _
  rw [hm]
  rfl

/-- **OUT-C's slot data is `loopD`** at an `mkMTable` mask. -/
theorem outSlot_eq_loopD (a : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (hm : s.output.m = mkMTable 8 a bRe bIm uRe uIm salts) :
    (cfgAlgs P).outSlot s = loopD (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      (jOutAssign P s) s.prepared .outC 8 a bRe bIm uRe uIm salts := by
  funext ix pair
  show ConcreteSlots.slotData shdP_U shdP_hbij _ (jOutAssign P s) jOutcSel
    (ConcreteSlots.scheduledPlane s.prepared .outC) s.output.m pair = _
  rw [hm]
  rfl

/-- **Block `k`'s slot data is `loopD`** at an `mkMTable` mask. -/
theorem blockSlot_eq_loopD (k : Fin blocks) (a : Fin 23 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (hm : (s.middle k).mask = mkMTable 23 a bRe bIm uRe uIm salts) :
    (cfgAlgs P).blockSlot s k = loopD ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) (jBlkAssign s k) s.prepared (.block k.val) 23 a bRe bIm uRe uIm salts := by
  funext ix pair
  show ConcreteSlots.slotData shdP_U shdP_hbij _ (jBlkAssign s k) (Blk.selected k.val)
    (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask pair = _
  rw [hm]
  rfl

end Eq

/-! ## 3. The generic stage form -/

/-- **The `mTrue` conjunct at a stage's loop end**, from `LoopMaskArith` at the start cursor (empty accumulator). -/
theorem loop_mTrue (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (hD : D = loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts)
    (M : MTable) (hM : M = mkMTable S a bRe bIm uRe uIm salts)
    (n s0 : ℕ) (cur0 : SlotCursor) (slots : List SlotProof) (cur1 : SlotCursor)
    (hp : cur0.pairs.agrees prepared) (hc : cur0.pairs.next = cur0.census.length) (hacc : cur0.acc = {})
    (hL : LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s0 cur0)
    (h : proveLoop H P elog sel D prepared stage beta gamma alpha n s0 cur0 = .ok (slots, cur1)) :
    ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) S)
          (mA shdP_U M S) j := by
  subst hD hM
  have h0 : AccTrue S (mRowKOf S a) cur0.acc := by
    rw [hacc]
    exact accTrue_empty S _
  exact mTrue_of_accTrue S a bRe bIm uRe uIm salts cur1.acc
    (proveLoop_accTrue H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s0 cur0 slots
      cur1 hp hc hL h0 h)

/-! ## 4. The three stages -/

section Stages

variable (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)

/-- **IN-C**: the `mTrue` conjunct of `hInDet`. -/
theorem inc_mTrue (a : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (hm : s.input.m = mkMTable 4 a bRe bIm uRe uIm salts) (head : EndpointSlotHead) (pairs : LivePairs)
    (census : Census) (hp : pairs.agrees s.prepared) (hc : pairs.next = census.length)
    (hL : LoopMaskArith P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P s head.draws) s.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 a bRe bIm uRe uIm salts 4 0 (slotStart head pairs census))
    (slots : List SlotProof) (cur1 : SlotCursor)
    (h : proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws) s.prepared
      .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head pairs census) = .ok (slots, cur1)) :
    ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j :=
  loop_mTrue P.H _ _ jIncSel (jInAssign P s head.draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 a bRe bIm uRe
    uIm salts _ (inSlot_eq_loopD P s head.draws a bRe bIm uRe uIm salts hm) s.input.m hm 4 0 _ slots cur1 hp hc rfl
    hL h

/-- **OUT-C**: the `mTrue` conjunct of `hOutDet`. -/
theorem outc_mTrue (a : Fin 8 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (hm : s.output.m = mkMTable 8 a bRe bIm uRe uIm salts) (head : EndpointSlotHead) (pairs : LivePairs)
    (census : Census) (beta gamma alpha : Fp2) (hp : pairs.agrees s.prepared) (hc : pairs.next = census.length)
    (hL : LoopMaskArith P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      (jOutAssign P s) s.prepared .outC beta gamma alpha 8 a bRe bIm uRe uIm salts 8 0 (slotStart head pairs census))
    (slots : List SlotProof) (cur1 : SlotCursor)
    (h : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC beta gamma alpha 8 0 (slotStart head pairs census) = .ok (slots, cur1)) :
    ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
          (mA shdP_U s.output.m 8) j :=
  loop_mTrue P.H _ _ jOutcSel (jOutAssign P s) s.prepared .outC beta gamma alpha 8 a bRe bIm uRe uIm salts _
    (outSlot_eq_loopD P s a bRe bIm uRe uIm salts hm) s.output.m hm 8 0 _ slots cur1 hp hc rfl hL h

/-- **Block `k`**: the `mTrue` conjunct of `hBlkDet`. -/
theorem blk_mTrue (k : Fin blocks) (a : Fin 23 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (hm : (s.middle k).mask = mkMTable 23 a bRe bIm uRe uIm salts) (cur0 : SlotCursor)
    (beta gamma alpha : Fp2) (hp : cur0.pairs.agrees s.prepared) (hc : cur0.pairs.next = cur0.census.length)
    (hacc : cur0.acc = {})
    (hL : LoopMaskArith P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) (jBlkAssign s k) s.prepared (.block k.val) beta gamma alpha 23 a bRe bIm uRe uIm salts
      23 0 cur0)
    (slots : List SlotProof) (cur1 : SlotCursor)
    (h : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val) beta gamma alpha 23 0 cur0 =
        .ok (slots, cur1)) :
    ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 23)
          (mA shdP_U (s.middle k).mask 23) j :=
  loop_mTrue P.H _ _ (Blk.selected k.val) (jBlkAssign s k) s.prepared (.block k.val) beta gamma alpha 23 a bRe bIm
    uRe uIm salts _ (blockSlot_eq_loopD P s k a bRe bIm uRe uIm salts hm) (s.middle k).mask hm 23 0 cur0 slots cur1
    hp hc hacc hL h

end Stages

/-! ## Non-vacuity -/

/-- Witness: the empty start accumulator is `AccTrue`; failure fixture: an accumulator holding the one-term functional
with value `0` on the all-ones rows is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Acc
  premises acc := acc = {}
  honestAccepts acc := AccTrue 1 (fun _ _ => 1) acc ∧
    ¬ AccTrue 1 (fun _ _ => 1) { fs := [⟨[(0, [Fp2.one])], Fp2.zero⟩] }

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨{}, rfl, accTrue_empty 1 _, fun h => ?_⟩
  have h2 := (h ⟨[(0, [Fp2.one])], Fp2.zero⟩ (by simp)).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
  rw [mdot_ones, Fp2.toK_zero] at h2
  exact zero_ne_one h2

end ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ
