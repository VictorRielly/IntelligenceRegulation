/-
Stage IN-C's `LoopArithmetic` and `mTrue` conjuncts of `CursorJG.HonestCursorJG.hInDet` (item 1 of the J8 lane
record, session 11), reduced to ONE open input: `EdgeMaskArith` at the selected slot `1` (lane `.output`, whose `.out`
word is J's plane terminal), at every cursor.

* `incHead_draws`: the IN-C head's draws are `15` canonical words.
* `inc_loopMaskArith_J`: `LoopMaskArith` over the four IN-C slots from `IncSlotsJ.inc_edge_unsel_J` (slots `0`, `2`, `3`)
  and the slot-`1` input.
* `inc_cursor_arith_J`: at every IN-C head off the `α` guard, the `LoopArithmetic` conjunct (on
  `(cfgAlgs P).inSlot`) and the `mTrue` conjunct of `hInDet`, at a sample with the legacy tables and an `mkMTable` mask
  (both by construction at `ShieldSample.fromAdmissible`).

Non-vacuity: `loopMaskArith_of_edges` at zero slots holds with no edge; failure fixture: `jIncSel 1` is selected.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.IncSlotsJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IncLoopJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jInAssign inSlot_eq_loopD inc_mTrue)
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **The IN-C head's draws**: `15` canonical words. -/
theorem incHead_draws (P : NativeWiring.ShieldInstance) (r : EndpointSlotRoots) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceV P) r tr).draws.length = 15 ∧
      ∀ a ∈ (jIncSlotHead P.H (inInstanceV P) r tr).draws, a.Canon := by
  refine ⟨?_, ?_⟩
  · unfold jIncSlotHead StageV.IncV.headCh; dsimp only; rw [chalVec_length]
    exact (shdP_incPub_logs _ _ _).2.2.2.2
  · unfold jIncSlotHead StageV.IncV.headCh; dsimp only; exact chalVec_canon _ _ _

section J

variable (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
  (smp : NativeWiring.NativeSample) (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand)
  (hA : smp.input.a = shdP_incTA x rnd) (hH : ∀ ch, smp.input.h ch = shdP_incTH P.statement P.embeddingDigest x rnd ch)
  (hT : smp.token = shdP_epTable (Hdr := Unit) P.stageTag x epR)
  (A : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

include hEmb hA hH hT in
/-- **IN-C's `LoopMaskArith`** from the unselected edges and the slot-`1` input. -/
theorem inc_loopMaskArith_J (H : HIn → Dig) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (ch : List Fp2) (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub ch) = false)
    (h1 : ∀ before, EdgeMaskArith H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp ch) prepared stage beta gamma
      alpha 4 A bRe bIm uRe uIm salts 1 before)
    (cur0 : SlotCursor) :
    LoopMaskArith H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp ch) prepared stage beta gamma
      alpha 4 A bRe bIm uRe uIm salts 4 0 cur0 := by
  refine loopMaskArith_of_edges H _ _ jIncSel _ prepared stage beta gamma alpha 4 A bRe bIm uRe uIm salts 4 0 cur0
    (fun i _ hi cur => ?_)
  have hi4 : i < 4 := by omega
  interval_cases i
  · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT H prepared stage beta gamma alpha ch hchLen hchCan hbad A
      bRe bIm uRe uIm salts 0 (Or.inl rfl) cur
  · exact h1 cur
  · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT H prepared stage beta gamma alpha ch hchLen hchCan hbad A
      bRe bIm uRe uIm salts 2 (Or.inr (Or.inl rfl)) cur
  · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT H prepared stage beta gamma alpha ch hchLen hchCan hbad A
      bRe bIm uRe uIm salts 3 (Or.inr (Or.inr rfl)) cur

include hEmb hA hH hT in
/-- **IN-C's `LoopArithmetic` and `mTrue` conjuncts of `hInDet`** at a head off the `α` guard, given the slot-`1`
input. -/
theorem inc_cursor_arith_J (hm : smp.input.m = mkMTable 4 A bRe bIm uRe uIm salts) (head : EndpointSlotHead)
    (hchLen : head.draws.length = 15) (hchCan : ∀ a ∈ head.draws, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub head.draws) = false)
    (h1 : ∀ before, EdgeMaskArith P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp head.draws) smp.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 A bRe bIm uRe uIm salts 1 before)
    (pairs : LivePairs) (census : Census) (hp : pairs.agrees smp.prepared) (hc : pairs.next = census.length) :
    LoopArithmetic P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
      smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
        smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 4)
            (mA shdP_U smp.input.m 4) j) := by
  have hL := inc_loopMaskArith_J P hEmb smp x epR rnd hA hH hT A bRe bIm uRe uIm salts P.H smp.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero head.draws hchLen hchCan hbad h1 (slotStart head pairs census)
  refine ⟨?_, fun slots cur1 h => inc_mTrue P smp A bRe bIm uRe uIm salts hm head pairs census hp hc hL slots cur1 h⟩
  rw [inSlot_eq_loopD P smp head.draws A bRe bIm uRe uIm salts hm]
  exact loopArith_of_mask P.H _ _ jIncSel (jInAssign P smp head.draws) smp.prepared .inC _ _ _ 4 A bRe bIm uRe uIm
    salts 4 0 _ hL

end J

/-! ## Non-vacuity -/

/-- Witness: slot `0` is unselected; failure fixture: slot `1` is selected (lane `.output`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i := jIncSel i = none ∧ jIncSel 1 = some .output

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.IncLoopJ
