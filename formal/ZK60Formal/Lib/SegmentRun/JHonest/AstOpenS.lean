/- Opening anchors instantiated at the deployed salted protocol's actual data. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenAnchor

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenS

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Phase)
open ZK60.Lib.SegmentRun.JHonest.AstOpenAt
open ZK60.Lib.SegmentRun.JHonest.AstOpenAnchor
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

noncomputable def phaseAt (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (cur : SlotCursor) (p : Phase) : Option (Tr × ℕ × ℕ) :=
  if out then outPhaseAt P s st cur p else inPhaseAt P s st cur p

theorem phaseAt_meta (out : Bool) (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (p : Phase) (t : Tr) (y : ℕ × ℕ) (h : phaseAt out P s st cur p = some (t, y)) :
    y = metaAt out P cur p := by
  cases out <;> simp only [phaseAt, outPhaseAt, inPhaseAt, Bool.false_eq_true, ite_false, ite_true] at h
  all_goals simp only [metaAt, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    obtain ⟨a, _, he⟩ := Option.map_eq_some_iff.mp h
    exact (Prod.mk.inj he).2.symm

theorem metaAt_bound (out : Bool) (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (hc : cursorAt out P s st = some cur) (p : Phase) :
    (metaAt out P cur p).1 + (metaAt out P cur p).2 + 1 ≤ 115 := by
  cases out with
  | false =>
    simp only [metaAt, cursorAt, Bool.false_eq_true, ite_false] at hc ⊢
    exact inMeta_bound P s st cur hc p
  | true =>
    simp only [metaAt, cursorAt, ite_true] at hc ⊢
    exact outMeta_bound P s st cur hc p

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

@[irreducible] noncomputable def openingS (out : Bool) (p : Phase) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × ℕ × ℕ)) :=
  anchorOC out (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv
      (jInstallFullSaltedDrawsS dBase cs)) st p

theorem honestAt_S (out : Bool) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    honestAt out (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  cases out with
  | false => exact InOpenRJ.honestInDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  | true => exact OutOpenRJ.honestOutDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs

theorem openingS_run (out : Bool) (p : Phase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (st : WireRun.RunState Committed) :
    (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G =
      (cursorAt out (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st).bind fun cur =>
        phaseAt out (dInstS Lq hL20 R cfg tok v G cs)
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st cur p := by
  have hs := honestAt_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv out G cs
  rw [dSampleS_eq] at hs ⊢
  unfold openingS
  rw [anchorOC_run out G _ _ st p hs]
  cases out <;> rfl

theorem openingS_bounded (out : Bool) (p : Phase) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) :
    (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs x st).Bounded 942928 := by
  unfold openingS
  refine anchorOC_bounded out _ _ st p

theorem openingS_key (out : Bool) (p : Phase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) (t : Tr) (y : ℕ × ℕ)
    (h : (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs x st).run G = some (t, y)) :
    t.key = st.transcript.key := by
  unfold openingS at h
  exact anchorOC_key out G _ _ st p t y h

theorem disc_openingS (out : Bool) (p : Phase) (hd : (startMsg cfg.domain).length ≠ 47)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : Tr × ℕ × ℕ => a.1.counter.toNat)
      (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs
        (dStmtS Lq hL20 R cfg tok v G cs).inRoot st) := by
  have pins := FreshPinsJ.jFreshPinsS_of cfg v hd
  have hs := honestAt_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv out G cs
  rw [dSampleS_eq] at hs
  unfold openingS
  exact disc_anchorOC out G cfg.key (le_trans (by norm_num) hL20) _ _ st p
    (pins.stageLeaf (dStmtS Lq hL20 R cfg tok v G cs).inRoot)
    (pins.stageNode (dStmtS Lq hL20 R cfg tok v G cs).inRoot) hs

theorem openingS_meta_bound (out : Bool) (p : Phase) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (st : WireRun.RunState Committed) (t : Tr) (y : ℕ × ℕ)
    (h : (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = some (t, y)) : y.1 + y.2 + 1 ≤ 115 := by
  rw [openingS_run Lq hL20] at h
  obtain ⟨cur, hc, hp⟩ := Option.bind_eq_some_iff.mp h
  rw [phaseAt_meta out _ _ st cur p t y hp]
  exact metaAt_bound out _ _ st cur hc p

end S

def lineStep (y : ℕ × ℕ) : Option ℕ := if y.1 + y.2 + 1 ≤ 115 then some (y.1 + y.2 + 1) else none
def proxStep (y : ℕ × ℕ) : Option ℕ := if y.1 + y.2 + 1 ≤ 115 then some (y.1 + y.2) else none

theorem lineStep_le (y : ℕ × ℕ) (j : ℕ) (h : lineStep y = some j) : j ≤ 115 := by
  unfold lineStep at h
  split at h
  · cases h; assumption
  · cases h

theorem proxStep_le (y : ℕ × ℕ) (j : ℕ) (h : proxStep y = some j) : j ≤ 115 := by
  unfold proxStep at h
  split at h
  · cases h; omega
  · cases h

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises y := y = (40, 74)
  honestAccepts y := lineStep y = some 115 ∧ proxStep y = some 114 ∧ lineStep (41, 74) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(40, 74), rfl, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenS
