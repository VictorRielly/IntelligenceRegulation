/-
Route (b1), D110, piece [D], `D2`, segment `27` (OUT-C): **`T` and `hterm`** at the tower side `ZkSDTowAt.towSideAt`
and the total endpoint family `ZkSD2TIn.epTot`, on `jAccepts`.

* **`vO_slot0_shape`**, **`vO_slot0_tabs`** (generic over an OUT-C verifier with the legacy public data, one-sided
  `withV` bridge): slot `0`'s shape is `(12, 1, 2)`; its definition ends in its one input-lane table (one slice,
  log `19`, extension round `0`, a claim point of `19` canonical words at canonical challenges); every other private
  table is an `A` table;
* **`outTv vd u epRd jt t`**: `slotPolyFromViewJ` at J's own OUT-C slot parameters, the answer-read definition and
  challenges, on the view reader `csSel (jOutcSel t) jt epRd`;
* **`out_hterm`**: on `jAccepts .. (vJ B W v)`, at every verdict, admissible input `d`, Level-1 coin `ω` and slot
  `t`, segment `27`'s slot polynomial `outFL1` at `ρ t = vecK .. (segRhos ..)` is `outTv` at the view's output
  endpoint reader and the view's joint terminal at site `53`. Off the selected lane the endpoint reads are the
  endpoint-read law (`SolB1DEpReads.OutEpReads`); on the selected lane the view's joint terminal is the slot terminal
  (`ZkSDSelT.selTermAt_outC`); no law is taken as a premise.

Premises: `jAccepts .. (vJ B W v)` (the branch condition `D2` selects on) and `JConfigPinsS R cfg` (public pins).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the answer-read challenges of OUT-C slot `0` of a concrete answer
vector are canonical; failure control (`nonVacuity_discriminates`): slot `0` is the selected OUT-C slot, slot `1` is
not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TIn

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TOu

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (fp2GetD_canon)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (outc_slotShape0 planeIsOut_prepare)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.HonestShieldU1 (shdU1_blkState_last)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segRhos_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (define_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 incTraj incCfg slotDr_len slotDr_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (vO_bp outBp outB0 outHistU outDfU outWit outAsgL1 outPlaneL1
  outPolyL1 outFL1 outAtLog outV_premises outN_eq)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf_spec slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm (slotPolyFromViewJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn (csSel hterm_unsel hterm_sel)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (segRhos_canon epTot epRdOf)

/-! ## 1. Slot `0`'s tables, generically over an OUT-C verifier with the legacy public data -/

section Tabs

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wd : Dig) (row : ℕ) {x : shieldS0.Tok → ℕ}
  (w : OutcWitness Rp x) (V : OutcV)
  (hp : V.pub = (shdVo tag Rp wd row w.v).pub) (hg : V.geo = (shdVo tag Rp wd row w.v).geo)
  (hb : V.blk = (shdVo tag Rp wd row w.v).blk)

include hp hg hb in
/-- Slot `0`'s shape at `V`'s parameters. -/
theorem vO_slot0_shape : slotShape (atLog V.bp 14) 0 = (12, 1, 2) := by
  rw [vO_bp tag Rp wd row w V hp hg hb]
  exact outc_slotShape0 tag Rp wd row w.v

include hp hg hb in
/-- **Slot `0`'s definition ends in its one input-lane table**: one slice, log `19`, extension round `0`, a claim
point of `19` canonical words at canonical challenges; every other private table is an `A` table. -/
theorem vO_slot0_tabs (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdef : (atLog V.bp 14).define 0 hist dr = .ok df) :
    ∃ (l : List Tab) (p : Priv), df.tabs = l ++ [.priv p] ∧ p.cm = .inp ∧ p.slices = [(0, Fp2.one)] ∧
      p.log = 19 ∧ p.extRound = 0 ∧ (∀ rho : List Fp2, (claimPoint p rho).length = 19) ∧
      (∀ rho : List Fp2, (∀ a ∈ rho, a.Canon) → ∀ a ∈ claimPoint p rho, a.Canon) ∧
      (∀ q, Tab.priv q ∈ l → q.cm = .a) := by
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  let O := rcVerdict (shdP_outcPub Rp wd) w.v
  have hdBits : O.dBits = 12 := (shdP_outcPub_logs Rp wd).2.2.2
  have htBits : O.tBits = 7 := by unfold OutcPub.tBits; exact shdP_clog2_128
  have hbOutLog : O.bOutLog = 19 := by
    show Nat.log2 (128 * 4096) = 19
    rw [show (128 * 4096 : ℕ) = 2 ^ 19 by norm_num, Nat.log2_two_pow]
  have hd : outcDefIO O (shdP_outcGeo row) dr = .ok df := hdef
  have hdfb := (Except.ok.inj ((outcDefIO_ok O (shdP_outcGeo row) dr).symm.trans hd)).symm
  subst hdfb
  refine ⟨[_, _], _, rfl, rfl, rfl, hbOutLog, rfl, ?_, ?_, ?_⟩
  · intro rho
    simp [claimPoint, rhoC, fixedBits, htBits, hdBits]
  · intro rho hrho a ha
    simp only [claimPoint, List.mem_map] at ha
    obtain ⟨co, hco, rfl⟩ := ha
    simp only [List.mem_append, rhoC, fixedBits, List.mem_map] at hco
    rcases hco with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
    · dsimp only
      split_ifs
      · exact Fp2.canon_one
      · exact Fp2.canon_zero
    · exact fp2GetD_canon _ hrho k
  · intro q hq
    simp only [List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hq
    subst hq
    rfl

end Tabs

/-! ## 2. Segment `27`'s `T` -/

section T

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **Segment `27`'s slot terminal from the view**: `slotPolyFromViewJ` at J's own OUT-C slot parameters, the
answer-read definition and challenges, on the view reader that returns the joint terminal `jt` on the selected lane
and the output endpoint reader `epRd` elsewhere. -/
noncomputable def outTv (vd : ℕ) (u : ℕ → Dig) (epRd : Cm → List Block.ZPart → shdP_K) (jt : shdP_K)
    (t : Fin (shdSegNS ⟨27, by decide⟩)) : shdP_K :=
  slotPolyFromViewJ (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) (csSel (jOutcSel t.val) jt epRd) none none
    t.val (outDfU cfg vd u t.val) (segRhos u ⟨27, by decide⟩ t)

end T

/-! ## 3. `hterm` at the final instance -/

section Law

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)

include hacc in
/-- **`hterm` of segment `27`** at every input, Level-1 coin and slot. -/
theorem out_hterm (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    outFL1 hR hWeights hIn hOut cfg dBase l2₀ verdict (extend (vJ B W v)) d ω t
        (vecK shdP_U ((shdP_L2Spec ⟨27, by decide⟩).n t + 1) (segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t)) =
      outTv cfg verdict (extend (vJ B W v))
        (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).2
        ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).2.1.2.1 ⟨53, by decide⟩)
        t := by
  have hlen : (segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).length =
      slotN (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val :=
    (segRhos_length _ _ t).trans (outN_eq (dInstStatic cfg verdict) _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) ⟨27, by decide⟩ t
  have hrd : ∀ p, Tab.priv p ∈ (outDfU cfg verdict (extend (vJ B W v)) t.val).tabs →
      recB (jOutcSel t.val) p = false →
      outAsgL1 hOut dBase l2₀ verdict d ω (extend (vJ B W v)) p.cm
        (buildClaim (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).take
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1)
            p.extRound) Fp2.zero) =
      (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).2 p.cm
        (buildClaim (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).take
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t).drop
            (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val).1)
            p.extRound) Fp2.zero).parts :=
    fun p hp hn => SolB1DEpReads.OutEpReads hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) verdict
      hacc hPins.hV d ω l2₀ t p hp hn
  show outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ verdict d ω (extend (vJ B W v)) t.val
      (vecK shdP_U (slotN (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) t.val)
        (segRhos (extend (vJ B W v)) ⟨27, by decide⟩ t)) = _
  unfold outPolyL1 outTv
  by_cases h0 : t.val = 0
  · have ht : t = ⟨0, by decide⟩ := Fin.ext h0
    subst ht
    obtain ⟨hp, hg, hb⟩ := outV_premises hOut cfg verdict d
    obtain ⟨-, hdef⟩ := ZkSD2OutF.out_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) hacc verdict d
    have hd0 := loopDf_spec (hdef 0 (by decide))
    rw [Nat.zero_add] at hd0
    have hd1 : (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN).define 0
        (outHistU cfg verdict (extend (vJ B W v)) 0)
        (slotDr (outBp cfg verdict) (extend (vJ B W v)) (outB0 + slotsFixedLen (outBp cfg verdict) 0 0) 0) =
        .ok (outDfU cfg verdict (extend (vJ B W v)) 0) := hd0
    rw [outAtLog cfg verdict] at hd1
    obtain ⟨l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hlcm⟩ :=
      vO_slot0_tabs _ R _ _ (outWit hOut verdict d) (incCfg cfg verdict).output hp hg hb _ _ _ hd1
    have hshape := vO_slot0_shape _ R _ _ (outWit hOut verdict d) (incCfg cfg verdict).output hp hg hb
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ ⟨0, by decide⟩).drop
        (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) 0).1).length := by
      rw [hext0, List.length_drop, segRhos_length, outAtLog cfg verdict, hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .input := by
      intro q hq h
      rw [hlcm q hq] at h
      cases h
    have hPl := planeIsOut_prepare (outWit hOut verdict d).y25 (incTraj hR hWeights hIn verdict d) (pairsL1 ω)
      (fun p => congrFun (shdU1_blkState_last R hR hWeights hIn hOut d.1 ⟨verdict, d.2⟩) p)
    refine hterm_sel _ _ _ _ .input _ _ 0 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact le_trans (by norm_num) hPl.2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (ZkSD2BlkS.pairAt_canon ω _ _) ?_ ?_
    · intro q hq hql
      refine hrd q hq ?_
      show recB (some Lane.input) q = false
      exact decide_eq_false hql
    · intro idx Tm hs hT
      exact ZkSDSelT.selTermAt_outC B hdom hsh hx0 (epTot B hdom hsh hPins) W v verdict d ω hacc idx p hs Tm hT
  · have hsel : jOutcSel t.val = none := by unfold jOutcSel; rw [if_neg h0]
    rw [hsel]
    refine hterm_unsel _ _ _ _ _ _ _ _ _ hlen hcan fun p hp => ?_
    exact hrd p hp (by rw [hsel]; rfl)

end Law

/-! ## Non-vacuity -/

/-- Premise: the answer vector is constant. Honest: OUT-C slot `0`'s read challenges are canonical. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := u = fun _ => u 0
  honestAccepts u := ∀ a ∈ segRhos u ⟨27, by decide⟩ ⟨0, by decide⟩, a.Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => default, rfl, segRhos_canon _ _ _⟩

/-- **Failure control**: slot `0` is OUT-C's selected slot, slot `1` is not. -/
theorem nonVacuity_discriminates : jOutcSel 0 = some .input ∧ jOutcSel 1 = none := ⟨rfl, rfl⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TOu
