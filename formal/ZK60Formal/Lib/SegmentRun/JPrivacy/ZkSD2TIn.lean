/-
Route (b1), D110, piece [D], `D2`, segment `0` (IN-C): **`T` and `hterm`** at the tower side `ZkSDTowAt.towSideAt`
and the total endpoint family `epTot` (`SolB1DTokenTotal.nativeEndpointsTotal`), on `jAccepts`.

* `segRhos_canon`: the answer-read sumcheck challenges are canonical words;
* **`v_slot1_tabs`** (generic over an IN-C verifier with the legacy public data, one-sided `withV` bridge): slot
  `1`'s definition ends in its one output-lane table (one slice, log `19`, extension round `0`), every other private
  table is an `A` or `H` table, and its shape is `(12, 1, 4)`;
* `epTot` (the endpoint family at the final instance), `epRdOf` (the endpoint view's input reader);
* **`incTv vd u epRd jt t`**: `slotPolyFromViewJ` at J's own IN-C slot parameters, the answer-read definition and
  challenges, on the view reader `csSel (jIncSel t) jt epRd`;
* **`inc_hterm`**: on `jAccepts .. (vJ B W v)`, at every verdict, admissible input `d`, Level-1 coin `ω` and slot `t`,
  segment `0`'s slot polynomial `incFL1` at `ρ t = vecK .. (segRhos ..)` is `incTv` at the view's endpoint reader and
  the view's joint terminal at site `0`. Off the selected lane the endpoint reads are the endpoint-read law
  (`SolB1DEpReads.InEpReads`); on the selected lane the view's joint terminal is the slot terminal
  (`ZkSDSelT.selTermAt_inC`); no law is taken as a premise.

Premises: `jAccepts .. (vJ B W v)` (the branch condition `D2` selects on) and `JConfigPinsS R cfg` (public pins).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the answer-read challenges of a concrete answer vector are canonical;
failure control (`nonVacuity_discriminates`): slot `1` is the selected IN-C slot, slot `0` is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TGn
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelT
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEpReads

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Exec.StageCheck (supp kI)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (fp2GetD_canon inc_slotShape1)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain
  JEndpointPcsData JEndpointPcsView)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segRhos_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (vBp_eq vElog_eq draws_withV define_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incBp incEl incB0 incDfU incPlaneL1 incPolyL1 incFL1
  incAsgL1 incN_eq incPairL1 incPlaneL1_emb inc_premises incChU_len incChU_canon slotDr_len slotDr_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm (slotPolyFromViewJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn (csSel hterm_unsel hterm_sel)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal (nativeEndpointsTotal)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders (endpointReadersTotal)

/-! ## 1. Canonical challenges -/

/-- **The answer-read sumcheck challenges are canonical words.** -/
theorem segRhos_canon (u : ℕ → Dig) (s : Fin 28) (t : Fin (shdSegNS s)) : ∀ a ∈ segRhos u s t, a.Canon := by
  intro a ha
  unfold segRhos slotRhoFull at ha
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
  exact challengeFp2Of_canon _

/-! ## 2. Slot `1`'s tables, generically over an IN-C verifier with the legacy public data -/

section Tabs

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (ed : Dig) (row : ℕ)
  (V : IncV) (hp : V.pub = (shdVi tag Rp ed row).pub) (hg : V.geo = (shdVi tag Rp ed row).geo)
  (hb : V.blk = (shdVi tag Rp ed row).blk)
  (ch : List Fp2) (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)

include hp hg hb in
/-- Slot `1`'s shape at `V`'s parameters. -/
theorem v_slot1_shape :
    slotShape (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)) 1 = (12, 1, 4) := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg]
  exact inc_slotShape1 tag Rp ed row (incCtx (shdVi tag Rp ed row).pub ch)

include hp hg hb hchLen hchCan in
/-- **Slot `1`'s definition ends in its one output-lane table**: one slice, log `19`, extension round `0`, a claim
point of `19` canonical words at canonical challenges; every other private table is an `A` or `H` table. -/
theorem v_slot1_tabs (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = (V.bp (incCtx V.pub ch)).draws 1) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)).define 1 hist dr = .ok df) :
    ∃ (l : List Tab) (p : Priv), df.tabs = l ++ [.priv p] ∧ p.cm = .out ∧ p.slices = [(0, Fp2.one)] ∧
      p.log = 19 ∧ p.extRound = 0 ∧ (∀ rho : List Fp2, (claimPoint p rho).length = 19) ∧
      (∀ rho : List Fp2, (∀ a ∈ rho, a.Canon) → ∀ a ∈ claimPoint p rho, a.Canon) ∧
      (∀ q, Tab.priv q ∈ l → q.cm = .a ∨ q.cm = .h) := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch, draws_withV] at hdrLen
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg, define_withV] at hdef
  let I := (shdVi tag Rp ed row).pub
  let cx := incCtx I ch
  have hti : I.tiLog = 12 := (shdP_incPub_logs Rp ed (embFoldL Rp.inp)).1
  have htBits : I.tBits = 7 := by show clog2 128 = 7; exact shdP_clog2_128
  have hbInLog : I.bInLog = 19 := shdN_bIn tag Rp ed (embFoldL Rp.inp) row
  have hdl : dr.length = 17 := by
    rw [hdrLen]; show incDraws I 1 = 17; simp [incDraws, hti]
  have hd : incDefQZC I (shdP_incGeo row) cx dr = .ok df := hdef
  have hdfb := incDefQZC_eq_of_ok I (shdP_incGeo row) cx hti dr hdl hdrCan df hd
  subst hdfb
  refine ⟨[_, _, _, _, _, _, _, _], _, rfl, rfl, rfl, hbInLog, rfl, ?_, ?_, ?_⟩
  · intro rho
    simp [claimPoint, rhoC, fixedC, cx, incCtx, hti, htBits, hchLen]
  · intro rho hrho a ha
    simp only [claimPoint, List.mem_map] at ha
    obtain ⟨co, hco, rfl⟩ := ha
    simp only [List.mem_append, rhoC, fixedC, List.mem_map] at hco
    rcases hco with ⟨k, -, rfl⟩ | ⟨w, hw, rfl⟩
    · exact fp2GetD_canon _ hrho k
    · exact hchCan w (List.mem_of_mem_drop hw)
  · intro q hq
    simp only [List.mem_cons, reduceCtorEq, Tab.priv.injEq, false_or, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end Tabs

/-! ## 3. Segment `0`'s `T` -/

section T

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **Segment `0`'s slot terminal from the view**: `slotPolyFromViewJ` at J's own IN-C slot parameters, the answer-read
definition and challenges, on the view reader that returns the joint terminal `jt` on the selected lane and the
endpoint reader `epRd` elsewhere. -/
noncomputable def incTv (vd : ℕ) (u : ℕ → Dig) (epRd : Cm → List Block.ZPart → shdP_K) (jt : shdP_K)
    (t : Fin (shdSegNS ⟨0, by decide⟩)) : shdP_K :=
  slotPolyFromViewJ (atLog (incBp cfg vd u) (incEl cfg vd t.val)) (csSel (jIncSel t.val) jt epRd) none none t.val
    (incDfU cfg vd u t.val) (segRhos u ⟨0, by decide⟩ t)

end T

/-! ## 4. `hterm` at the final instance -/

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

/-- **The endpoint family at the final instance**: the total native endpoint data at every answer vector and
verdict. -/
noncomputable def epTot : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs :=
  fun W v verdict => nativeEndpointsTotal hL20 R hR hWeights hIn hOut hPins.hV cfg hdom hsh dBase rJ tJ rB tB
    (vJ B W v) verdict

variable (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))

/-- The view's endpoint readers (input, output) at the final instance. -/
noncomputable def epRdOf (vw : JEndpointPcsView jInstalledEpSpec astKs) :=
  endpointReadersTotal hL20 R hR hWeights hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)
    (vJ B W v) verdict hPins.hV vw

include hacc in
/-- **`hterm` of segment `0`** at every input, Level-1 coin and slot. -/
theorem inc_hterm (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    incFL1 hR hWeights hIn cfg hPins dBase l2₀ verdict (extend (vJ B W v)) d ω t
        (vecK shdP_U ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) (segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t)) =
      incTv cfg verdict (extend (vJ B W v))
        (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).1
        ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).2.1.2.1 ⟨0, by decide⟩)
        t := by
  have hlen : (segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).length =
      slotN (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val :=
    (segRhos_length _ _ t).trans (incN_eq cfg hPins verdict _ t).symm
  have hcan := segRhos_canon (extend (vJ B W v)) ⟨0, by decide⟩ t
  have hrd : ∀ p, Tab.priv p ∈ (incDfU cfg verdict (extend (vJ B W v)) t.val).tabs →
      recB (jIncSel t.val) p = false →
      incAsgL1 cfg dBase l2₀ verdict d ω (extend (vJ B W v)) p.cm
        (buildClaim (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).take
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1)
            p.extRound) Fp2.zero) =
      (epRdOf B hdom hsh hPins W v verdict
          ((((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view d ω).1)).1 p.cm
        (buildClaim (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) p
          (claimPoint p ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).take
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (oneMinusProd ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1))
          (maskCoef ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t).drop
            (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val).1)
            p.extRound) Fp2.zero).parts :=
    fun p hp hn => SolB1DEpReads.InEpReads hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) verdict hacc
      hPins.hV d ω l2₀ t p hp hn
  show incPolyL1 hR hWeights hIn cfg dBase l2₀ verdict d ω (extend (vJ B W v)) t.val
      (vecK shdP_U (slotN (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict t.val)) t.val)
        (segRhos (extend (vJ B W v)) ⟨0, by decide⟩ t)) = _
  unfold incPolyL1 incTv
  by_cases h1 : t.val = 1
  · have ht : t = ⟨1, by decide⟩ := Fin.ext h1
    subst ht
    obtain ⟨hp, hg, hb⟩ := inc_premises cfg hPins verdict
    obtain ⟨-, hdef⟩ := ZkSD2IncF.inc_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) hacc verdict d
    have hd := loopDf_spec (hdef 1 (by decide))
    rw [Nat.zero_add] at hd
    obtain ⟨l, p, htabs, hpcm, hsl, hlog, hext0, hplen, hpcan, hlcm⟩ :=
      v_slot1_tabs _ _ _ _ (incCfg cfg verdict).input hp hg hb (incChU (extend (vJ B W v)))
        (incChU_len _) (incChU_canon _) _ _ (slotDr_len _ _ _ _) (slotDr_canon _ _ _ _) _ hd
    have hshape := v_slot1_shape _ _ _ _ (incCfg cfg verdict).input hp hg hb (incChU (extend (vJ B W v)))
    have hext : p.extRound < ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ ⟨1, by decide⟩).drop
        (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict 1)) 1).1).length := by
      rw [hext0, List.length_drop, segRhos_length, hshape]
      decide
    have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
      intro q hq h
      rcases hlcm q hq with hc | hc <;> rw [hc] at h <;> cases h
    rw [ZkSD2Pln.incPairL1_eq ω]
    refine hterm_sel _ _ _ _ .output _ _ 1 _ _ hlen hcan l p htabs (by rw [hpcm]; rfl) hl hsl
      ((hplen _).trans hlog.symm)
      (by rw [hlog]; exact le_trans (by norm_num) (incPlaneL1_emb hR hWeights hIn verdict d ω).2)
      (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha)) hext (ZkSD2BlkS.pairAt_canon ω _ _) ?_ ?_
    · intro q hq hql
      refine hrd q hq ?_
      show recB (some Lane.output) q = false
      exact decide_eq_false hql
    · intro idx Tm hs hT
      exact ZkSDSelT.selTermAt_inC B hdom hsh hx0 (epTot B hdom hsh hPins) W v verdict d ω hacc idx p hs Tm hT
  · have hsel : jIncSel t.val = none := by unfold jIncSel; rw [if_neg h1]
    rw [hsel]
    refine hterm_unsel _ _ _ _ _ _ _ _ _ hlen hcan fun p hp => ?_
    exact hrd p hp (by rw [hsel]; rfl)

end Law

/-! ## Non-vacuity -/

/-- Premise: the answer vector is constant. Honest: its read challenges are canonical. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := u = fun _ => u 0
  honestAccepts u := ∀ a ∈ segRhos u ⟨0, by decide⟩ ⟨1, by decide⟩, a.Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => default, rfl, segRhos_canon _ _ _⟩

/-- **Failure control**: slot `1` is IN-C's selected slot, slot `0` is not. -/
theorem nonVacuity_discriminates : jIncSel 1 = some .output ∧ jIncSel 0 = none := ⟨rfl, rfl⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn
