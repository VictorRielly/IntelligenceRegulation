/-
Order b2 (d) of the J8 lane record: **the IN-C sample clause at any leaf rule, and its satisfiability at S's honest
sample.**

* **`HonestInDetR lr P t0 s`**: the IN-C clause of `HonestDetOkGC.HonestSampleDetOkG3` (`hInDet`) at the corrected
  producer's objects: its record `inInstanceVR lr P`, its roots `(cfgAlgsRC lr P).inRoots s` (the head's draws), its
  slot data `(cfgAlgsRC lr P).inSlot s` (`InSwapRJ.inSlotR_eq`), body `InSwapRJ.InBodyQ`.
* **`honestInDetR_fromAdmissible`**: it holds at the sampler's sample `ShieldSample.fromAdmissible`, at every rule,
  from the public pins `hEmb`, `hV`, the sampled pair limbs' canonicity and the LogUp sum claim on the sample's `H`
  rows. Proof: at the rule-`lr` head the body is v1's (`InSwapRJ.inBodyQ_R_iff`, FINDING 13), and v1's clause lemmas
  are generic in the head (`StageSampleJ.inc_cursor_arith_fromAdmissible`, `RouteIncJ.inc_route_forall`,
  `IncSelCJ.inc_sel_J`, `ClaimTrueStagesJ.inc_claimTrue_conj`, `InAuditJ.inc_audit_J`, `InKeysJ.inc_groups_J`,
  `FsLenJ.inc_fs_J`, `IoClaimsJ.inc_out_nil_J`, `InpClaimJ.inc_inp_J`, `SlotArithJ.inc_slotD_bounds`).
* **`honestInDetR_S`**: SATISFIABLE at S's actual objects (`dInstS`, `dSampleS`, `lrV2`), at every start transcript;
  only premise the configuration pins `JConfigPinsS R cfg` (shown to hold at the concrete deployed configuration by
  `HAccSJ.jConfigPinsS_jDeployed`).

Premise classification of `honestInDetR_S`: `JConfigPinsS` is public configuration (CFG-1); `hR`, `hWeights`, `hIn`,
`hOut`, `hv` are the protocol's run-shape and admissibility parameters. No opening goes through `checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the clause's body at the rule-`lr` record is
v1's at the same head (a non-trivial transport through the swap), while (failure control) IN-C's slot `4` is past the
clause's four slots (`jIncSel 4 = none` and `4 ≮ 4`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CursorAsmJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverHelpRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InDetSJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.InCoverHelpRJ (in_headCh_len15R)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (smpA)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-- **The IN-C sample clause at rule `lr`** (twin of `HonestDetOkGC.HonestSampleDetOkG3.hInDet`). -/
def HonestInDetR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (tr0 : Tr) (pairs : LivePairs) (census : Census) (bind srcRoot : Dig),
    tr0.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .inC →
    pairs.next = census.length → CensusInv census →
    incAlphaBad (incCtx (inInstanceVR lr P).pub
      (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
        (jBindRootC P.H P.statementDigest bind srcRoot tr0)).draws) = false →
    InBodyQ P.H (inInstanceVR lr P).pub (inInstanceVR lr P).geo (inInstanceVR lr P).lay s
      (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
        (jBindRootC P.H P.statementDigest bind srcRoot tr0)) pairs census
      ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (jBindRootC P.H P.statementDigest bind srcRoot tr0)).draws))

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- **v1's IN-C clause body at the sampler's sample, at ANY head** with fifteen canonical draws off the `α` guard. -/
theorem inBodyV_fromAdmissible
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (hV : P.statement.inp.V = 131072)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (hSumIn : ∀ ch, ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).input.h ch).rows
      (toZClaim (inInstanceV P).lay.logupSumClaim))
    (hd : EndpointSlotHead) (hchLen : hd.draws.length = 15) (hchCan : ∀ a ∈ hd.draws, a.Canon)
    (pairs : LivePairs) (census : Census)
    (h2 : pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared) (h3 : pairs.next = expectedPairs .inC)
    (h4 : pairs.next = census.length)
    (hg : incAlphaBad (incCtx (inInstanceV P).pub hd.draws) = false) :
    InBodyQ P.H (inInstanceV P).pub (inInstanceV P).geo (inInstanceV P).lay (smpA P hR hWeights hIn hOut tok hv d)
      hd pairs census ((inInstanceV P).bp (incCtx (inInstanceV P).pub hd.draws)) := by
  have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
  obtain ⟨LA, MT⟩ := StageSampleJ.inc_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d hEmb hV hPair hd
    hchLen hchCan hg pairs census h2 h4
  unfold InBodyQ
  rw [← inSlotV_eq]
  refine ⟨SlotArithJ.inc_slotD_bounds P _ _, LA, fun i _ cur hcur =>
    ⟨RouteIncJ.inc_route_forall P hEmb hd.draws i cur.recs cur.tr,
      IncSelCJ.inc_sel_J P hEmb _ hPC hd.draws hchLen hchCan (slotStart hd pairs census) h2 h3 h4 i cur hcur⟩,
    fun slots cur1 hl => ?_⟩
  obtain ⟨cA, cH, cI⟩ := ClaimTrueStagesJ.inc_claimTrue_conj P _ hd.draws _ _ _ (slotStart hd pairs census) cur1
    slots rfl (hSumIn hd.draws) hl
  obtain ⟨auA, auH, lA, lH⟩ := InAuditJ.inc_audit_J P _ _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl rfl hl
  obtain ⟨⟨gA, g1, g2, g3⟩, ⟨gH, k1, k2, k3⟩⟩ := InKeysJ.inc_groups_J P _ _ _ _ _ _ (slotStart hd pairs census) cur1
    slots rfl rfl rfl hl
  exact ⟨FsLenJ.inc_fs_J P _ _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl rfl hl, MT slots cur1 hl, cA, cH,
    cI, by omega, by rw [List.length_append, lH, List.length_singleton]; omega,
    IoClaimsJ.inc_out_nil_J P _ _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl hl,
    InpClaimJ.inc_inp_J P _ _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl hl, ⟨gA, auA, g1, g2, g3⟩,
    ⟨gH, auH, k1, k2, k3⟩⟩

/-- **The IN-C sample clause at rule `lr` holds at the sampler's sample.** -/
theorem honestInDetR_fromAdmissible (t0 : Tr)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (hV : P.statement.inp.V = 131072)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) :
    HonestInDetR lr P t0 (smpA P hR hWeights hIn hOut tok hv d) := by
  intro tr0 pairs census bind srcRoot _ h2 h3 h4 _ hg
  have hchLen := in_headCh_len15R lr P ((cfgAlgsRC lr P).inRoots (smpA P hR hWeights hIn hOut tok hv d))
    (jBindRootC P.H P.statementDigest bind srcRoot tr0)
  have hchCan : ∀ a ∈ (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots
      (smpA P hR hWeights hIn hOut tok hv d)) (jBindRootC P.H P.statementDigest bind srcRoot tr0)).draws, a.Canon := by
    unfold jIncSlotHead StageV.IncV.headCh; dsimp only; exact chalVec_canon _ _ _
  rw [inBodyQ_R_iff]
  rw [inVR_pub] at hg
  exact inBodyV_fromAdmissible P hR hWeights hIn hOut tok hv d hEmb hV hPair
    (CursorAsmJ.sampler_facts P hR hWeights hIn hOut tok hv d hEmb hV).1 _ hchLen hchCan pairs census h2 h3 h4 hg

end J

/-! ## At S's objects -/

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

include hR hWeights hIn hOut in
/-- **The IN-C sample clause at rule `lrV2` holds at S's honest sample** (`dInstS`, `dSampleS`), at every start
transcript; only premise the configuration pins. -/
theorem honestInDetR_S (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    HonestInDetR lrV2 (dInstS Lq hL20 R cfg tok v G cs) t0
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hOk := shieldInstanceOk_SS Lq hL20 R hR hWeights hIn hOut cfg hPins tok v G cs
  unfold dSampleS
  exact honestInDetR_fromAdmissible lrV2 _ _ _ _ _ tok _ _ t0 hOk.hEmbFold hOk.hV
    (HonestSampleData.dDraws_coins dBase cs).1

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of the four IN-C slots the clause quantifies over;
conclusion: at every rule, instance, sample and head the clause body at the rule-`lr` record is v1's (the transport is
an equivalence of the two bodies, not a tautology: the records differ in their opening-check fields), and (failure
control) slot `4` is past the clause's range. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 4
  honestAccepts n := ¬ (4 < 4) ∧ jIncSel 4 = none ∧ n < 4 ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead)
      (pairs : LivePairs) (census : Census),
      InBodyQ P.H (inInstanceVR lr P).pub (inInstanceVR lr P).geo (inInstanceVR lr P).lay s hd pairs census
          ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub hd.draws)) ↔
        InBodyQ P.H (inInstanceV P).pub (inInstanceV P).geo (inInstanceV P).lay s hd pairs census
          ((inInstanceV P).bp (incCtx (inInstanceV P).pub hd.draws))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (show (0 : ℕ) < 4 by decide), by decide, by decide, (show (0 : ℕ) < 4 by decide),
    fun lr P s hd pairs census => inBodyQ_R_iff lr P s hd pairs census⟩

end ZK60.Lib.SegmentRun.JHonest.InDetSJ
