/-
Order b2 (b) of the J8 lane record, part 3: **the honest IN-C openings at any leaf rule** (the opener side of the twins
of `InCoverG1C`).

* `inVR_maskVerify`, `inVR_pcsVerify_a`, `inVR_pcsVerify_h`: the rule-`lr` IN-C record's opening checks are the leaf
  rule's (`maskFieldR lr tag 4`, `pcsAtR lr tag 12 2 256`), twins of `InstalledCover28Base.inV_*`;
* `in_head_mR`, `in_head_aR`, `in_head_hR`: the corrected producer's IN-C head roots are the leaf rule's roots of the
  sample's tables (`rootOfR lr`), twins of `in_head_*`;
* `maskFromR_fwd`, `pcsFromR_ok14`: the leaf-rule openers return the honest leaf-rule openings at the honest root
  (twins of `maskFrom_ok`, `pcsFrom_ok_14`);
* **`HonestInDataR lr P s`**: the IN-C data fields the cover reads (tables, row counts at the rule-`lr` record, mask
  and column honesty, the token root as the leaf rule's root `rootOfR lr .. 11`), the twin of the IN-C part of
  `HonestSampleData.HonestSampleDataJ`; **`honestInDataR_S`**: it HOLDS at S's actual objects (`dInstS`, `dSampleS`,
  `lrV2`, token root `SampleSJ.tokenRoot_S`), with no premise beyond the protocol's run-shape parameters.

Honest openings are accepted through the leaf rule's own checks (`OpenRJ.maskFieldR_of_prove`,
`OpenRJ.pcsAtR_of_prove`), never through `checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule the leaf-rule table opener accepts a table at its own
honest root (`pcsFromR_ok14`); failure control: depth `11` is below the IN-C row width `12`, so the depth check of
`pcsFromR` refuses there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InDetSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InOpenRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR maskRootOfR maskFromR pcsFromR bMaskR bOpenR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC inInstanceVR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-! ## 1. The record's opening checks and the head's roots -/

theorem inVR_maskVerify (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).maskVerify = maskFieldR lr P.stageTag 4 := rfl

theorem inVR_pcsVerify_a (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).pcsVerify P.H .a =
      fun root cl o t => pcsAtR lr P.stageTag 12 2 256 P.H root (inInstanceVR lr P).lay.aRows cl o t := rfl

theorem inVR_pcsVerify_h (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).pcsVerify P.H .h =
      fun root cl o t => pcsAtR lr P.stageTag 12 2 256 P.H root (inInstanceVR lr P).lay.hRows cl o t := rfl

theorem inVR_epVerify (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).epVerify P.H =
      fun root cl o t => pcsAtR lr P.stageTag 8 3 256 P.H root (inInstanceVR lr P).geo.epRows cl o t := rfl

theorem in_head_mR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) tr).m =
      rootOfR lr P.H P.stageTag 12 (mTab 4 (cosetPt (rootFp 12)) s.input.m) := by
  unfold jIncSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem in_head_aR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) tr).a =
      rootOfR lr P.H P.stageTag 14 s.input.a := by
  unfold jIncSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem in_head_hR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) tr).h =
      rootOfR lr P.H P.stageTag 14
        (s.input.h (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) tr).draws) := by
  unfold jIncSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem inOpen_mR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    ((cfgAlgsRC lr P).inOpen s).m = maskFromR lr P.H P.stageTag shdP_U shdP_hbij 4 s.input.m := rfl

theorem inOpen_aR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    ((cfgAlgsRC lr P).inOpen s).a = pcsFromR lr P.H P.stageTag ⟨12, 14, 256⟩ s.input.a := rfl

theorem inOpen_hR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    ((cfgAlgsRC lr P).inOpen s).h ch = pcsFromR lr P.H P.stageTag ⟨12, 14, 256⟩ (s.input.h ch) := rfl

/-! ## 2. The leaf-rule openers at the honest root -/

theorem maskFromR_fwd (H : HIn → Dig) (tag : MTag) (S : ℕ) (M : MTable) (root : Dig)
    (fs : List Block.MaskFunctional) (t : Tr) (hroot : root = rootOfR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M)) :
    maskFromR lr H tag shdP_U shdP_hbij S M root fs t = .ok (bMaskR lr H tag shdP_U shdP_hbij M S fs t).1 := by
  subst hroot
  unfold maskFromR maskRootOfR
  rw [ite_eq_right (not_not.mpr rfl)]

theorem pcsFromR_ok14 (H : HIn → Dig) (tag : MTag) (T : Table) (root : Dig) (cl : List Block.ZClaim) (t : Tr)
    (hroot : root = rootOfR lr H tag 14 T) :
    pcsFromR lr H tag ⟨12, 14, 256⟩ T root cl t = .ok (bOpenR lr H tag ⟨12, 2 ^ 2, 256, 256⟩ 14 T cl t).1 := by
  subst hroot
  unfold pcsFromR
  rw [ite_eq_right (not_or.mpr ⟨by decide, not_not.mpr rfl⟩)]; rfl

theorem pcsFromR_ok11 (H : HIn → Dig) (tag : MTag) (T : Table) (root : Dig) (cl : List Block.ZClaim) (t : Tr)
    (hroot : root = rootOfR lr H tag 11 T) :
    pcsFromR lr H tag ⟨8, 11, 256⟩ T root cl t = .ok (bOpenR lr H tag ⟨8, 2 ^ 3, 256, 256⟩ 11 T cl t).1 := by
  subst hroot
  unfold pcsFromR
  rw [ite_eq_right (not_or.mpr ⟨by decide, not_not.mpr rfl⟩)]; rfl

/-! ## 3. The IN-C data fields at rule `lr` -/

/-- **The IN-C data fields the cover reads, at rule `lr`** (twin of the IN-C part of `HonestSampleDataJ`): the row
counts are the rule-`lr` record's and the token root is the leaf rule's. -/
structure HonestInDataR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) : Prop where
  hInA : TableOk s.input.a
  hInH : ∀ ch, TableOk (s.input.h ch)
  hTok : TableOk s.token
  hInARows : s.input.a.rows.length = (inInstanceVR lr P).lay.aRows
  hInHRows : ∀ ch, (s.input.h ch).rows.length = (inInstanceVR lr P).lay.hRows
  hTokRows : s.token.rows.length = (inInstanceVR lr P).geo.epRows
  hTokenRoot : P.tokenRoot = rootOfR lr P.H P.stageTag 11 s.token
  hInMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.input.m 4
  hInAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.input.a
  hInHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.input.h ch)
  hTokHonest : ColsHonest shdP_U (lagK 8 (by norm_num)) 256 (cosetPt (rootFp 11)) (2 ^ 8 * 2 ^ 3) s.token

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

/-- **The IN-C data fields at rule `lrV2` hold at S's honest sample.** -/
theorem honestInDataR_S (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    HonestInDataR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  let P := dInstS Lq hL20 R cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  obtain ⟨hA, hH, hT, -, -⟩ := InstalledPremises.fromAdmissible_tables P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨rA, rH, rT, -, -⟩ := HonestSampleData.fromAdmissible_rows P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨mI, cA, cH, cT, -⟩ := HonestSampleData.fromAdmissible_honest P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  refine ⟨hA, hH, hT, ?_, fun ch => ?_, ?_, tokenRoot_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs, mI, cA,
    cH, cT⟩
  · rw [InSwapRJ.inVR_lay]; exact rA
  · rw [InSwapRJ.inVR_lay]; exact rH ch
  · rw [InSwapRJ.inVR_geo]; exact rT

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a table; premise: its row list is empty; conclusion: at every rule, oracle and tag the
leaf-rule table opener accepts it at its own honest root, and (failure control) at depth `11 < 12` the opener's depth
check refuses at every root. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table
  premises T := T.rows = []
  honestAccepts T := (∀ (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (cl : List Block.ZClaim) (t : Tr),
      pcsFromR lr H tag ⟨12, 14, 256⟩ T (rootOfR lr H tag 14 T) cl t =
        .ok (bOpenR lr H tag ⟨12, 2 ^ 2, 256, 256⟩ 14 T cl t).1) ∧
    ∀ (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (root : Dig) (cl : List Block.ZClaim) (t : Tr),
      ∃ e, pcsFromR lr H tag ⟨12, 11, 256⟩ T root cl t = .error e

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨[], fun _ => [], fun _ => ⟨List.replicate 32 0, by simp⟩⟩, rfl,
    fun lr H tag cl t => pcsFromR_ok14 lr H tag _ _ cl t rfl, fun lr H tag root cl t => ⟨"endpoint table root or rate differs", ?_⟩⟩
  unfold pcsFromR
  rw [ite_eq_left (Or.inl (by decide))]

end ZK60.Lib.SegmentRun.JHonest.InOpenRJ
