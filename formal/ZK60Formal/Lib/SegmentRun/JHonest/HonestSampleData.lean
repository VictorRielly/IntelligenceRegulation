/-
The data fields of `HonestDetOkB.HonestSampleDetOkB` at the deployed sample, derived from the sampler and the
witness relation (item 3 of the J8 lane record, data part).

`ShieldSample.fromAdmissible` builds every witness table from the admissible input with the legacy constructors
(`mkPcsTable`, `mkMTable`, `shdP_epTable`), so the table facts hold for every admissible input and every draw:
* `TableOk` of every table (`InstalledPremises.fromAdmissible_tables`);
* row counts (`fromAdmissible_rows`: IN-C `A` 41, `H` 76, token 6; OUT-C `A` 76, `H` 38, the installed layouts);
* `MHonest` of the IN-C, OUT-C and block masks and `ColsHonest` of the tables (`fromAdmissible_honest`);
* the token root (`dSample_tokenRoot`): the statement's input root is the deployed sample's token table root;
* `JointCoinsOk` (`dSample_jointCoins`): the coin limbs and source mask words come from the sampled coins
  (canonical by construction); the two source pad facts are about the public base draws `dBase` (`BasePadsOk`).

`HonestSampleDataJ` collects these; `dSample_data` proves it at every oracle and coin from `BasePadsOk dBase`.

Non-vacuity: `BasePadsOk` is inhabited (`basePadsOk_replicate`); failure fixture: an empty pad list is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises
import ZK60Formal.Lib.SegmentRun.JHonest.CommitTotal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.HonestSampleData

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit
open ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.B6b.TowerExec (canon)

/-! ## 1. The data fields of an admissible sample -/

/-- **The data fields** of `HonestSampleDetOkB` at `(P, s)` (the same field types). -/
structure HonestSampleDataJ (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) : Prop where
  hCoins : JointCoinsOk s
  hInA : TableOk s.input.a
  hInH : ∀ ch, TableOk (s.input.h ch)
  hTok : TableOk s.token
  hOutA : TableOk s.output.a
  hOutH : ∀ ch, TableOk (s.output.h ch)
  hInARows : s.input.a.rows.length = (inInstanceV P).lay.aRows
  hInHRows : ∀ ch, (s.input.h ch).rows.length = (inInstanceV P).lay.hRows
  hTokRows : s.token.rows.length = (inInstanceV P).geo.epRows
  hOutARows : s.output.a.rows.length = (outInstanceV P).lay.aRows
  hOutHRows : ∀ ch, (s.output.h ch).rows.length = (outInstanceV P).lay.hRows
  hTokenRoot : P.tokenRoot = HonestOpen.rootOf P.H P.stageTag 11 s.token
  hInMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.input.m 4
  hInAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.input.a
  hInHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.input.h ch)
  hTokHonest : ColsHonest shdP_U (lagK 8 (by norm_num)) 256 (cosetPt (rootFp 11)) (2 ^ 8 * 2 ^ 3) s.token
  hOutMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.output.m 8
  hOutAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.output.a
  hOutHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.output.h ch)
  hBlkMHonest : ∀ k : Fin blocks, MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23

section Generic

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- The installed layouts' row counts (closed evaluation). -/
theorem inV_rows (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).lay.aRows = 41 ∧ (inInstanceV P).lay.hRows = 76 ∧ (inInstanceV P).geo.epRows = 6 := by
  have h := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  exact ⟨h.1, h.2.1, rfl⟩

theorem outV_rows (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).lay.aRows = 76 ∧ (outInstanceV P).lay.hRows = 38 := by
  have h := shdP_outcLay_nums P.statement P.weightsDigest
  exact ⟨h.1, h.2.1⟩

/-- **Row counts** of the admissible sample's tables are the installed layouts'. -/
theorem fromAdmissible_rows :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    s.input.a.rows.length = (inInstanceV P).lay.aRows ∧
      (∀ ch, (s.input.h ch).rows.length = (inInstanceV P).lay.hRows) ∧
      s.token.rows.length = (inInstanceV P).geo.epRows ∧
      s.output.a.rows.length = (outInstanceV P).lay.aRows ∧
      ∀ ch, (s.output.h ch).rows.length = (outInstanceV P).lay.hRows := by
  intro s
  obtain ⟨hA, hH, hE⟩ := inV_rows P
  obtain ⟨hOA, hOH⟩ := outV_rows P
  refine ⟨?_, fun ch => ?_, ?_, ?_, fun ch => ?_⟩
  · rw [hA]; exact shdP_incTA_rows_len tok _
  · rw [hH]; exact shdP_incTH_rows_len P.statement P.embeddingDigest tok _ ch
  · rw [hE]; exact shdP_epTable_rows_length (Hdr := Unit) P.stageTag tok _
  · rw [hOA]; exact shdP_outcTA_rows_len P.statement _ _
  · rw [hOH]; exact shdP_outcTH_rows_len P.statement _ _ _ _

/-- **`MHonest` and `ColsHonest`** of the admissible sample's masks and tables. -/
theorem fromAdmissible_honest :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.input.m 4 ∧
      ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.input.a ∧
      (∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.input.h ch)) ∧
      ColsHonest shdP_U (lagK 8 (by norm_num)) 256 (cosetPt (rootFp 11)) (2 ^ 8 * 2 ^ 3) s.token ∧
      MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.output.m 8 ∧
      ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.output.a ∧
      (∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (s.output.h ch)) ∧
      ∀ k : Fin blocks, MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23 := by
  intro s
  refine ⟨mkMTable_honest 4 _ _ _ _ _ _, shdP_incTA_colsHonest tok _,
    fun ch => shdP_incTH_colsHonest P.statement P.embeddingDigest tok _ ch,
    shdP_epTable_colsHonest (Hdr := Unit) P.stageTag tok _, mkMTable_honest 8 _ _ _ _ _ _,
    shdP_outcTA_colsHonest P.statement _ _, fun ch => shdP_outcTH_colsHonest P.statement _ _ _ _,
    fun k => mkMTable_honest 23 _ _ _ _ _ _⟩

end Generic

/-! ## 2. The deployed sample -/

/-- **Public fact on the base draws**: the joint source pads the deployed installer keeps from `dBase` have the
installed length and canonical words. -/
structure BasePadsOk (dBase : ShieldSample.Draws) : Prop where
  padsLen : dBase.joint.sourcePads.length = shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads
  padsCanon : ∀ w ∈ dBase.joint.sourcePads, w.v < P64

open private idealExtWords_canon' idealExtWords_len' from
  ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
  {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The token table does not read the statement header type. -/
theorem epTable_hdr (tag : MTag) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    shdP_epTable (Hdr := Unit) tag x r = shdP_epTable (Hdr := Hdr) tag x r := rfl

/-- **The token root**: the deployed instance's token root (the statement's input root) is the root of the sample's
token table. -/
theorem dSample_tokenRoot (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dInst Lq hL20 cfg tok v G cs).tokenRoot =
      HonestOpen.rootOf (dInst Lq hL20 cfg tok v G cs).H (dInst Lq hL20 cfg tok v G cs).stageTag 11
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).token := by
  change honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq) (shdP_hr cfg.P₀.stageTag hL20) G tok
      (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1) =
    HonestOpen.rootOf (liftH G) cfg.P₀.stageTag 11
      (shdP_epTable (Hdr := Unit) cfg.P₀.stageTag tok (jInstallFullSaltedDraws dBase cs).token)
  rw [epTable_hdr (Hdr := Hdr)]
  exact (shdP_epTable_root (Hdr := Hdr) cfg.P₀.stageTag Lq hL20 G tok _).symm

/-- A base-field image is canonical. -/
theorem ofGF_lt (x : GF) : (Fp.ofGF x).v < P64 := by
  rw [UInt64.lt_iff_toNat_lt]
  have h : (Fp.ofGF x).v.toNat < gP := Fp.ofGF_canon x
  have hp : P64.toNat = gP := by decide
  omega

/-- **The deployed draws' coin facts**: the pair limbs, the unused joint words and the joint source mask words come
from the sampled coins (canonical, of the installed length); the source pads are the base draws'. -/
theorem dDraws_coins (cs : JFullSaltedCoins rJ tJ rB tB) :
    let d := jInstallFullSaltedDraws dBase cs
    (∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) ∧
      (∀ i : Fin pairFillerCount, (d.jointUnused i).v < P64) ∧
      d.joint.sourcePads = dBase.joint.sourcePads ∧
      d.joint.sourceU.length = shield3bOutJointGeo.src.maskWords + shield3bOutJointGeo.src.pads ∧
      ∀ x ∈ d.joint.sourceU, canon x = true := by
  intro d
  refine ⟨fun i => ⟨ofGF_lt _, ofGF_lt _⟩, fun i => ofGF_lt _, rfl, ?_, ?_⟩
  · change (IdealL1DrawsBridge.idealExtWords _ ++ IdealL1DrawsBridge.idealExtWords _).length = _
    rw [List.length_append, idealExtWords_len', idealExtWords_len']
    rfl
  · change ∀ x ∈ IdealL1DrawsBridge.idealExtWords _ ++ IdealL1DrawsBridge.idealExtWords _, canon x = true
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact List.all_eq_true.mp (idealExtWords_canon' _) x h
    · exact List.all_eq_true.mp (idealExtWords_canon' _) x h

/-- **`JointCoinsOk` of the deployed sample**, from the public base-pad fact. -/
theorem dSample_jointCoins (hPads : BasePadsOk dBase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    JointCoinsOk (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  obtain ⟨hPair, hUnused, hPadsEq, hULen, hUCanon⟩ := dDraws_coins dBase cs
  let P := dInst Lq hL20 cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  exact fromAdmissible_jointCoinsOk P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn)
    (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) _ hPair hUnused (hPadsEq ▸ hPads.padsLen)
    (hPadsEq ▸ hPads.padsCanon) hULen hUCanon

/-- **The data fields at the deployed sample**, at every oracle and coin, from the public base-pad fact. -/
theorem dSample_data (hPads : BasePadsOk dBase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    HonestSampleDataJ (dInst Lq hL20 cfg tok v G cs)
      (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  let P := dInst Lq hL20 cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  obtain ⟨hA, hH, hT, hOA, hOH⟩ := InstalledPremises.fromAdmissible_tables P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDraws dBase cs)
  obtain ⟨rA, rH, rT, rOA, rOH⟩ := fromAdmissible_rows P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDraws dBase cs)
  obtain ⟨mI, cA, cH, cT, mO, cOA, cOH, mB⟩ := fromAdmissible_honest P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDraws dBase cs)
  exact ⟨dSample_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs, hA, hH, hT, hOA, hOH,
    rA, rH, rT, rOA, rOH, dSample_tokenRoot Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    mI, cA, cH, cT, mO, cOA, cOH, mB⟩

end Deployed

/-! ## Non-vacuity -/

/-- A base draw whose joint source pads have the installed length of zero words. -/
theorem basePadsOk_replicate (d : ShieldSample.Draws)
    (h : d.joint.sourcePads = List.replicate (shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads) Fp.zero) :
    BasePadsOk d :=
  ⟨by rw [h, List.length_replicate], fun w hw => by
    rw [h] at hw
    rw [List.eq_of_mem_replicate hw]
    decide⟩

/-- Failure fixture: an empty pad list is refused (the installed pad count is positive). -/
theorem basePadsOk_empty (d : ShieldSample.Draws) (h : d.joint.sourcePads = []) : ¬ BasePadsOk d := fun hp => by
  have hl := hp.padsLen
  rw [h] at hl
  exact absurd hl (by decide)

/-- Non-vacuity: the module's statement, plus the IN-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
  honestAccepts L := ((∀ x : GF, (Fp.ofGF x).v < P64) ∧ 0 < shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨ofGF_lt, by decide⟩, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.HonestSampleData
