/-
Exact fixed-answer PCS opening values of the deployed schedule program.
Successful program results supply the original audit guards and retain all
sampled columns in their original order, including repetitions.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageShape
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DPcsProg

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestOpen (Table pGroups combVec ofOCol)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec indexDigests indices indexList indices_values)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (tableOpen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts auditClaims_parts openingGroupsAt_parts)

/-- The exact value-only acceptance predicate of the deployed opener. -/
def pass (prm : PcsPrm) (rows nClaims nGroups : ℕ) (g : OpenGeom) (T : Table)
    (active hdrOk : Bool) (cl : List Block.ZClaim) (v : ℕ → Dig) (base : ℕ) : Bool :=
  (active && hdrOk && decide (((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)).sum = nClaims)
    && decide ((pGroups prm T (cl.map toZClaim)).length = nGroups)) &&
    openingAuditOk (fpVec v base nClaims) (fpVec v (base + nClaims) rows) g.rows g.prox

/-- The original complete wire opening at its fixed answer positions. -/
def value (prm : PcsPrm) (depth rows nClaims nGroups : ℕ) (T : Table) (tree : MerkleLevels depth)
    (cl : List Block.ZClaim) (v : ℕ → Dig) (base : ℕ) : Block.OpeningZk :=
  ⟨(groupRhosAux rows (pGroups prm T (cl.map toZClaim)) (fpVec v base nClaims)).map
      (fun rho => combVec (prm.n + prm.qPad) rho T.rows),
    combVec (prm.n + prm.qPad) (fpVec v (base + nClaims) rows) T.rows,
    (idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map
      (fun k => v (base + nClaims + rows + nGroups + 1 + k)))).map
      (fun j => ofOCol (j, T.cols j, T.salts j, tree.pathD j))⟩

/-- Direct evaluation of the ACTUAL `PProg.res`, with no oracle-run transport. -/
theorem opening_value {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    (T : Table) (tree : MerkleLevels depth) (active hdrOk : Bool) (cl : List Block.ZClaim) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((openingAuditFixedProg L hL key prm depth nClaims rows nGroups g T tree active hdrOk cl t).res H v base).1 =
      if pass prm rows nClaims nGroups g T active hdrOk cl v base then
        some (value prm depth rows nClaims nGroups T tree cl v base) else none := by
  unfold openingAuditFixedProg
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen L (by omega) key nClaims t)]
  rw [B1PackRes.trChallengeFp2VecKeyed_res L (by omega) key H v nClaims t base]
  rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen L (by omega) key rows _)]
  rw [B1PackRes.trChallengeFp2VecKeyed_res L (by omega) key H v rows _ (base + nClaims)]
  rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen L hL key nGroups _ _)]
  rw [B1PackRes.trAbsorbVecsFixed_res L hL key H v nGroups _ _ (base + nClaims + rows)]
  rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen L hL key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res L hL key _ _ _ _ H v (base + nClaims + rows + nGroups)]
  rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
    (trSqueezeVecKeyed_ptLen L (by omega) key ((prm.nQ + 3) / 4) _)]
  rw [B1PackRes.trSqueezeVecKeyed_res L (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)]
  dsimp only [PProg.res]
  unfold pass value
  simp only [fpVec]
  split_ifs <;> simp_all only [Bool.false_eq_true, ite_eq_left, ite_false]

theorem pass_ok (prm : PcsPrm) (rows nClaims nGroups : ℕ) (g : OpenGeom) (T : Table)
    (active hdrOk : Bool) (cl : List Block.ZClaim) (v : ℕ → Dig) (base : ℕ)
    (h : pass prm rows nClaims nGroups g T active hdrOk cl v base = true) :
    active = true ∧ hdrOk = true ∧
    ((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)).sum = nClaims ∧
    (pGroups prm T (cl.map toZClaim)).length = nGroups ∧
    openingAuditOk (fpVec v base nClaims) (fpVec v (base + nClaims) rows) g.rows g.prox = true := by
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- A successful program supplies both guards and the exact returned value. -/
theorem opening_ok {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    (T : Table) (tree : MerkleLevels depth) (active hdrOk : Bool) (cl : List Block.ZClaim) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key prm depth nClaims rows nGroups g T tree active hdrOk cl t).res H v base).1 = some o) :
    pass prm rows nClaims nGroups g T active hdrOk cl v base = true ∧
      o = value prm depth rows nClaims nGroups T tree cl v base := by
  rw [opening_value hL key prm depth nClaims rows nGroups g T tree active hdrOk cl t H v base] at hok
  cases hp : pass prm rows nClaims nGroups g T active hdrOk cl v base with
  | false => rw [hp] at hok; cases hok
  | true => rw [hp] at hok; exact ⟨rfl, (Option.some.inj hok).symm⟩

/-- The fixed program's original precheck contains the actual audit and groups. -/
theorem openingHdrOk_ok (g : OpenGeom) (logN : ℕ) (cl : List Block.ZClaim)
    (h : openingHdrOk g logN cl = true) :
    auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
      ∃ gs, openingGroupsAt cl logN = .ok gs ∧ gs.length = g.groups := by
  unfold openingHdrOk at h
  cases ha : auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rw [ha] at h; cases h
  | ok u =>
    cases u
    rw [ha] at h
    cases hg : openingGroupsAt cl logN with
    | error e => rw [hg] at h; cases h
    | ok gs => rw [hg] at h; exact ⟨rfl, gs, rfl, of_decide_eq_true h⟩

theorem openingHdrOk_parts (g : OpenGeom) (logN : ℕ) (cl ref : List Block.ZClaim)
    (h : claimParts cl = claimParts ref) : openingHdrOk g logN cl = openingHdrOk g logN ref := by
  unfold openingHdrOk
  rw [auditClaims_parts cl ref h, openingGroupsAt_parts cl ref h]

theorem pGroups_member_count (prm : PcsPrm) (T : Table) (cl : List Block.ZClaim) :
    ((pGroups prm T (cl.map toZClaim)).map (fun x => x.2.length)).sum = cl.length := by
  unfold pGroups
  rw [groupZclaims_count, List.length_map]

/-- Actual accepted program metadata, without separate audit or count assumptions. -/
theorem opening_metadata {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    (T : Table) (tree : MerkleLevels depth) (active : Bool) (cl : List Block.ZClaim) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key prm depth nClaims rows nGroups g T tree active
      (openingHdrOk g prm.logCols cl) cl t).res H v base).1 = some o) :
    active = true ∧ cl.length = nClaims ∧
    auditClaims cl (2 ^ prm.logCols) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
    (∃ gs, openingGroupsAt cl prm.logCols = .ok gs ∧ gs.length = g.groups) ∧
    openingAuditOk (fpVec v base nClaims) (fpVec v (base + nClaims) rows) g.rows g.prox = true := by
  have ho := opening_ok hL key prm depth nClaims rows nGroups g T tree active
    (openingHdrOk g prm.logCols cl) cl t H v base o hok
  have hp := pass_ok prm rows nClaims nGroups g T active (openingHdrOk g prm.logCols cl) cl v base ho.1
  have ha := openingHdrOk_ok g prm.logCols cl hp.2.1
  have hc := hp.2.2.1
  rw [pGroups_member_count] at hc
  exact ⟨hp.1, hc, ha.1, ha.2, hp.2.2.2.2⟩

/-- Parts transport supplies reference audits and reference lengths directly
from the successful deployed fixed-answer program. -/
theorem opening_reference_metadata {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    (T : Table) (tree : MerkleLevels depth) (active : Bool) (cl ref : List Block.ZClaim)
    (hparts : claimParts cl = claimParts ref) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key prm depth nClaims rows nGroups g T tree active
      (openingHdrOk g prm.logCols cl) cl t).res H v base).1 = some o) :
    ref.length = nClaims ∧
    auditClaims ref (2 ^ prm.logCols) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
    (∃ gs, openingGroupsAt ref prm.logCols = .ok gs ∧ gs.length = g.groups) ∧
    openingAuditOk (fpVec v base nClaims) (fpVec v (base + nClaims) rows) g.rows g.prox = true := by
  have h := opening_metadata hL key prm depth nClaims rows nGroups g T tree active cl t H v base o hok
  have hl := SolB1DClaimChecks.claimParts_length hparts
  rw [hl, auditClaims_parts cl ref hparts, openingGroupsAt_parts cl ref hparts] at h
  exact h.2

/-- The stage geometry's raw sample equals the bounded sample function used
by the native view, preserving all 256 entries and repetitions. -/
theorem value_tableOpen (rows nClaims nGroups : ℕ) (T : Table) (tree : MerkleLevels 14)
    (cl : List Block.ZClaim) (v : ℕ → Dig) (base : ℕ) :
    value shdP_stgPrm 14 rows nClaims nGroups T tree cl v base =
      tableOpen rows T cl (fpVec v base nClaims) (fpVec v (base + nClaims) rows)
        (indices v (base + nClaims + rows + nGroups + 1)) tree := by
  apply SolB1DAHOpen.opening_eq _ _ rfl rfl
  have hi := indices_values v (base + nClaims + rows + nGroups + 1)
  have hm := congrArg (List.map (fun j => ofOCol (j, T.cols j, T.salts j, tree.pathD j))) hi
  rw [List.map_ofFn] at hm

/-- Successful actual stage opener = the exact complete native-table value. -/
theorem stage_opening_ok {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels 14)
    (active hdrOk : Bool) (cl : List Block.ZClaim) (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key shdP_stgPrm 14 nClaims rows nGroups g T tree active hdrOk cl t).res H v base).1 = some o) :
    pass shdP_stgPrm rows nClaims nGroups g T active hdrOk cl v base = true ∧
    o = tableOpen rows T cl (fpVec v base nClaims) (fpVec v (base + nClaims) rows)
      (indices v (base + nClaims + rows + nGroups + 1)) tree := by
  have h := opening_ok hL key shdP_stgPrm 14 nClaims rows nGroups g T tree active hdrOk cl t H v base o hok
  exact ⟨h.1, h.2.trans (value_tableOpen rows nClaims nGroups T tree cl v base)⟩

open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (fixtureClaims)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fixtureAnswers fixtureTr)

/-- The fixture uses the actual installed native input table. -/
theorem fixture_rows : SolB1DFreshOps.fixtureTable.rows.length = 41 := by
  unfold SolB1DFreshOps.fixtureTable
  exact shdP_incTA_rows_len _ _

def fixtureGeom : OpenGeom := SolB1DCheckDraws.inputAGeom 1

theorem fixture_pass : pass shdP_stgPrm 41 3 1 fixtureGeom SolB1DFreshOps.fixtureTable true
    (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureAnswers 0 = true := by
  unfold pass pGroups
  rw [fixture_rows]
  decide +kernel

theorem fixture_wrong_count : pass shdP_stgPrm 41 2 1 fixtureGeom SolB1DFreshOps.fixtureTable true
    (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureAnswers 0 = false := by
  unfold pass pGroups
  rw [fixture_rows]
  decide +kernel

/-- A direct, accepted fixed-answer run of the real 256-sample opener. -/
theorem fixture_program (H : QB (2 ^ 20) → Dig) :
    ((openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom
      SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
      (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).res H fixtureAnswers 0).1 =
      some (value shdP_stgPrm 14 41 3 1 SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14)
        (fixtureClaims 33 3) fixtureAnswers 0) := by
  rw [opening_value le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom SolB1DFreshOps.fixtureTable
    (SolB1DAHOpen.fixtureTree 14) true _ (fixtureClaims 33 3) fixtureTr H fixtureAnswers 0, fixture_pass]
  exact ite_eq_left rfl

/-- The wrong declared count refuses in the ACTUAL program. -/
theorem fixture_program_refuses (H : QB (2 ^ 20) → Dig) :
    ((openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 2 41 1 fixtureGeom
      SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
      (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).res H fixtureAnswers 0).1 = none := by
  rw [opening_value le_rfl none shdP_stgPrm 14 2 41 1 fixtureGeom SolB1DFreshOps.fixtureTable
    (SolB1DAHOpen.fixtureTree 14) true _ (fixtureClaims 33 3) fixtureTr H fixtureAnswers 0, fixture_wrong_count]
  exact ite_eq_right (by decide)

/-- The accepted run has repeated raw samples; none are discarded. -/
theorem fixture_repeated : ¬ Function.Injective (indices fixtureAnswers 46) := by
  intro h
  have he : indices fixtureAnswers 46 1 = indices fixtureAnswers 46 2 := by decide +kernel
  have hn : (1 : Fin 256) ≠ 2 := by decide
  exact hn (h he)

theorem fixture_fixed_length :
    (openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom
      SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
      (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).PtLen 110 :=
  B1StageShape.openingAuditFixedProg_ptLen (2 ^ 20) le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom
    SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true _ (fixtureClaims 33 3) fixtureTr

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := SolB1DFreshOps.fixtureTable.rows.length = 41 ∧ (fixtureClaims 33 3).length = 3
  honestAccepts _ :=
    (∀ H : QB (2 ^ 20) → Dig,
      ((openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom
        SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
        (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).res H fixtureAnswers 0).1 =
        some (value shdP_stgPrm 14 41 3 1 SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14)
          (fixtureClaims 33 3) fixtureAnswers 0)) ∧
    (∀ H : QB (2 ^ 20) → Dig,
      ((openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 2 41 1 fixtureGeom
        SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
        (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).res H fixtureAnswers 0).1 = none) ∧
    ¬ Function.Injective (indices fixtureAnswers 46) ∧
    (openingAuditFixedProg (2 ^ 20) le_rfl none shdP_stgPrm 14 3 41 1 fixtureGeom
      SolB1DFreshOps.fixtureTable (SolB1DAHOpen.fixtureTree 14) true
      (openingHdrOk fixtureGeom 12 (fixtureClaims 33 3)) (fixtureClaims 33 3) fixtureTr).PtLen 110

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_rows, rfl⟩, fixture_program, fixture_program_refuses, fixture_repeated, fixture_fixed_length⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DPcsProg
