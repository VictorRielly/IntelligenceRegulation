/-
The shared query-log model of the honest prover, part 33: the deployed J instances of the stage premises.

At the deployed configuration `shieldConfigR lr P` (rule `lr`, every Shield instance `P`):

* the stage checks are the rule's: `jHMi`, `jHPi`, `jHEi` (IN-C, `lr' = 2`, `q = 256`, token `elr = 3`, `eq = 256`),
  `jHMo`, `jHPo` (OUT-C, `lr' = 2`, `q = 256`), and the block mask check (`QLBlockB.shieldConfigR_hM`);
* **`driveJOC_shield_run`**: the deployed driver runs to `driveR lr` at the corrected plan with no premise left but
  the stored token levels (`hTok`);
* `jTokDepth`: the token tree's depth is `11`, pinned to the exported `jInputEpMerkleDepth`; `jEpLogN`: `8`, pinned to
  `jInputEpLogCols`;
* at the honest sample (`ShieldSample.fromAdmissible`): the IN-C `A`/`H` tables have `41`/`76` rows, the token table
  `6`, the OUT-C `A`/`H` tables `76`/`38` (each pinned to the exported `JDeployedConstsJ` value), so the stage budgets'
  row premises hold at J (`jRows`);
* **`jHTok`**: at the honest sample and rule `lrV2`, the input plane's stored levels are the token table's tree at the
  configuration's depth (the premise `hTok`, through `QLTokTree.planeTree_tokTable`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the pinned row counts and depths are the exported values
(`jPinned`), and a table whose rows are not the pinned count is a counterexample to the row premise (`ncRows`, the
failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAttach
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStageB
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTokTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedConstsJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLJInst

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table)
open ZK60.ProtocolClassify (shdP_cin EpxSalt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible Draws)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incShape tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC planeTree_tokTable)
open ZK60.Lib.SegmentRun.JPrivacy.QLAttach (driveJOC driveJOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR driveR LocalReadyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (planRC)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jInputEpMerkleDepth jInputEpLogCols jInputEpCommitmentRows
  jP0CheckOpenInCARows jP0CheckOpenInCHRows jP0CheckOpenOutCARows jP0CheckOpenOutCHRows)

/-! ## 1. The stage checks at the deployed configuration -/

section Checks

variable (lr : LeafRule) (P : ShieldInstance)

theorem jHMi : (shieldConfigR lr P).input.maskVerify = maskFieldR lr (shieldConfigR lr P).stageTag 4 := rfl

theorem jHPi : ∀ H cm root cl o t, (shieldConfigR lr P).input.pcsVerify H cm root cl o t
    = pcsAtR lr (shieldConfigR lr P).stageTag (shieldConfigR lr P).input.lay.logN 2 256 H root
      (match cm with | .a => (shieldConfigR lr P).input.lay.aRows | _ => (shieldConfigR lr P).input.lay.hRows) cl o t := by
  intro H cm root cl o t
  cases cm <;> rfl

theorem jHEi : ∀ H root cl o t, (shieldConfigR lr P).input.epVerify H root cl o t
    = pcsAtR lr (shieldConfigR lr P).stageTag (shieldConfigR lr P).input.pub.epLogN 3 256 H root
      (shieldConfigR lr P).input.geo.epRows cl o t := fun _ _ _ _ _ => rfl

theorem jHMo : (shieldConfigR lr P).output.maskVerify = maskFieldR lr (shieldConfigR lr P).stageTag 8 := rfl

theorem jHPo : ∀ H cm root cl o t, (shieldConfigR lr P).output.pcsVerify H cm root cl o t
    = pcsAtR lr (shieldConfigR lr P).stageTag (shieldConfigR lr P).output.lay.logN 2 256 H root
      (match cm with | .a => (shieldConfigR lr P).output.lay.aRows | _ => (shieldConfigR lr P).output.lay.hRows) cl o
        t := by
  intro H cm root cl o t
  cases cm <;> rfl

variable {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The deployed driver at J**: every stage-check premise discharged; only the stored token levels remain. -/
theorem driveJOC_shield_run (G : QB L → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) {Θ : Type}
    (Lr : ∀ c, LocalReadyR lr Θ (planRC lr { shieldConfigR lr P with H := liftH G } U hbij bad) c)
    (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo (shieldConfigR lr P).stageTag (tokShape (shieldConfigR lr P)).depth s.token).run G)
    (start : WireRun.RunState Committed) :
    (driveJOC lo U hbij (shieldConfigR lr P) bad lvTok 2 256 3 256 2 256 s start).run G
      = driveR lr (planRC lr { shieldConfigR lr P with H := liftH G } U hbij bad) Lr s start :=
  driveJOC_run lo U hbij G (shieldConfigR lr P) bad 2 256 3 256 2 256 (QLBlockB.shieldConfigR_hM lr P) (jHMi lr P)
    (jHPi lr P) (jHEi lr P) (jHMo lr P) (jHPo lr P) Lr s lvTok hTok start

end Checks

/-! ## 2. Depths and row counts at J, pinned to the exported constants -/

section Rows

variable (lr : LeafRule) (P : ShieldInstance)

theorem jTokDepth : (tokShape (shieldConfigR lr P)).depth = jInputEpMerkleDepth := rfl

theorem jEpLogN : (shieldConfigR lr P).input.pub.epLogN = jInputEpLogCols := rfl

variable (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid)
  (hOut : P.statement.out.Valid) (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
  (d : Draws)

theorem jIncARows : (fromAdmissible P hR hW hIn hOut tok hv d).input.a.rows.length = jP0CheckOpenInCARows :=
  (ZK60.HonestShield.mkRows_length _ _ _ _ _).trans rfl

theorem jIncHRows (ch : List Fp2) :
    ((fromAdmissible P hR hW hIn hOut tok hv d).input.h ch).rows.length = jP0CheckOpenInCHRows :=
  (ZK60.HonestShield.mkRows_length _ _ _ _ _).trans rfl

theorem jTokRows : (fromAdmissible P hR hW hIn hOut tok hv d).token.rows.length = jInputEpCommitmentRows :=
  (ZK60.HonestShield.shdP_epTable_rows_length _ _ _).trans rfl

theorem jOutARows : (fromAdmissible P hR hW hIn hOut tok hv d).output.a.rows.length = jP0CheckOpenOutCARows :=
  (ZK60.HonestShield.mkRows_length _ _ _ _ _).trans rfl

theorem jOutHRows (ch : List Fp2) :
    ((fromAdmissible P hR hW hIn hOut tok hv d).output.h ch).rows.length = jP0CheckOpenOutCHRows :=
  (ZK60.HonestShield.mkRows_length _ _ _ _ _).trans rfl

/-- **The stage budgets' row premises hold at the honest sample**, at the exported row counts. -/
theorem jRows :
    (fromAdmissible P hR hW hIn hOut tok hv d).input.a.rows.length ≤ jP0CheckOpenInCARows
      ∧ (∀ ch, ((fromAdmissible P hR hW hIn hOut tok hv d).input.h ch).rows.length ≤ jP0CheckOpenInCHRows)
      ∧ (fromAdmissible P hR hW hIn hOut tok hv d).token.rows.length ≤ jInputEpCommitmentRows
      ∧ (fromAdmissible P hR hW hIn hOut tok hv d).output.a.rows.length ≤ jP0CheckOpenOutCARows
      ∧ ∀ ch, ((fromAdmissible P hR hW hIn hOut tok hv d).output.h ch).rows.length ≤ jP0CheckOpenOutCHRows :=
  ⟨le_of_eq (jIncARows P hR hW hIn hOut tok hv d), fun ch => le_of_eq (jIncHRows P hR hW hIn hOut tok hv d ch),
    le_of_eq (jTokRows P hR hW hIn hOut tok hv d), le_of_eq (jOutARows P hR hW hIn hOut tok hv d),
    fun ch => le_of_eq (jOutHRows P hR hW hIn hOut tok hv d ch)⟩

/-- **The premise `hTok` at the honest sample** (rule `lrV2`): the input plane's stored levels are the token table's
tree at the configuration's depth. -/
theorem jHTok (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * (shdP_cin Unit P.stageTag).R ≤ L) (G : QB L → Dig) :
    (planeTreeOC (shdP_cin Unit P.stageTag) L h64 hrS tok d.token).run G
      = (tableTreeOC (lrV2OC (L := L)) (shieldConfigR lrV2 P).stageTag (tokShape (shieldConfigR lrV2 P)).depth
          (fromAdmissible P hR hW hIn hOut tok hv d).token).run G :=
  planeTree_tokTable L h64 P.stageTag hrS G tok d.token

end Rows

/-! ## 3. Non-vacuity -/

section NonVac

/-- **The pinned values** (the exported constants). -/
theorem jPinned : jInputEpMerkleDepth = 11 ∧ jInputEpLogCols = 8 ∧ jInputEpCommitmentRows = 6
    ∧ jP0CheckOpenInCARows = 41 ∧ jP0CheckOpenInCHRows = 76 ∧ jP0CheckOpenOutCARows = 76
    ∧ jP0CheckOpenOutCHRows = 38 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Failure fixture**: a table with seven rows breaks the token row premise. -/
theorem ncRows : ¬ ((⟨List.replicate 7 [], fun _ => [], fun _ => zeroDig⟩ : Table).rows.length ≤ jInputEpCommitmentRows) := by
  decide

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Table
  premises T := T.rows.length = 7
  honestAccepts T := ¬ (T.rows.length ≤ jInputEpCommitmentRows) ∧ jInputEpMerkleDepth = 11
    ∧ jP0CheckOpenInCARows = 41 ∧ jP0CheckOpenOutCHRows = 38

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨List.replicate 7 [], fun _ => [], fun _ => zeroDig⟩, rfl, ncRows, rfl, rfl, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLJInst
