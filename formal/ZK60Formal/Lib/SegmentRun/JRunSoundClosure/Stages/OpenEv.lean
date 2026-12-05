/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT: **the stages' OPENING EVENTS** (coordinator ruling 2026-12-05 04:26:30Z,
option (b) first: named per-stage opening bounds `εInOpen`, `εOutOpen`; option (a), a separate lane, discharges them).

IN-C's and OUT-C's per-outcome facts on J (`StgDefAtV`, `StgLkAtV`) reduce, by W16R2's `ssh_defAtVC` / `ssh_defAtV` and
the split lemmas `ssh_trueAtC_of_split` / `ssh_trueAt_of_split` (all generic in the run), to the slot start
(`RunSl.jcsf_sl_bound`), a constant reader, the stage's IO claims on J's planes (the census) and the facts below, which
are the soundness of the openings the stage verifiers check themselves (`jIncVerify` / `jOutcVerify`: `pcsVerify` at
`aRoot` / `hRoot`, `maskVerify`, and for IN-C `epVerify` of the input endpoint). This module fixes those facts and the
two events; it proves no bound.

* `JcsOpenOk`: at every reading of the stage at `τ` and every slot window, the accepted `A` / `H` claims are true of the
  `A` / `H` tables extracted at the stage's roots (`StgClaimsAH` at W16R2's `stgCsv`, roots at `hdrLen` and
  `hdrLen + 4 + m`; the IO argument of `stgCsv` is irrelevant there and fixed to `0`), the accepted `M` functionals
  and host functionals are true of the mask table extracted at the stage's `M` root (`StgMAt` at `stgMsv … S
  (hdrLen + 3)`), and the `H` opening's LogUp sum claim `lsc` (the layout's `logupSumClaim`, opened with the `H` claims
  by `pcsVerify` at `hRoot`) is true of the extracted `H` table at the reading's view. These are the `A`/`H` and `M`
  arguments of W16R2's `ssh_hDIC` / `ssh_hDO` (`htrue`, `hhf`) and the source of its LogUp sum facts (`hsum` of
  `shd_hLI_of_rd_w16` / `shd_hLO_runR`, through `ssh_run_lscI` / `ssh_run_lscO`).
* `StgClaimsEpS`: the input-endpoint half of W16R2's `StgClaimsIOS` (claims on `.inp` only), at a semantics `csv`.
* `JcsOpenInOk`: IN-C's facts, `JcsOpenOk` at IN-C's parameters (`Pof ch = Vi.bp (incCtx Vi.pub ch)`, `m = 15`,
  `(0, 0, 0)`, `lsc = Vi.lay.logupSumClaim`) AND `StgClaimsEpS` at the endpoint opening `RunEp.endpointClaim` with IN-C's code widths
  `incElog Vi.pub Vi.geo.bLogN`. `JcsOpenOutOk`: OUT-C's, `JcsOpenOk` at OUT-C's (`Pof _ = Vo.bp`, `m = 2`,
  `OutcV.bga`, `lsc = Vo.lay.logupSumClaim`); OUT-C opens no endpoint (its `.inp` claims are `B_out`'s, the census).
* **`jcsOpenEvIn`**: the run accepts, the input endpoint's openings are close (`CloseIn`, ruling (c), at the prover's
  log), and IN-C's opening facts FAIL over the stage prover's log `(A.runLog G).2` at its transcript
  `τ = opTrace … (ops (A.run G))`. **`jcsOpenEvOut`**: the run accepts and OUT-C's opening facts fail there.
* The named premises: **`JcsOpenBndIn … εInOpen`** := `prH jcsOpenEvIn ≤ εInOpen`, **`JcsOpenBndOut … εOutOpen`** :=
  `prH jcsOpenEvOut ≤ εOutOpen`. The composition (`hIn` / `hOut`) uses them at the stage provers: IN-C's is block `0`'s,
  `A := jcProver Adv (jcRep … 0)`, `ops := fun o : JOut => o.1.1` (`RunPv`), header length `|hdr| + 4`; OUT-C's is
  `A := jcProver Adv (jcsRepO …)`, `ops := id` (`RunPvO`), header length `|hdr| + 2 + inLen + jBlksLen … 26 + 2`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a transcript with no reading of the stage (the empty one) both opening
facts hold, so the events are not identically true off the readings (`jcsoe_noRd`, `jcsoe_ok_nil`); the per-window facts
the events negate are refutable at concrete data: an `M` functional with value `0` against a mask semantics constantly
`1` (`jcsoe_M_fail`), an `A` claim with value `0` against a claim semantics constantly `1` (`jcsoe_C_fail`). No bound is
proved here; the events' bounds are the option-(a) lane's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open scoped ENNReal

/-! ## 1. The opening facts -/

section Ok

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **A stage's `A`/`H` and `M` opening facts at a log and transcript**: at every reading and slot window, the accepted
`A` / `H` claims are true of the tables extracted at the stage's `A` root (`hdrLen`) and `H` root (`hdrLen + 4 + m`), and
the accepted `M` functionals and host functionals of the mask table extracted at the `M` root (`hdrLen + 3`). -/
def JcsOpenOk (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (lc h Q e rA rH S : ℕ) (lsc : Block.ZClaim) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  StgClaimsAH U key domain Pof m hdrLen bgaOf absOf
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) (fun _ _ _ => 0)) G Lg τ
    ∧ StgMAt U key domain Pof m hdrLen bgaOf absOf (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ
    ∧ ∀ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs →
      stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) (fun _ _ _ => 0) (stgVw absOf Lg τ) .h lsc
        = lsc.value.toK U

/-- **The input-endpoint half of `StgClaimsIOS`**: at every reading and slot window, slot `k`'s claims on `.inp` built at
the code's width are true under `csv`. -/
def StgClaimsEpS (U : K) (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams)
    (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (absOf : QB L → Option (List UInt8))
    (elogv : StgVw L → ℕ → ℕ) (csv : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ∀ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs →
    ∀ k q, core.slots[k]? = some q →
      ∀ r df, rs[k]? = some r →
        (Pof ch).define k (Block.histOf (bgaOf ch).1 (bgaOf ch).2.1 (bgaOf ch).2.2 (rs.take k)) r.draws = .ok df →
        ∀ q' ∈ Block.slotClaimList (StageV.atLog (Pof ch) (elogv (stgVw absOf Lg (opTrace (liftH G)
            (Tr.newKeyed (liftH G) domain key) (hdr ++ StageFS.stageRootOps (Pof ch) core m
              ++ Block.fullOps (Pof ch) 0 (core.slots.take k) ++ Block.slotPreOps (Pof ch) k q))) k))
            r.rho r.es q.terms df.tabs 0,
          q'.1 = .inp →
          csv (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k)
              ++ Block.slotPreOps (Pof ch) k q))) q'.1 q'.2 = q'.2.value.toK U

/-- **IN-C's opening facts**: `A`/`H`/`M` at IN-C's parameters, and the input endpoint's claims true of the endpoint
matrix decoded at the input commitment (`endpointClaim`). -/
def JcsOpenInOk (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  JcsOpenOk U tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15
      hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) lc h Q e rA rH S Vi.lay.logupSumClaim G Lg τ
    ∧ StgClaimsEpS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Block.absOfC (chainEncB key domain hs L hL)) (fun _ k => StageV.incElog Vi.pub Vi.geo.bLogN k)
      (fun v _ z => endpointClaim tag L h64 key domain hs hL U v z) G Lg τ

/-- **OUT-C's opening facts**: `A`/`H`/`M` at OUT-C's parameters. -/
def JcsOpenOutOk (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  JcsOpenOk U tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) (fun _ => Vo.bp) 2 hdrLen OutcV.bga
    lc h Q e rA rH S Vo.lay.logupSumClaim G Lg τ

end Ok

/-! ## 2. The events and the named premises -/

section Ev

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {Sg : ZK60.J.Sig}

/-- **IN-C'S OPENING EVENT** at a stage prover `A` (operations `ops`): the run accepts, the input endpoint's openings on
the prover's log are close (`CloseIn`, ruling (c)), and IN-C's opening facts fail over the prover's log at its
transcript. -/
def jcsOpenEvIn (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) :
    Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ (let C := shdP_cin Hdr tag
       let eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s
       CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo))
    ∧ ¬ JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen lc h Q e rA rH S G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **OUT-C'S OPENING EVENT** at a stage prover `A` (operations `ops`): the run accepts and OUT-C's opening facts fail
over the prover's log at its transcript. -/
def jcsOpenEvOut (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) :
    Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ ¬ JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **The named premise for IN-C's openings**: `Pr[jcsOpenEvIn] ≤ εInOpen`. -/
def JcsOpenBndIn (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (εInOpen : ℝ≥0∞) :
    Prop :=
  prH (jcsOpenEvIn U tag h64 key domain hs hL s Vi hdrLen lc h Q e rA rH S E R B I BT JT l segs A ops) ≤ εInOpen

/-- **The named premise for OUT-C's openings**: `Pr[jcsOpenEvOut] ≤ εOutOpen`. -/
def JcsOpenBndOut (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (εOutOpen : ℝ≥0∞) :
    Prop :=
  prH (jcsOpenEvOut U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S E R B I BT JT l segs A ops) ≤ εOutOpen

end Ev

/-! ## 3. Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- No reading of a stage at the empty transcript (a reading's transcript holds at least the head's `7 + m` items). -/
theorem jcsoe_noRd (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (hdr : List Op) (core : Block.Core) (ch : List Fp2)
    (rs : List Block.SlotRec) : ¬ StgRd key domain L Pof m hdrLen bgaOf G [] hdr core ch rs := by
  rintro ⟨-, -, -, -, -, T, -, hτ⟩
  have h := congrArg List.length hτ
  rw [Block.opTrace_length] at h
  simp only [List.length_nil, List.length_append, StageFS.stageRootOps_length] at h
  omega

/-- **Both opening facts hold at the empty transcript** (no reading), at every log. -/
theorem jcsoe_ok_nil (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) :
    JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen lc h Q e rA rH S G Lg []
      ∧ JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg [] := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;> intro hdr core ch rs hrd <;>
    exact absurd hrd (jcsoe_noRd key domain _ _ _ _ G hdr core ch rs)

/-- The per-window `M` fact is refutable: a functional with value `0` against a mask semantics constantly `1`. -/
theorem jcsoe_M_fail : ¬ Block.MTrue (0 : GF) (fun _ => 1) [⟨[], Fp2.zero⟩] := by
  intro hM
  have h := hM ⟨[], Fp2.zero⟩ (List.mem_singleton_self _)
  rw [Fp2.toK_zero] at h
  exact one_ne_zero h

/-- The per-window claims fact is refutable: an `A` claim with value `0` against a claim semantics constantly `1`. -/
theorem jcsoe_C_fail : ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] } := by
  intro hC
  have h := hC .a ⟨[], Fp2.zero⟩ (by simp [Block.Claims4.get])
  rw [Fp2.toK_zero] at h
  exact one_ne_zero h

/-- The component's non-vacuity (gate convention): the opening facts hold off the readings (the empty transcript), and
the per-window facts they quantify are refutable at concrete data. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.MTrue (0 : GF) (fun _ => 1) [⟨[], Fp2.zero⟩]
    ∧ ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vi : IncV) (Vo : OutcV) (G : QB 64 → Dig),
    JcsOpenInOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vi 0 0 0 0 0 0 0 0 G [] []
      ∧ JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨jcsoe_M_fail, jcsoe_C_fail⟩, fun domain hs hL Vi Vo G => jcsoe_ok_nil (0 : GF) MTag.legacy le_rfl none domain
    hs hL Vi Vo 0 0 0 0 0 0 0 0 G []⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
