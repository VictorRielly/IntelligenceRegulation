/-
D102 Step 7 — J9 Milestone 13: Complete Unified Ideal Coin Space (`JCompleteIdealCoins`)
& Full-Run Installation into `ShieldSample.Draws` and `jShieldProtocol`.

Closes the coin-space gap between J9's two-level privacy model (`JNativeL1Coins × ShdL2Coins`)
and Sol's concrete 28-segment executable entry (`ShieldSample.Draws` / `ShieldSample.fromAdmissible`
/ `jShieldProtocol`):

1. **Concrete Installed Endpoint PCS Spec & Complete Ideal Coin Space (`jInstalledEpSpec`,
   `JCompleteIdealCoins`):**
   Instantiates `JEndpointPcsSpec` at the exact 5 retained Shieldstral endpoint PCS tables
   (`TE`, `IN-C A/H`, `OUT-C A/H`: `shdP_teSpec`, `shdP_incASpec`, `shdP_incHSpec`,
   `shdP_outcASpec`, `shdP_outcHSpec`) and pairs `JNativeL1Coins jInstalledEpSpec rJ tJ rB tB`
   with `ShdL2Coins GF shdP_K shdP_L2Spec` (all 28 segments' CFS sumcheck + `M`-table coins):
   - `jCompleteCoins_hpi`: trivial uniform projection `π := id` (`PMF.map_id _`),
   - `jCompleteCoins_h512`: `2 ^ 512 ∣ Fintype.card (JCompleteIdealCoins rJ tJ rB tB)` from `TE`'s
     `2 ^ 11` 256-bit Merkle salts.

2. **Complete Unified Installer (`jInstallEpAndL2Draws`, `jInstallCompleteDraws`):**
   Wires EVERY coordinate of ONE `c : JCompleteIdealCoins rJ tJ rB tB` into `ShieldSample.Draws`:
   - `TE` (`c.1.1.1`) → `token : EpxSalt 6` (exact rows `1..4`, pads `0..5`, and `2 ^ 11` salts),
   - `IN-C A/H` (`c.1.1.2.1`) + `IN-C M` (`c.2 0`) → `input : IncRandU1`,
   - `Block k M` (`c.2 ⟨k + 1, _⟩`, all 26 blocks) → `(block k).mA/mBRe/mBIm/mURe/mUIm/mSalts`,
   - `OUT-C A/H` (`c.1.1.2.2`) + `OUT-C M` (`c.2 27`) → `output : OutcRand`,
   - Joint 4-rung tower + 54 pairs + 524,180 fillers + independent BASE mask (`c.1.2.1`) →
     `pairs`, `jointUnused`, `joint`,
   - All 26 block 4-rung towers + 111 A / 44 H pairs + 392,994 A / 720,808 H fillers +
     26 independent BASE masks (`c.1.2.2`) → `compact`,
   factored by `rfl` as `jInstallCompleteDraws d c = jInstallFullL1Draws (jInstallEpAndL2Draws d c.1.1 c.2) c.1`.

3. **Simultaneous End-to-End Theorems on `ShieldSample.fromAdmissible ... (jInstallCompleteDraws d c)`:**
   - **Full M11/M12 tower + custody + packing transfer**: joint entry-seal custody, 26-block A/H
     packing, all 81 `switchPack` sites across W2/W3/BASE after `ProverFold.proveMaskedFold`, and
     joint + 26-block independent BASE masks passing `sourceRowsOk` with exact `dm`/`dp` recovery.
   - **Exact Endpoint & 28-Segment Level-2 `M`-Table Installation**:
     - `jComplete_token_table_exact`: `s.token` matches `shdP_epTable` on `jTeCoinsToEpx c.1.1.1`
       with exact `TE` leaf salts `c.1.1.1.2`,
     - `jComplete_input_tables_exact`: `s.input.m = mkMTable 4 (packSegMA 0 (c.2 0)) ...` and exact
       `IN-C A/H` mask/prox/pad/salt wiring from `c.1.1.2.1`,
     - `jComplete_block_mask_table_exact`: for all 26 blocks `k`, `(s.middle k).mask` equals
       `mkMTable 23 (fun t => packSegMA ⟨k+1, _⟩ (c.2 ⟨k+1, _⟩) ⟨t, _⟩) ...` with exact CFS mask
       coefficients and `M` salts from `c.2 ⟨k+1, _⟩`,
     - `jComplete_output_tables_exact`: `s.output.m = mkMTable 8 (packSegMA 27 (c.2 27)) ...` and
       exact `OUT-C A/H` mask/prox/pad/salt wiring from `c.1.1.2.2`.

4. **Concrete `jCompleteShieldProtocol` on `Coins := JCompleteIdealCoins rJ tJ rB tB`:**
   Instantiates `ShieldProtocolBridge.jShieldProtocol` directly on `JCompleteIdealCoins` with
   `drawsOf := fun _ _ _ c => jInstallCompleteDraws d c`, deriving unconditional `LeaksAtMost`,
   inadmissible refusal, successful-release verification (`verify = true`, `28` frames, exact
   verdict), and direct D63 `ZeroKnowledgeL` + `SemanticHidingL` + seeded `CoinExpanderIndist`
   transfer (with `π := id`).

Scope limits: Merkle commitment/opening execution (separate in J8/Sol), tower salts, and the
per-verdict `(D1, D2, build)` receipt factorization + `K`/`Kc`/`KU` point-count discharge inside
`JVerdictNativeFSWitness` remain separate.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
import ZK60Formal.HonestShieldZKCoins

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

/-! ## 1. Installed Endpoint PCS Spec & Complete Ideal Coin Space -/

/-- The exact 5 retained legacy endpoint PCS specifications of Profile J (`w16b6j-dev-v1`):
`TE`, Stage `IN-C` `(A, H)`, and Stage `OUT-C` `(A, H)`. -/
def jInstalledEpSpec : JEndpointPcsSpec where
  te := shdP_teSpec
  inAH := ⟨shdP_incASpec, shdP_incHSpec⟩
  outAH := ⟨shdP_outcASpec, shdP_outcHSpec⟩

/-- Complete ideal product coin space for Profile J:
all Level-1 coins (`TE`, `IN-C A/H`, `OUT-C A/H`, joint 4-rung tower + 54 pairs + 524,180 fillers,
26 compact `/2` block 4-rung towers + A/H pairs/fillers) paired with all 28 segments' Level-2
coins (`shdP_L2Spec`: CFS sumcheck mask coefficients + `M`-table pads/b/u + `M` leaf salts). -/
abbrev JCompleteIdealCoins
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) : Type :=
  JNativeL1Coins jInstalledEpSpec rJ tJ rB tB × ShdL2Coins GF shdP_K shdP_L2Spec

noncomputable instance instInhabitedJCompleteIdealCoins
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    Inhabited (JCompleteIdealCoins rJ tJ rB tB) :=
  ⟨Classical.choice inferInstance⟩

/-- Trivial uniform projection `π := id` on `JCompleteIdealCoins` (discharging `hπ` of
`JVerdictNativeFSWitness` with zero proof obligations). -/
theorem jCompleteCoins_hpi
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    (PMF.uniformOfFintype (JCompleteIdealCoins rJ tJ rB tB)).map id =
      PMF.uniformOfFintype (JCompleteIdealCoins rJ tJ rB tB) :=
  PMF.map_id _

private theorem dvd_card_fst {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (h : n ∣ Fintype.card A) : n ∣ Fintype.card (A × B) := by
  rw [Fintype.card_prod]
  exact dvd_mul_of_dvd_left h _

private theorem dvd_card_snd {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (h : n ∣ Fintype.card B) : n ∣ Fintype.card (A × B) := by
  rw [Fintype.card_prod]
  exact dvd_mul_of_dvd_right h _

/-- `2 ^ 512 ∣ Fintype.card (JCompleteIdealCoins rJ tJ rB tB)`, directly from `TE`'s `2 ^ 11`
256-bit Merkle leaf salts (`(2 ^ 256) ^ (2 ^ 11) = 2 ^ 524288`). -/
theorem jCompleteCoins_h512
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    2 ^ 512 ∣ Fintype.card (JCompleteIdealCoins rJ tJ rB tB) := by
  have hsalt : 2 ^ 512 ∣ Fintype.card jInstalledEpSpec.te.Salt := by
    have he : jInstalledEpSpec.te.Salt ≃ (Fin (2 ^ 11) → Dig) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_fun, Fintype.card_fin, card_dig_eq, ← pow_mul]
    exact pow_dvd_pow 2 (show 512 ≤ 256 * 2 ^ 11 by norm_num)
  exact dvd_card_fst (dvd_card_fst (dvd_card_fst (dvd_card_snd hsalt)))

/-! ## 2. Endpoint PCS & 28-Segment Level-2 Coin Converters -/

/-- Convert ideal `TE` PCS coins (`PcsStdCoins GF shdP_teSpec`) into `EpxSalt 6` matching
`shdP_epTable` / `shdU1EpBase`. -/
def jTeCoinsToEpx (te : PcsStdCoins GF shdP_teSpec) : EpxSalt 6 where
  msgs := fun r col =>
    if r.val = 1 then rowMsg (te.1.2.1 (⟨0, by decide⟩, true)) col
    else if r.val = 2 then rowMsg (te.1.2.1 (⟨0, by decide⟩, false)) col
    else if r.val = 3 then rowMsg (te.1.2.2 true) col
    else if r.val = 4 then rowMsg (te.1.2.2 false) col
    else 0
  pads := fun r p =>
    if r.val = 0 then te.1.1 ⟨0, by decide⟩ p
    else if r.val = 1 then te.1.2.1 (⟨0, by decide⟩, true) (Sum.inr p)
    else if r.val = 2 then te.1.2.1 (⟨0, by decide⟩, false) (Sum.inr p)
    else if r.val = 3 then te.1.2.2 true (Sum.inr p)
    else if r.val = 4 then te.1.2.2 false (Sum.inr p)
    else te.1.1 ⟨1, by decide⟩ p
  salts := te.2
  paths := fun _ => []

/-- Install Stage `IN-C` `A/H` PCS coins and segment-0 Level-2 `M` coins into `IncRandU1`
(retaining `base.b*` since Profile J replaces legacy `B_0` with the joint boundary tower). -/
noncomputable def jIncCoinsToRand (base : IncRandU1)
    (ah0 : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l20 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) : IncRandU1 where
  aMask := packSiteMask ah0.1.1.2.1
  aProx := packProxMask ah0.1.1.2.2
  aPads := packStdPads ah0.1.1
  aSalts := extSalt ah0.2.1
  hMask := packSiteMask ah0.1.2.2.2.1
  hProx := packProxMask ah0.1.2.2.2.2
  hURaw := packHURaw ah0.1.2
  hPads := packHPads ah0.1.2
  hSalts := extSalt ah0.2.2
  bMask := base.bMask
  bProx := base.bProx
  bPads := base.bPads
  bSalts := base.bSalts
  mA := packSegMA ⟨0, by decide⟩ l20
  mBRe := l20.1.2.2.1 true
  mBIm := l20.1.2.2.1 false
  mURe := l20.1.2.2.2 true
  mUIm := l20.1.2.2.2 false
  mSalts := extSalt l20.2

/-- Install interior block `k : Fin blocks`'s Level-2 `M`-table coins (`shdP_L2Spec ⟨k+1, _⟩`)
into `BlkU1Rand` (leaving legacy unused `a*/h*/bnd` fields untouched from `base`, since Profile J
commits compact block `A/H` via `CompactBlockCoins` and boundaries via the joint tower). -/
noncomputable def jBlkL2ToRand (base : BlkU1Rand) (k : Fin blocks)
    (l2k : SegL2Coins GF shdP_K (shdP_L2Spec ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) :
    BlkU1Rand :=
  let s : Fin 28 := ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩
  have hs0 : s.val ≠ 0 := by dsimp [s]; omega
  have hs27 : s.val ≠ 27 := by dsimp [s]; have := k.isLt; change k.val < 26 at this; omega
  have hns : shdSegNS s = 23 := by
    dsimp [shdSegNS]
    rw [ite_eq_right hs0, ite_eq_right hs27]
  { base with
    mA := fun t => packSegMA s l2k ⟨t.val, by omega⟩
    mBRe := l2k.1.2.2.1 true
    mBIm := l2k.1.2.2.1 false
    mURe := l2k.1.2.2.2 true
    mUIm := l2k.1.2.2.2 false
    mSalts := extSalt l2k.2 }

/-- Install Stage `OUT-C` `A/H` PCS coins and segment-27 Level-2 `M` coins into `OutcRand`. -/
noncomputable def jOutcCoinsToRand
    (ah27 : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l227 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) : OutcRand where
  aMask := packSiteMask ah27.1.1.2.1
  aProx := packProxMask ah27.1.1.2.2
  aPads := packStdPads ah27.1.1
  aSalts := extSalt ah27.2.1
  hMask := packSiteMask ah27.1.2.2.2.1
  hProx := packProxMask ah27.1.2.2.2.2
  hURaw := packHURaw ah27.1.2
  hPads := packHPads ah27.1.2
  hSalts := extSalt ah27.2.2
  mA := packSegMA ⟨27, by decide⟩ l227
  mBRe := l227.1.2.2.1 true
  mBIm := l227.1.2.2.1 false
  mURe := l227.1.2.2.2 true
  mUIm := l227.1.2.2.2 false
  mSalts := extSalt l227.2

/-- Install endpoint PCS (`TE`, `IN-C A/H`, `OUT-C A/H`) and all 28 segments' Level-2 `M` coins
into `ShieldSample.Draws`. -/
noncomputable def jInstallEpAndL2Draws (d : ShieldSample.Draws)
    (ep : JEndpointPcsCoins jInstalledEpSpec)
    (l2 : ShdL2Coins GF shdP_K shdP_L2Spec) : ShieldSample.Draws :=
  { d with
    token := jTeCoinsToEpx ep.1
    input := jIncCoinsToRand d.input ep.2.1 (l2 ⟨0, by decide⟩)
    block := fun k =>
      jBlkL2ToRand (d.block k) k
        (l2 ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
    output := jOutcCoinsToRand ep.2.2 (l2 ⟨27, by decide⟩) }

/-- **Complete Profile J ideal coin installer**: installs ALL endpoint PCS coins, ALL 28 segments'
Level-2 `M` coins, ALL joint custody + 4-rung tower + BASE mask coins, and ALL 26 blocks' compact
A/H + 4-rung tower + BASE mask coins from ONE `c : JCompleteIdealCoins rJ tJ rB tB` into
`ShieldSample.Draws`. Factored as `jInstallFullL1Draws (jInstallEpAndL2Draws d c.1.1 c.2) c.1`
so every M11/M12 tower and custody theorem transfers definitionally. -/
noncomputable def jInstallCompleteDraws (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) : ShieldSample.Draws :=
  jInstallFullL1Draws (jInstallEpAndL2Draws d c.1.1 c.2) c.1

/-! ## 3. Exact Endpoint & 28-Segment Level-2 Table Wiring Theorems -/

/-- Projection lemmas on `jInstallCompleteDraws` (tiny `Draws` fields only, avoiding any
kernel unfolding of `Table` / `MTable` constructors). -/
theorem jInstallCompleteDraws_token (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    (jInstallCompleteDraws d c).token = jTeCoinsToEpx c.1.1.1 := rfl

theorem jInstallCompleteDraws_input (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    (jInstallCompleteDraws d c).input = jIncCoinsToRand d.input c.1.1.2.1 (c.2 ⟨0, by decide⟩) := rfl

theorem jInstallCompleteDraws_block (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) (k : Fin blocks) :
    (jInstallCompleteDraws d c).block k =
      jBlkL2ToRand (d.block k) k
        (c.2 ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩) := rfl

theorem jInstallCompleteDraws_output (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    (jInstallCompleteDraws d c).output = jOutcCoinsToRand c.1.1.2.2 (c.2 ⟨27, by decide⟩) := rfl

private theorem fromAdmissible_token_eq
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).token =
      shdP_epTable (Hdr := Unit) P.stageTag tok d.token := rfl

private theorem fromAdmissible_input_eq
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).input =
      NativeWiring.inOfWitness P.statement P.embeddingDigest tok d.input.toR13 := rfl

private theorem fromAdmissible_output_eq
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).output =
      NativeWiring.outOfWitness P.statement
        (outcWitness_of_adm P.statement ho tok ⟨P.verdict, hv⟩) d.output := rfl

private theorem fromAdmissible_middle_mask_eq
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (k : Fin blocks) :
    ((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).mask =
      blkU1TM (d.block k) := rfl

/-- Exact `TE` endpoint coin recovery on `ShieldSample.fromAdmissible ... (jInstallCompleteDraws d c)`:
`s.token` is `shdP_epTable P.stageTag tok (jTeCoinsToEpx c.1.1.1)` and carries the exact `2 ^ 11`
`TE` leaf salts from `c.1.1.1.2`. -/
theorem jComplete_token_table_exact
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)
    s.token = shdP_epTable (Hdr := Unit) P.stageTag tok (jTeCoinsToEpx c.1.1.1) ∧
      (∀ j : Fin (2 ^ 11), s.token.salts j.val = c.1.1.1.2 j) := by
  have ht : (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).token =
      shdP_epTable (Hdr := Unit) P.stageTag tok (jTeCoinsToEpx c.1.1.1) := by
    rw [fromAdmissible_token_eq, jInstallCompleteDraws_token]
  refine ⟨ht, fun j => ?_⟩
  rw [ht]
  dsimp only [shdP_epTable, jTeCoinsToEpx]
  exact dite_eq_left j.isLt

/-- Exact Stage `IN-C` `A/H` and Level-2 `M` table wiring on `jInstallCompleteDraws d c`:
`s.input.m` is `mkMTable 4` directly on `packSegMA 0 (c.2 0)`, `(c.2 0).1.2.2`, and `extSalt (c.2 0).2`,
and `s.input.a` / `s.input.h` read the exact `IN-C A/H` PCS coins from `c.1.1.2.1`. -/
theorem jComplete_input_tables_exact
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)
    let rnd0 := jIncCoinsToRand d.input c.1.1.2.1 (c.2 ⟨0, by decide⟩)
    let l20 := c.2 ⟨0, by decide⟩
    s.input.a = shdP_incTA tok rnd0.toR13 ∧
      s.input.h = shdP_incTH P.statement P.embeddingDigest tok rnd0.toR13 ∧
      s.input.m = mkMTable 4 (packSegMA ⟨0, by decide⟩ l20)
        (l20.1.2.2.1 true) (l20.1.2.2.1 false)
        (l20.1.2.2.2 true) (l20.1.2.2.2 false) (extSalt l20.2) ∧
      (∀ j : Fin (2 ^ 12), s.input.m.salts j.val = l20.2 j) := by
  have hin : (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).input =
      NativeWiring.inOfWitness P.statement P.embeddingDigest tok
        (jIncCoinsToRand d.input c.1.1.2.1 (c.2 ⟨0, by decide⟩)).toR13 := by
    rw [fromAdmissible_input_eq, jInstallCompleteDraws_input]
  refine ⟨by rw [hin]; dsimp only [NativeWiring.inOfWitness],
          by rw [hin]; dsimp only [NativeWiring.inOfWitness],
          by rw [hin]; dsimp only [NativeWiring.inOfWitness, shdP_incM, IncRandU1.toR13, jIncCoinsToRand],
          fun j => ?_⟩
  rw [hin]
  dsimp only [NativeWiring.inOfWitness, shdP_incM, mkMTable, IncRandU1.toR13, jIncCoinsToRand]
  exact extSalt_lt _ j.isLt

/-- Exact interior block `k : Fin 26` Level-2 `M` table wiring on `jInstallCompleteDraws d c`:
`(s.middle k).mask` is `mkMTable 23` directly on `packSegMA ⟨k+1, _⟩`, `(c.2 ⟨k+1, _⟩).1.2.2`,
and `extSalt (c.2 ⟨k+1, _⟩).2` across all 26 blocks. -/
theorem jComplete_block_mask_table_exact
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) (k : Fin blocks) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).middle k
    let seg : Fin 28 := ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩
    let l2k := c.2 seg
    have hs0 : seg.val ≠ 0 := by dsimp [seg]; omega
    have hs27 : seg.val ≠ 27 := by dsimp [seg]; have := k.isLt; change k.val < 26 at this; omega
    have hns : shdSegNS seg = 23 := by
      dsimp [shdSegNS]
      rw [ite_eq_right hs0, ite_eq_right hs27]
    s.mask = mkMTable 23 (fun t => packSegMA seg l2k ⟨t.val, by omega⟩)
        (l2k.1.2.2.1 true) (l2k.1.2.2.1 false)
        (l2k.1.2.2.2 true) (l2k.1.2.2.2 false) (extSalt l2k.2) ∧
      (∀ j : Fin (2 ^ 12), s.mask.salts j.val = l2k.2 j) := by
  have hm : ((ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).middle k).mask =
      blkU1TM (jBlkL2ToRand (d.block k) k
        (c.2 ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) := by
    rw [fromAdmissible_middle_mask_eq, jInstallCompleteDraws_block]
  refine ⟨by rw [hm]; dsimp only [blkU1TM, jBlkL2ToRand], fun j => ?_⟩
  rw [hm]
  dsimp only [blkU1TM, mkMTable, jBlkL2ToRand]
  exact extSalt_lt _ j.isLt

/-- Exact Stage `OUT-C` `A/H` and Level-2 `M` table wiring on `jInstallCompleteDraws d c`:
`s.output.m` is `mkMTable 8` directly on `packSegMA 27 (c.2 27)`, `(c.2 27).1.2.2`, and
`extSalt (c.2 27).2`, and `s.output.a` / `s.output.h` read `c.1.1.2.2`. -/
theorem jComplete_output_tables_exact
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)
    let rnd27 := jOutcCoinsToRand c.1.1.2.2 (c.2 ⟨27, by decide⟩)
    let l227 := c.2 ⟨27, by decide⟩
    let wit := outcWitness_of_adm P.statement ho tok ⟨P.verdict, hv⟩
    s.output.a = shdP_outcTA P.statement wit rnd27 ∧
      s.output.h = (fun ch => shdP_outcTH P.statement wit rnd27 (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero)) ∧
      s.output.m = mkMTable 8 (packSegMA ⟨27, by decide⟩ l227)
        (l227.1.2.2.1 true) (l227.1.2.2.1 false)
        (l227.1.2.2.2 true) (l227.1.2.2.2 false) (extSalt l227.2) ∧
      (∀ j : Fin (2 ^ 12), s.output.m.salts j.val = l227.2 j) := by
  have hout : (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).output =
      NativeWiring.outOfWitness P.statement
        (outcWitness_of_adm P.statement ho tok ⟨P.verdict, hv⟩)
        (jOutcCoinsToRand c.1.1.2.2 (c.2 ⟨27, by decide⟩)) := by
    rw [fromAdmissible_output_eq, jInstallCompleteDraws_output]
  refine ⟨by rw [hout]; dsimp only [NativeWiring.outOfWitness],
          by rw [hout]; dsimp only [NativeWiring.outOfWitness],
          by rw [hout]; dsimp only [NativeWiring.outOfWitness, shdP_outcM, jOutcCoinsToRand],
          fun j => ?_⟩
  rw [hout]
  dsimp only [NativeWiring.outOfWitness, shdP_outcM, mkMTable, jOutcCoinsToRand]
  exact extSalt_lt _ j.isLt

/-! ## 4. Full M11/M12 Tower, Custody & Packing Preservation on `jInstallCompleteDraws` -/

/-- Joint entry-seal custody (all 54 boundary pairs + 524,180 fillers) holds on
`jInstallCompleteDraws d c`. -/
theorem jComplete_joint_custody {Source : Type}
    (commit : List Fp → Option Source) (sourceRoot : Source → Dig)
    (binding : Dig) (t : Tr)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB)
    (s₀ : WireRun.RunState Source)
    (hstart : InstalledProducer.startWithCommit commit sourceRoot binding t
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallCompleteDraws d c)).prepared
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallCompleteDraws d c)).unusedJoint =
        some s₀) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallCompleteDraws d c)
    commit (s.prepared.filled s.unusedJoint) = some s₀.owner.sourceSeal.source ∧
      s₀.owner.sourceSeal.root = sourceRoot s₀.owner.sourceSeal.source ∧
      s₀.cursor = .inC ∧
      s₀.root = none ∧
      s₀.joint.nextPair = 0 ∧
      s₀.joint.census = [] ∧
      s₀.owner.pairs.next = 0 ∧
      s₀.owner.pairs.agrees s.prepared ∧
      s₀.owner.pairs.unread.length = sites ∧
      (∀ i : Fin sites,
        (s.prepared.filled s.unusedJoint)[(maskPair i).1]? = some (Fp.ofGF (c.1.2.1.2.1 i).1) ∧
        (s.prepared.filled s.unusedJoint)[(maskPair i).2]? = some (Fp.ofGF (c.1.2.1.2.1 i).2)) ∧
      (∀ j : Fin pairFillerCount,
        (s.prepared.filled s.unusedJoint)[planes * width + 2 * sites + j.val]? =
          some (Fp.ofGF (c.1.2.1.1 j))) :=
  jFullL1_joint_custody commit sourceRoot binding t P hR hWeights hIn hOut tok hv
    (jInstallEpAndL2Draws d c.1.1 c.2) c.1 s₀ hstart

/-- All 26 compact blocks' `packSource` on `shieldA` and `shieldH` succeed unconditionally on
`jInstallCompleteDraws d c`, recovering all 111 A / 44 H pairs and 392,994 A / 720,808 H fillers. -/
theorem jComplete_block_packs
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).middle k
    packSource shieldA s.a = some (packedWords s.a) ∧
      packSource shieldH (s.h bga) = some (packedWords (s.h bga)) :=
  jFullL1_block_packs P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1 k bga

/-- All 3 joint tower switches (W1→W2, W2→W3, W3→BASE) succeed after `ProverFold.proveMaskedFold`,
and the joint independent BASE mask passes `sourceRowsOk` with exact `dm`/`dp` recovery on
`jInstallCompleteDraws d c`. -/
theorem jComplete_joint_full_tower
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)
    let j := s.joint.switch
    let zB := tailBaseCoins tJ c.1.2.1.2.2.2
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jJointSrcShp coeff data pads mask start = some (p, st) →
      switchPack jJointSrcShp jJointW2Shp st s.joint.sourceU j.firstSwitch =
        some ⟨carryVec st s.joint.sourceU ++ idealExtWords c.1.2.1.2.2.1.2,
              j.firstSwitch.freshPads, j.firstSwitch.freshU⟩) ∧
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jJointW2Shp coeff data pads mask start = some (p, st) →
      switchPack jJointW2Shp jJointW3Shp st j.firstSwitch.freshU j.secondSwitch =
        some ⟨carryVec st j.firstSwitch.freshU ++ idealExtWords (tailW2Fill tJ c.1.2.1.2.2.2),
              j.secondSwitch.freshPads, j.secondSwitch.freshU⟩) ∧
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jJointW3Shp coeff data pads mask start = some (p, st) →
      switchPack jJointW3Shp jJointW4Shp st j.secondSwitch.freshU j.thirdSwitch =
        some ⟨carryVec st j.secondSwitch.freshU ++ idealExtWords (tailW3Fill tJ c.1.2.1.2.2.2),
              j.thirdSwitch.freshPads, []⟩) ∧
    (sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨j.base.message, j.base.pads, []⟩ = true ∧
      (∀ i : Fin 2048, (j.base.message[i.val]?).map (fun x => x.toK shdP_U) = some (zB.1 i)) ∧
      (∀ j' : Fin 120, (j.base.pads[j'.val]?).map (fun x => x.toK shdP_U) = some (zB.2.1 j'))) :=
  ⟨fun H coeff data pads mask start p st hf =>
      jFullL1_joint_w2_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1
        H coeff data pads mask start p st hf,
   fun H coeff data pads mask start p st hf =>
      jFullL1_joint_w3_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1
        H coeff data pads mask start p st hf,
   fun H coeff data pads mask start p st hf =>
      jFullL1_joint_w4_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1
        H coeff data pads mask start p st hf,
   jFullL1_joint_baseMask_ok P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1⟩

/-- All 3 compact block tower switches (W1→W2, W2→W3, W3→BASE) succeed after
`ProverFold.proveMaskedFold`, and every block's independent BASE mask passes `sourceRowsOk`
with exact `dm`/`dp` recovery on `jInstallCompleteDraws d c`, across all 26 blocks. -/
theorem jComplete_block_full_tower
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (c : JCompleteIdealCoins rJ tJ rB tB) (k : Fin blocks) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallCompleteDraws d c)).middle k
    let tw := s.tower
    let zB := tailBaseCoins (tB k) (c.1.2.2 k).2.2.2
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jBlockSrcShp coeff data pads mask start = some (p, st) →
      switchPack jBlockSrcShp jBlockW2Shp st s.firstU tw.firstSwitch =
        some ⟨carryVec st s.firstU ++ idealExtWords (c.1.2.2 k).2.2.1.2,
              tw.firstSwitch.freshPads, tw.firstSwitch.freshU⟩) ∧
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jBlockW2Shp coeff data pads mask start = some (p, st) →
      switchPack jBlockW2Shp jBlockW3Shp st tw.firstSwitch.freshU tw.secondSwitch =
        some ⟨carryVec st tw.firstSwitch.freshU ++ idealExtWords (tailW2Fill (tB k) (c.1.2.2 k).2.2.2),
              tw.secondSwitch.freshPads, tw.secondSwitch.freshU⟩) ∧
    (∀ (H : HIn → Dig) (coeff data pads mask : List Fp2)
        (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState),
      proveMaskedFold H jBlockW3Shp coeff data pads mask start = some (p, st) →
      switchPack jBlockW3Shp jBlockW4Shp st tw.secondSwitch.freshU tw.thirdSwitch =
        some ⟨carryVec st tw.secondSwitch.freshU ++ idealExtWords (tailW3Fill (tB k) (c.1.2.2 k).2.2.2),
              tw.thirdSwitch.freshPads, []⟩) ∧
    (sourceRowsOk (jBlockW4Shp.withRole .baseMask) ⟨tw.base.message, tw.base.pads, []⟩ = true ∧
      (∀ i : Fin 2048, (tw.base.message[i.val]?).map (fun x => x.toK shdP_U) = some (zB.1 i)) ∧
      (∀ j' : Fin 120, (tw.base.pads[j'.val]?).map (fun x => x.toK shdP_U) = some (zB.2.1 j'))) :=
  ⟨fun H coeff data pads mask start p st hf =>
      jFullL1_block_w2_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1 k
        H coeff data pads mask start p st hf,
   fun H coeff data pads mask start p st hf =>
      jFullL1_block_w3_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1 k
        H coeff data pads mask start p st hf,
   fun H coeff data pads mask start p st hf =>
      jFullL1_block_w4_after_fold P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1 k
        H coeff data pads mask start p st hf,
   jFullL1_block_baseMask_ok P hR hw hi ho tok hv (jInstallEpAndL2Draws d c.1.1 c.2) c.1 k⟩

/-! ## 5. Concrete `jCompleteShieldProtocol` on `JCompleteIdealCoins` -/

/-- **Complete-coin concrete `ZK60.Protocol` wrapping `ShieldSample.receiptFromAdmissible`**:
instantiates `jShieldProtocol` directly at `Coins := JCompleteIdealCoins rJ tJ rB tB` with
`drawsOf := fun _ _ _ c => jInstallCompleteDraws dBase c`. -/
noncomputable def jCompleteShieldProtocol {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    Protocol Q D (JCompleteIdealCoins rJ tJ rB tB) (classifyModelP R) :=
  jShieldProtocol R hR hWeights hIn hOut fam liftH
    (fun _ _ _ c => jInstallCompleteDraws dBase c) opensIn opensOut

/-- `jCompleteShieldProtocol` unconditionally satisfies `LeaksAtMost _ (classifyLeakP R)`. -/
theorem jCompleteShieldProtocol_leaksAtMost {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    LeaksAtMost
      (jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      (classifyLeakP R) :=
  jShieldProtocol_leaksAtMost R hR hWeights hIn hOut fam liftH
    (fun _ _ _ c => jInstallCompleteDraws dBase c) opensIn opensOut

/-- Successful release on `jCompleteShieldProtocol` verifies (`verify = true`), emits `28`
frames, and binds the exact public verdict. -/
theorem jCompleteShieldProtocol_prove_ok_verifies {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (c : JCompleteIdealCoins rJ tJ rB tB)
    (v : ℕ) (fs : JFrames)
    (hok : (jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove
      H () tok c = (some v, .ok fs)) :
    (jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).verify
      H () (some v) (.ok fs) = true ∧
      fs.length = segments ∧
      classifySpecP R tok = some v :=
  jShieldProtocol_prove_ok_verifies R hR hWeights hIn hOut fam liftH
    (fun _ _ _ c => jInstallCompleteDraws dBase c) opensIn opensOut H tok c v fs hok

/-- Direct D63 `ZeroKnowledgeL`, `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer on
`jCompleteShieldProtocol` from any `JVerdictNativeFSWitness`. -/
theorem jCompleteShieldProtocol_ideal_and_seeded {Q D NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (W : JVerdictNativeFSWitness R
      (jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut))
    (expand : NativeCoins → JCompleteIdealCoins rJ tJ rB tB) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist
      (jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    let P := jCompleteShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  jShieldProtocol_ideal_and_seeded R geom hR hWeights hIn hOut fam liftH
    (fun _ _ _ c => jInstallCompleteDraws dBase c) opensIn opensOut W expand Bsamp hSamp

/-! ## 6. Owned D103 Non-Vacuity Witness & Discriminating Negative Control -/

/-- Discriminating negative control: `extSalt` genuinely distinguishes in-range leaf salts from
out-of-range fallback `zeroDig` (at `j = 0 < 2 ^ 11` vs `j = 2 ^ 11`), and `jInstalledEpSpec`
has exact retained Profile J row/column counts (`TE: 256`, `IN-C A/H: 4096`, `OUT-C A/H: 4096`). -/
theorem jComplete_extSalt_boundary_fixture :
    let d1 : Dig := List.Vector.replicate 32 1
    let s : Fin (2 ^ 11) → Dig := fun _ => d1
    extSalt s 0 = d1 ∧ extSalt s (2 ^ 11) = zeroDig ∧ d1 ≠ zeroDig ∧
      jInstalledEpSpec.te.n = 256 ∧ jInstalledEpSpec.inAH.A.n = 4096 ∧
      jInstalledEpSpec.outAH.H.n = 4096 := by
  refine ⟨?_, ?_, by decide, rfl, rfl, rfl⟩
  · exact extSalt_lt _ (by decide)
  · simp [extSalt]

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises inRange := inRange = true
  honestAccepts inRange :=
    let d1 : Dig := List.Vector.replicate 32 1
    let s : Fin (2 ^ 11) → Dig := fun _ => d1
    let idx := if inRange then 0 else 2 ^ 11
    extSalt s idx = d1 ∧
      extSalt s (2 ^ 11) = zeroDig ∧
      jInstalledEpSpec.te.n = 256 ∧
      (∀ (rJ : JJointFirstRung) (tJ : JJointTailChain)
         (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain),
        2 ^ 512 ∣ Fintype.card (JCompleteIdealCoins rJ tJ rB tB))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨jComplete_extSalt_boundary_fixture.1,
     jComplete_extSalt_boundary_fixture.2.1,
     rfl,
     fun rJ tJ rB tB => jCompleteCoins_h512 rJ tJ rB tB⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
