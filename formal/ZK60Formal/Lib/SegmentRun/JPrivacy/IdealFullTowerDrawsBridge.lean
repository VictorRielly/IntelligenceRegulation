/-
D102 Step 7 — J9 Milestone 12: Full 4-Rung Ideal Level-1 Tower Coin Installation
(`src/first → W2 → W3 → BASE` + Independent BASE Mask) Across Joint & All 26 Blocks.

Extends `IdealL1DrawsBridge` (M11) by wiring EVERY remaining non-salt tower coin in
`JNativeL1Coins E rJ tJ rB tB` directly into Sol's concrete `ShieldSample.Draws` record
(`jInstallFullL1Draws d z`):
- `firstSwitch` (`src → W2` / `union → W2`),
- `secondSwitch` (`W2 → W3`: `771` joint / `735` per-block extension-field fillers + W3 fresh pads & U),
- `thirdSwitch` (`W3 → BASE`: `773` joint / `771` per-block extension-field fillers + W4 fresh pads, `freshU = []`),
- `base : ProverTower.BaseCoins` (`2,048` independent BASE mask message words `dm` + `120` BASE mask pads `dp`).

Key results on `s := ShieldSample.fromAdmissible ... (jInstallFullL1Draws d z)`:
1. **Exact fill-size conservation across all 3 switches (`jFullL1_fill_counts`):**
   - Joint tower: `15,823` (src→W2), `771` (W2→W3), `773` (W3→BASE).
   - Every `/2` block tower (`k : Fin 26`): `32,203` (union→W2), `735` (W2→W3), `771` (W3→BASE).
2. **All 81 `switchPack` sites across the 28-segment run succeed unconditionally after any
   successful `ProverFold.proveMaskedFold`:**
   - `jFullL1_joint_w2_after_fold`, `jFullL1_joint_w3_after_fold`, `jFullL1_joint_w4_after_fold`,
   - `jFullL1_block_w2_after_fold`, `jFullL1_block_w3_after_fold`, `jFullL1_block_w4_after_fold`,
   with exact `.toK shdP_U` recovery for every W2, W3, and BASE switch filler word via
   `jIdealL1_switch_word_at`.
3. **Independent BASE mask validity & coordinate recovery (`jFullL1_joint_baseMask_ok`,
   `jFullL1_block_baseMask_ok`, `jFullL1_baseMask_words`):**
   Both joint and all 26 block BASE masks satisfy `ProverCommit.sourceRowsOk (w4.withRole .baseMask) = true`
   and recover every ideal `dm : Fin 2048 → shdP_K` and `dp : Fin 120 → shdP_K` via `.toK shdP_U`.
4. **Full backwards compatibility with M11 (`jFullL1_joint_custody`, `jFullL1_block_packs`):**
   Joint entry-seal custody and all 26 blocks' A/H source packing hold unchanged on `jInstallFullL1Draws`.

Scope limits: Merkle salts, preceding fold success, equality of folded data to the ideal
row-fold model, Merkle commitment/opening execution, and endpoint PCS/segment L2 coins remain separate.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit ZK60.Exec ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.J ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge
open ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

/-! ## 1. Extracting W2, W3, and BASE Coin Slices from `ChainAt shdP_K [w2, w3] base` -/

/-- Exact W2 → W3 switch filler count `rW2.fl` of a two-mid-rung tail chain. -/
def tailW2Fl {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) : ℕ :=
  match t with
  | .cons rW2 _ => rW2.fl

/-- Exact W3 → BASE switch filler count `rW3.fl` of a two-mid-rung tail chain. -/
def tailW3Fl {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) : ℕ :=
  match t with
  | .cons _ (.cons rW3 _) => rW3.fl

/-- W2 → W3 extension-field switch filler from `t.Coins`. -/
def tailW2Fill {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins) : Fin (tailW2Fl t) → shdP_K := by
  cases t with
  | cons _ _ => exact z.1.2

/-- W3's `LaterCoins` (fresh pads, fresh U, U's pads) from `t.Coins`. -/
def tailW3Coins {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins) : LaterCoins shdP_K w3.r w3.Q w3.k := by
  cases t with
  | cons _ rest =>
    cases rest with
    | cons _ _ => exact z.2.1.1

/-- W3 → BASE extension-field switch filler from `t.Coins`. -/
def tailW3Fill {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins) : Fin (tailW3Fl t) → shdP_K := by
  cases t with
  | cons _ rest =>
    cases rest with
    | cons _ _ => exact z.2.1.2

/-- BASE's ideal `ZK60.B6b.BaseCoins` `(dm, dp, W4_pads)` from `t.Coins`. -/
def tailBaseCoins {w2 w3 : FoldShape} {base : BaseShape}
    (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins) : ZK60.B6b.BaseCoins shdP_K base.n base.Q := by
  cases t with
  | cons _ rest =>
    cases rest with
    | cons _ rest2 =>
      cases rest2 with
      | base _ => exact z.2.2

/-- Populate a W3 → BASE (`w4`, unmasked) `SwitchCoins` record from the ideal W3→BASE filler
and BASE's row pads `zBase.2.2`, leaving `freshU = []` and keeping the caller's salts. -/
noncomputable def idealBaseSwitchCoins {n Q fl : ℕ} (fill : Fin fl → shdP_K)
    (zBase : ZK60.B6b.BaseCoins shdP_K n Q) (salts : ℕ → Dig) : SwitchCoins where
  unusedWords := idealExtWords fill
  freshPads := idealExtWords zBase.2.2
  freshU := []
  salts := salts

/-- Populate a `ProverTower.BaseCoins` record from `zBase.1` (`dm`) and `zBase.2.1` (`dp`),
keeping the caller's salts. -/
noncomputable def idealBaseMaskCoins {n Q : ℕ} (zBase : ZK60.B6b.BaseCoins shdP_K n Q)
    (salts : ℕ → Dig) : ProverTower.BaseCoins where
  message := idealExtWords zBase.1
  pads := idealExtWords zBase.2.1
  salts := salts

/-- Populate ALL 4 rungs (`firstSwitch`, `secondSwitch`, `thirdSwitch`, `base`) of a
`ProverTower.TowerCoins` record from ONE `(fill1, tailZ)` tower sample, preserving all salts. -/
noncomputable def idealTowerCoins {w2 w3 : FoldShape} {base : BaseShape} {fl1 : ℕ}
    (orig : ProverTower.TowerCoins) (fill1 : Fin fl1 → shdP_K)
    (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins) : ProverTower.TowerCoins where
  firstSwitch := idealSwitchCoins fill1 (headLaterCoins t z) orig.firstSwitch.salts
  secondSwitch := idealSwitchCoins (tailW2Fill t z) (tailW3Coins t z) orig.secondSwitch.salts
  thirdSwitch := idealBaseSwitchCoins (tailW3Fill t z) (tailBaseCoins t z) orig.thirdSwitch.salts
  base := idealBaseMaskCoins (tailBaseCoins t z) orig.base.salts

/-- **Full ideal Level-1 installation into `ShieldSample.Draws`**:
extends `jInstallIdealL1Draws` by wiring ALL 4 tower rungs (source/first → W2 → W3 → BASE +
independent BASE mask) on BOTH the joint tower and all 26 compact `/2` block towers from ONE
`JNativeL1Coins E rJ tJ rB tB` sample `z`. -/
noncomputable def jInstallFullL1Draws (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB) : ShieldSample.Draws := { d with
  pairs := fun i => pairToFp2 (z.2.1.2.1 i)
  jointUnused := Fp.ofGF ∘ z.2.1.1
  joint := { d.joint with
    sourceU := idealExtWords z.2.1.2.2.1.1.2.1 ++ idealExtWords z.2.1.2.2.1.1.2.2
    switch := idealTowerCoins d.joint.switch z.2.1.2.2.1.2 tJ z.2.1.2.2.2 }
  compact := fun k => { d.compact k with
    aPairs := fun i => pairToFp2 ((z.2.2 k).2.1 (Fin.castAdd 44 i))
    hPairs := fun i => pairToFp2 ((z.2.2 k).2.1 (Fin.natAdd 111 i))
    aUnused := Fp.ofGF ∘ fun i => (z.2.2 k).1.1 (i.cast (by decide))
    hUnused := Fp.ofGF ∘ fun i => (z.2.2 k).1.2 (i.cast (by decide))
    firstU := idealExtWords (z.2.2 k).2.2.1.1.2.1 ++ idealExtWords (z.2.2 k).2.2.1.1.2.2
    tower := idealTowerCoins (d.compact k).tower (z.2.2 k).2.2.1.2 (tB k) (z.2.2 k).2.2.2 } }

/-! ## 2. Exact Fill Counts Across All 3 Switches (Joint & 26 Blocks) -/

private theorem rung_fl_card {a : FoldShape} {I : Type} [Fintype I] (r : RungAt shdP_K a I) :
    Fintype.card I = a.n + a.Q + (2 * a.k + 1) + a.Q + r.fl := by
  have h := Fintype.card_congr r.e
  simpa only [Cells, Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using h

/-- Exact W2 → W3 switch filler count on the joint tower (`771` extension-field words). -/
theorem joint_w2_fl_eq (tJ : JJointTailChain) : tailW2Fl tJ = 771 := by
  cases tJ with
  | cons rW2 rest =>
    have h := rung_fl_card (I := Fin 17 × Fin 1024) rW2
    change Fintype.card (Fin 17 × Fin 1024) = 16384 + 120 + (2 * 6 + 1) + 120 + rW2.fl at h
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    change rW2.fl = 771
    omega

/-- Exact W3 → BASE switch filler count on the joint tower (`773` extension-field words). -/
theorem joint_w3_fl_eq (tJ : JJointTailChain) : tailW3Fl tJ = 773 := by
  cases tJ with
  | cons _ rest =>
    cases rest with
    | cons rW3 _ =>
      have h := rung_fl_card (I := Fin 2048) rW3
      change Fintype.card (Fin 2048) = 1024 + 120 + (2 * 5 + 1) + 120 + rW3.fl at h
      simp only [Fintype.card_fin] at h
      change rW3.fl = 773
      omega

/-- Exact W2 → W3 switch filler count on every `/2` block tower (`735` extension-field words). -/
theorem block_w2_fl_eq (tB : JBlkTailChain) : tailW2Fl tB = 735 := by
  cases tB with
  | cons rW2 rest =>
    have h := rung_fl_card (I := Fin 33 × Fin 1024) rW2
    change Fintype.card (Fin 33 × Fin 1024) = 32768 + 138 + (2 * 6 + 1) + 138 + rW2.fl at h
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    change rW2.fl = 735
    omega

/-- Exact W3 → BASE switch filler count on every `/2` block tower (`771` extension-field words). -/
theorem block_w3_fl_eq (tB : JBlkTailChain) : tailW3Fl tB = 771 := by
  cases tB with
  | cons _ rest =>
    cases rest with
    | cons rW3 _ =>
      have h := rung_fl_card (I := Fin 2048) rW3
      change Fintype.card (Fin 2048) = 1024 + 120 + (2 * 6 + 1) + 120 + rW3.fl at h
      simp only [Fintype.card_fin] at h
      change rW3.fl = 771
      omega

/-- Installed Shield3B joint W3 and W4 (`BASE`) shapes. -/
abbrev jJointW3Shp : Shp := OutWire.shield3bOutJointGeo.later.w3
abbrev jJointW4Shp : Shp := OutWire.shield3bOutJointGeo.later.w4
/-- Installed Shield3B block W3 and W4 (`BASE`) shapes. -/
abbrev jBlockW3Shp : Shp := ZK60.J.Blk.laterV2.w3
abbrev jBlockW4Shp : Shp := ZK60.J.Blk.laterV2.w4

/-! ## 3. Backwards Compatibility with M11 (Joint Custody, 26-Block Packing, W2 Switch) -/

/-- Joint entry-seal custody holds verbatim on `jInstallFullL1Draws`. -/
theorem jFullL1_joint_custody {Source : Type}
    (commit : List Fp → Option Source) (sourceRoot : Source → Dig)
    (binding : Dig) (t : Tr)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (s₀ : WireRun.RunState Source)
    (hstart : InstalledProducer.startWithCommit commit sourceRoot binding t
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallFullL1Draws d z)).prepared
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallFullL1Draws d z)).unusedJoint =
        some s₀) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallFullL1Draws d z)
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
        (s.prepared.filled s.unusedJoint)[(maskPair i).1]? = some (Fp.ofGF (z.2.1.2.1 i).1) ∧
        (s.prepared.filled s.unusedJoint)[(maskPair i).2]? = some (Fp.ofGF (z.2.1.2.1 i).2)) ∧
      (∀ j : Fin pairFillerCount,
        (s.prepared.filled s.unusedJoint)[planes * width + 2 * sites + j.val]? =
          some (Fp.ofGF (z.2.1.1 j))) :=
  shieldSample_fromAdmissible_custody commit sourceRoot binding t P hR hWeights hIn hOut tok hv
    (jInstallFullL1Draws d z) z.2.1.2.1 z.2.1.1 rfl rfl s₀ hstart

/-- All 26 blocks' A and H source packing succeeds unconditionally on `jInstallFullL1Draws`. -/
theorem jFullL1_block_packs
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)).middle k
    packSource shieldA s.a = some (packedWords s.a) ∧
      packSource shieldH (s.h bga) = some (packedWords (s.h bga)) :=
  jPack_canonical_block _ _ _ (fun _ => pairToFp2_canon _) (fun _ => pairToFp2_canon _)
    (fun _ => Fp.ofGF_canon _) (fun _ => Fp.ofGF_canon _) bga

/-- Joint W2 first-switch packing succeeds after any successful first fold on `jInstallFullL1Draws`. -/
theorem jFullL1_joint_w2_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jJointSrcShp coeff data pads mask start = some (p, st)) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)
    let c := s.joint.switch.firstSwitch
    switchPack jJointSrcShp jJointW2Shp st s.joint.sourceU c =
      some ⟨carryVec st s.joint.sourceU ++ idealExtWords z.2.1.2.2.1.2, c.freshPads, c.freshU⟩ :=
  jIdealL1_joint_switch_after_fold P hR hw hi ho tok hv d z H coeff data pads mask start p st h

/-- All 26 blocks' W2 first-switch packing succeeds after any successful first fold on `jInstallFullL1Draws`. -/
theorem jFullL1_block_w2_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jBlockSrcShp coeff data pads mask start = some (p, st)) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)).middle k
    let c := s.tower.firstSwitch
    switchPack jBlockSrcShp jBlockW2Shp st s.firstU c =
      some ⟨carryVec st s.firstU ++ idealExtWords (z.2.2 k).2.2.1.2, c.freshPads, c.freshU⟩ :=
  jIdealL1_block_switch_after_fold P hR hw hi ho tok hv d z k H coeff data pads mask start p st h

/-! ## 4. W2 → W3 and W3 → BASE (`w4`) `switchPack` Totality (Joint & All 26 Blocks) -/

private theorem idealExtWords_canon' {n : ℕ} (f : Fin n → shdP_K) :
    (idealExtWords f).all canon = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h := ZK60.HonestClassify.ofK_canon shdP_U shdP_hbij (f i)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩

private theorem idealExtWords_len' {n : ℕ} (f : Fin n → shdP_K) :
    (idealExtWords f).length = n := List.length_ofFn

private theorem flat_pads_len {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    (List.ofFn (fun i => idealExtWords (p i))).flatten.length = r * Q := by
  rw [List.length_flatten, List.map_ofFn]
  have he : List.length ∘ (fun i => idealExtWords (p i)) = fun _ => Q := by
    funext i; exact idealExtWords_len' _
  rw [he, List.ofFn_const, List.sum_replicate_nat]

private theorem flat_pads_canon {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    (List.ofFn (fun i => idealExtWords (p i))).flatten.all canon = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨row, hr, hm⟩ := List.mem_flatten.mp hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact List.all_eq_true.mp (idealExtWords_canon' (p i)) x hm

private theorem switch_w3_ok {r w Q checks code k fl : ℕ} (old : Shp)
    (st : RoundState) (u : List Fp2)
    (fill : Fin fl → shdP_K) (z : LaterCoins shdP_K r Q k) (salts : ℕ → Dig)
    (hgeo : 2 ≤ w ∧ 0 < r ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ isPow2 w = true ∧ 2 * k + 1 = 1 + 2 * rowVars r)
    (hcap : old.width + old.pads + (old.maskWords + old.pads) + fl = r * w)
    (hlast : (r - 1) * w < old.width + old.pads + (old.maskWords + old.pads))
    (hd : st.data.length = old.width) (hp : st.pads.length = old.pads)
    (hu : u.length = old.maskWords + old.pads) (hc : (carryVec st u).all canon = true) :
    let c := idealSwitchCoins fill z salts
    switchPack old ⟨.w3, r, w, Q, checks, code⟩ st u c =
      some ⟨carryVec st u ++ idealExtWords fill, c.freshPads, c.freshU⟩ := by
  obtain ⟨hw, hr, hch, hq, hwq, hcode, hdom, hpow, hm⟩ := hgeo
  have hcl : (carryVec st u).length = old.width + old.pads + (old.maskWords + old.pads) := by
    simp [carryVec, hd, hp, hu, Nat.add_assoc]
  have hbound : (carryVec st u).length ≤ r * w := by omega
  have hlast' : (r - 1) * w < (carryVec st u).length := by omega
  let c := idealSwitchCoins fill z salts
  let t : Shp := ⟨.w3, r, w, Q, checks, code⟩
  let rows : SourceRows := ⟨carryVec st u ++ idealExtWords fill, c.freshPads, c.freshU⟩
  have ok : sourceRowsOk t rows = true := by
    change (decide (2 ≤ w ∧ 0 < r ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ (carryVec st u ++ idealExtWords fill).length = r * w ∧
      (List.ofFn (fun i => idealExtWords (z.1 i))).flatten.length = r * Q ∧
      (idealExtWords z.2.1 ++ idealExtWords z.2.2).length = (1 + 2 * rowVars r) + Q) && isPow2 w &&
      (rows.data ++ rows.pads ++ rows.u).all canon && (true || _)) = true
    simp only [Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hw, hr, hch, hq, hwq, hcode, hdom, ?_, flat_pads_len _, ?_⟩, hpow⟩, ?_⟩
    · rw [List.length_append, hcl, idealExtWords_len', hcap]
    · rw [List.length_append, idealExtWords_len', idealExtWords_len', hm]
    · simp only [rows, c, idealSwitchCoins, List.all_append, hc, idealExtWords_canon', flat_pads_canon, Bool.and_self]
  change switchPack old t st u c = some rows
  unfold switchPack
  change (do
    guard (st.data.length = old.width ∧ st.pads.length = old.pads ∧ u.length = old.maskWords + old.pads)
    guard ((carryVec st u).length ≤ r * w ∧ (r - 1) * w < (carryVec st u).length)
    guard (sourceRowsOk t rows = true)
    some rows) = some rows
  simp [hd, hp, hu, hbound, hlast', ok]

private theorem switch_w4_ok {w Q checks code fl : ℕ} (old : Shp)
    (st : RoundState) (u : List Fp2)
    (fill : Fin fl → shdP_K) (zBase : ZK60.B6b.BaseCoins shdP_K w Q) (salts : ℕ → Dig)
    (hgeo : 2 ≤ w ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ isPow2 w = true)
    (hcap : old.width + old.pads + (old.maskWords + old.pads) + fl = w)
    (hpos : 0 < old.width + old.pads + (old.maskWords + old.pads))
    (hd : st.data.length = old.width) (hp : st.pads.length = old.pads)
    (hu : u.length = old.maskWords + old.pads) (hc : (carryVec st u).all canon = true) :
    let c := idealBaseSwitchCoins fill zBase salts
    switchPack old ⟨.w4, 1, w, Q, checks, code⟩ st u c =
      some ⟨carryVec st u ++ idealExtWords fill, c.freshPads, []⟩ := by
  obtain ⟨hw, hch, hq, hwq, hcode, hdom, hpow⟩ := hgeo
  have hcl : (carryVec st u).length = old.width + old.pads + (old.maskWords + old.pads) := by
    simp [carryVec, hd, hp, hu, Nat.add_assoc]
  have hbound : (carryVec st u).length ≤ w := by omega
  have hlast' : 0 < (carryVec st u).length := by omega
  let c := idealBaseSwitchCoins fill zBase salts
  let t : Shp := ⟨.w4, 1, w, Q, checks, code⟩
  let rows : SourceRows := ⟨carryVec st u ++ idealExtWords fill, c.freshPads, []⟩
  have ok : sourceRowsOk t rows = true := by
    change (decide (2 ≤ w ∧ 0 < 1 ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ (carryVec st u ++ idealExtWords fill).length = 1 * w ∧
      (idealExtWords zBase.2.2).length = 1 * Q ∧
      ([] : List Fp2).length = 0) && isPow2 w &&
      ((carryVec st u ++ idealExtWords fill) ++ idealExtWords zBase.2.2 ++ []).all canon && (true || _)) = true
    simp only [Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hw, by decide, hch, hq, hwq, hcode, hdom, ?_, ?_, rfl⟩, hpow⟩, ?_⟩
    · rw [List.length_append, hcl, idealExtWords_len']; omega
    · rw [idealExtWords_len']; omega
    · simp only [List.all_append, hc, idealExtWords_canon', List.all_nil, Bool.and_self]
  change switchPack old t st u c = some rows
  unfold switchPack
  change (do
    guard (st.data.length = old.width ∧ st.pads.length = old.pads ∧ u.length = old.maskWords + old.pads)
    guard ((carryVec st u).length ≤ 1 * w ∧ (1 - 1) * w < (carryVec st u).length)
    guard (sourceRowsOk t rows = true)
    some rows) = some rows
  simp [hd, hp, hu, hbound, hlast', ok]

/-- **Joint W2 → W3 `switchPack` succeeds after any successful W2 fold** on `jInstallFullL1Draws`,
placing all `771` ideal extension-field switch fillers `tailW2Fill tJ z.2.1.2.2.2` and W3 fresh pads/U. -/
theorem jFullL1_joint_w3_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jJointW2Shp coeff data pads mask start = some (p, st)) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)
    let uW2 := s.joint.switch.firstSwitch.freshU
    let c := s.joint.switch.secondSwitch
    switchPack jJointW2Shp jJointW3Shp st uW2 c =
      some ⟨carryVec st uW2 ++ idealExtWords (tailW2Fill tJ z.2.1.2.2.2), c.freshPads, c.freshU⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jJointW2Shp _ _ _ _ _ _ _ (by decide) h
  apply switch_w3_ok (r := 17) (w := 1024) (Q := 120) (checks := 120) (code := 14) (k := 5) jJointW2Shp _
    _ _ (tailW3Coins tJ z.2.1.2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jJointW2Shp.maskWords + jJointW2Shp.pads
    rw [List.length_append, idealExtWords_len', idealExtWords_len']; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon', Bool.and_self]
  · rw [joint_w2_fl_eq]; decide

/-- **Joint W3 → BASE (`w4`) `switchPack` succeeds after any successful W3 fold** on
`jInstallFullL1Draws`, placing all `773` ideal extension-field switch fillers `tailW3Fill tJ z.2.1.2.2.2`
and BASE's `120` fresh row pads (`freshU = []`). -/
theorem jFullL1_joint_w4_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jJointW3Shp coeff data pads mask start = some (p, st)) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)
    let uW3 := s.joint.switch.secondSwitch.freshU
    let c := s.joint.switch.thirdSwitch
    switchPack jJointW3Shp jJointW4Shp st uW3 c =
      some ⟨carryVec st uW3 ++ idealExtWords (tailW3Fill tJ z.2.1.2.2.2), c.freshPads, []⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jJointW3Shp _ _ _ _ _ _ _ (by decide) h
  apply switch_w4_ok (w := 2048) (Q := 120) (checks := 120) (code := 15) jJointW3Shp _
    _ _ (tailBaseCoins tJ z.2.1.2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jJointW3Shp.maskWords + jJointW3Shp.pads
    rw [List.length_append, idealExtWords_len', idealExtWords_len']; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon', Bool.and_self]
  · rw [joint_w3_fl_eq]; decide

/-- **All 26 blocks' W2 → W3 `switchPack` succeeds after any successful W2 fold** on
`jInstallFullL1Draws`, placing all `735` ideal extension-field switch fillers `tailW2Fill (tB k)`
and W3 fresh pads/U. -/
theorem jFullL1_block_w3_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jBlockW2Shp coeff data pads mask start = some (p, st)) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)).middle k
    let uW2 := s.tower.firstSwitch.freshU
    let c := s.tower.secondSwitch
    switchPack jBlockW2Shp jBlockW3Shp st uW2 c =
      some ⟨carryVec st uW2 ++ idealExtWords (tailW2Fill (tB k) (z.2.2 k).2.2.2), c.freshPads, c.freshU⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jBlockW2Shp _ _ _ _ _ _ _ (by decide) h
  apply switch_w3_ok (r := 33) (w := 1024) (Q := 120) (checks := 120) (code := 15) (k := 6) jBlockW2Shp _
    _ _ (tailW3Coins (tB k) (z.2.2 k).2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jBlockW2Shp.maskWords + jBlockW2Shp.pads
    rw [List.length_append, idealExtWords_len', idealExtWords_len']; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon', Bool.and_self]
  · rw [block_w2_fl_eq]; decide

/-- **All 26 blocks' W3 → BASE (`w4`) `switchPack` succeeds after any successful W3 fold** on
`jInstallFullL1Draws`, placing all `771` ideal extension-field switch fillers `tailW3Fill (tB k)`
and BASE's `120` fresh row pads (`freshU = []`). -/
theorem jFullL1_block_w4_after_fold
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (H : HIn → Dig) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (h : proveMaskedFold H jBlockW3Shp coeff data pads mask start = some (p, st)) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)).middle k
    let uW3 := s.tower.secondSwitch.freshU
    let c := s.tower.thirdSwitch
    switchPack jBlockW3Shp jBlockW4Shp st uW3 c =
      some ⟨carryVec st uW3 ++ idealExtWords (tailW3Fill (tB k) (z.2.2 k).2.2.2), c.freshPads, []⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jBlockW3Shp _ _ _ _ _ _ _ (by decide) h
  apply switch_w4_ok (w := 2048) (Q := 120) (checks := 120) (code := 16) jBlockW3Shp _
    _ _ (tailBaseCoins (tB k) (z.2.2 k).2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jBlockW3Shp.maskWords + jBlockW3Shp.pads
    rw [List.length_append, idealExtWords_len', idealExtWords_len']; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon', Bool.and_self]
  · rw [block_w3_fl_eq]; decide

/-! ## 5. Independent BASE Mask `sourceRowsOk` & Coordinate Recovery -/

private theorem baseMask_rows_ok {w Q checks code : ℕ}
    (zBase : ZK60.B6b.BaseCoins shdP_K w Q) (salts : ℕ → Dig)
    (hgeo : 2 ≤ w ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ isPow2 w = true) :
    let b := idealBaseMaskCoins zBase salts
    sourceRowsOk (Shp.withRole ⟨.w4, 1, w, Q, checks, code⟩ .baseMask) ⟨b.message, b.pads, []⟩ = true := by
  obtain ⟨hw, hch, hq, hwq, hcode, hdom, hpow⟩ := hgeo
  change (decide (2 ≤ w ∧ 0 < 1 ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
    w + Q + 2 ≤ 2 ^ code ∧ (idealExtWords zBase.1).length = 1 * w ∧
    (idealExtWords zBase.2.1).length = 1 * Q ∧
    ([] : List Fp2).length = 0) && isPow2 w &&
    (idealExtWords zBase.1 ++ idealExtWords zBase.2.1 ++ []).all canon && (true || _)) = true
  simp only [Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hw, by decide, hch, hq, hwq, hcode, hdom, ?_, ?_, rfl⟩, hpow⟩, ?_⟩
  · rw [idealExtWords_len']; omega
  · rw [idealExtWords_len']; omega
  · simp only [List.all_append, idealExtWords_canon', List.all_nil, Bool.and_self]

/-- **Joint independent BASE mask passes `sourceRowsOk` and recovers exact `dm` / `dp` coordinates**
on `jInstallFullL1Draws`. -/
theorem jFullL1_joint_baseMask_ok
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)
    let b := s.joint.switch.base
    let zB := tailBaseCoins tJ z.2.1.2.2.2
    sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨b.message, b.pads, []⟩ = true ∧
      (∀ i : Fin 2048, (b.message[i.val]?).map (fun x => x.toK shdP_U) = some (zB.1 i)) ∧
      (∀ j : Fin 120, (b.pads[j.val]?).map (fun x => x.toK shdP_U) = some (zB.2.1 j)) := by
  refine ⟨baseMask_rows_ok (tailBaseCoins tJ z.2.1.2.2.2) _ (by decide), fun i => ?_, fun j => ?_⟩
  · simpa [ShieldSample.fromAdmissible, jInstallFullL1Draws, idealTowerCoins, idealBaseMaskCoins] using
      jIdealL1_switch_word_at [] (tailBaseCoins tJ z.2.1.2.2.2).1 i
  · simpa [ShieldSample.fromAdmissible, jInstallFullL1Draws, idealTowerCoins, idealBaseMaskCoins] using
      jIdealL1_switch_word_at [] (tailBaseCoins tJ z.2.1.2.2.2).2.1 j

/-- **All 26 blocks' independent BASE masks pass `sourceRowsOk` and recover exact `dm` / `dp` coordinates**
on `jInstallFullL1Draws`. -/
theorem jFullL1_block_baseMask_ok
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB) (k : Fin blocks) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullL1Draws d z)).middle k
    let b := s.tower.base
    let zB := tailBaseCoins (tB k) (z.2.2 k).2.2.2
    sourceRowsOk (jBlockW4Shp.withRole .baseMask) ⟨b.message, b.pads, []⟩ = true ∧
      (∀ i : Fin 2048, (b.message[i.val]?).map (fun x => x.toK shdP_U) = some (zB.1 i)) ∧
      (∀ j : Fin 120, (b.pads[j.val]?).map (fun x => x.toK shdP_U) = some (zB.2.1 j)) := by
  refine ⟨baseMask_rows_ok (tailBaseCoins (tB k) (z.2.2 k).2.2.2) _ (by decide), fun i => ?_, fun j => ?_⟩
  · change ((idealExtWords (tailBaseCoins (tB k) (z.2.2 k).2.2.2).1)[i.val]?).map
      (fun x => x.toK shdP_U) = some ((tailBaseCoins (tB k) (z.2.2 k).2.2.2).1 i)
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using
      jIdealL1_switch_word_at [] (tailBaseCoins (tB k) (z.2.2 k).2.2.2).1 i
  · change ((idealExtWords (tailBaseCoins (tB k) (z.2.2 k).2.2.2).2.1)[j.val]?).map
      (fun x => x.toK shdP_U) = some ((tailBaseCoins (tB k) (z.2.2 k).2.2.2).2.1 j)
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using
      jIdealL1_switch_word_at [] (tailBaseCoins (tB k) (z.2.2 k).2.2.2).2.1 j

/-! ## 6. Owned D103 Non-Vacuity Witness & Discriminating Negative Control -/

/-- Discriminating negative control: `sourceRowsOk` rejects an empty BASE mask (`false`),
proving `baseMask_rows_ok` genuinely checks the `2048`-word message and `120`-word pad lengths. -/
theorem jBaseMask_rejects_empty :
    sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨[], [], []⟩ = false ∧
      sourceRowsOk (jBlockW4Shp.withRole .baseMask) ⟨[], [], []⟩ = false := by
  decide +kernel

private noncomputable def toyBaseCoins : ZK60.B6b.BaseCoins shdP_K 2048 120 :=
  (fun i => algebraMap GF shdP_K (i.val + 5 : ℕ),
   fun j => shdP_U * algebraMap GF shdP_K (j.val + 13 : ℕ),
   fun j => algebraMap GF shdP_K (j.val + 23 : ℕ))

/-- Positive vs negative fixture: `idealBaseMaskCoins toyBaseCoins` passes `sourceRowsOk`
on BOTH joint and block BASE mask shapes while empty rows are rejected (`false`). -/
theorem jFullL1_baseMask_fixture :
    let b := idealBaseMaskCoins toyBaseCoins (fun _ => zeroDig)
    sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨b.message, b.pads, []⟩ = true ∧
      sourceRowsOk (jBlockW4Shp.withRole .baseMask) ⟨b.message, b.pads, []⟩ = true ∧
      sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨[], [], []⟩ = false :=
  ⟨baseMask_rows_ok toyBaseCoins (fun _ => zeroDig) (by decide),
   baseMask_rows_ok toyBaseCoins (fun _ => zeroDig) (by decide),
   jBaseMask_rejects_empty.1⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises useIdeal := useIdeal = true
  honestAccepts useIdeal :=
    let b := idealBaseMaskCoins toyBaseCoins (fun _ => zeroDig)
    let rows : SourceRows := if useIdeal then ⟨b.message, b.pads, []⟩ else ⟨[], [], []⟩
    sourceRowsOk (jJointW4Shp.withRole .baseMask) rows = true ∧
      sourceRowsOk (jBlockW4Shp.withRole .baseMask) rows = true ∧
      sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨[], [], []⟩ = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, jFullL1_baseMask_fixture⟩

end ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
