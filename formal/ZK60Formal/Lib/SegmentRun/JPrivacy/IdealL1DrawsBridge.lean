/-
D102 Step 7 — J9 Milestone 11: Unified Ideal Level-1 `ShieldSample.Draws` Installation,
26-Block A/H Source Packing, Joint Custody, and First-Switch W2 Packing Bridge
(Incorporating Astra's `J8IdealBlockPacking`, `6efa4cde...`, and `J8IdealSwitch`, `4df03f09...`,
with attribution).

Wires ONE ideal `JNativeL1Coins E rJ tJ rB tB` sample `z` directly into Sol's concrete
`ShieldSample.Draws` record via `jInstallIdealL1Draws d z`, closing all source-packing and
first-switch W2 packing refusal sites across the joint boundary tower and all 26 blocks on
`ShieldSample.fromAdmissible`:

1. **Joint entry-seal custody (`jIdealL1_joint_custody`):**
   `s.prepared` and `s.unusedJoint` install all `54` joint mask pairs `z.2.1.2.1` at
   `(maskPair i)` and all `524,180` joint base fillers `z.2.1.1` at `planes * width + 2 * sites + j`,
   satisfying full `InstalledProducer.startWithCommit` custody.

2. **All 26 blocks' A and H source packing (`jIdealL1_block_packs`, `jIdealL1_block_pair_words`,
   `jIdealL1_block_filler_words`, credited to Astra `J8IdealBlockPacking`):**
   For every admissible input, every `k : Fin 26`, and every H challenge triple `bga`:
   - `BlockSources.packSource shieldA s.a = some (packedWords s.a)`
   - `BlockSources.packSource shieldH (s.h bga) = some (packedWords (s.h bga))`
   - Exact limb recovery for all `111` A pairs, `44` H pairs, `392,994` A base fillers,
     and `720,808` H base fillers at their physical packed addresses.

3. **Joint and 26-block first-switch W2 packing (`jIdealL1_joint_switch_after_fold`,
   `jIdealL1_block_switch_after_fold`, `jIdealL1_switch_word_at`, credited to Astra
   `J8IdealSwitch`):**
   After any successful executable `ProverFold.proveMaskedFold`, `ProverCommit.switchPack`
   into W2 ALWAYS succeeds on the joint tower (`15,823` extension-field switch filler words)
   and every one of the 26 block towers (`32,203` extension-field switch filler words),
   with exact `.toK shdP_U` recovery at every carried-length + `j` address.

Scope limits: preceding fold success, equality of folded data to the ideal row-fold model,
following W2/W3/BASE commitment/opening success, and later switch/salt coins remain separate.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ShieldSampleBridge

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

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

/-! ## 1. Unified Ideal Level-1 Installation into `ShieldSample.Draws` -/

/-- Encode an ideal `Fin n → shdP_K` vector into canonical `List Fp2` words via `ofK`. -/
noncomputable def idealExtWords {n : ℕ} (f : Fin n → shdP_K) : List Fp2 :=
  List.ofFn (fun i => ZK60.HonestClassify.ofK shdP_U shdP_hbij (f i))

private theorem idealExtWords_canon {n : ℕ} (f : Fin n → shdP_K) :
    (idealExtWords f).all canon = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h := ZK60.HonestClassify.ofK_canon shdP_U shdP_hbij (f i)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩

private theorem idealExtWords_len {n : ℕ} (f : Fin n → shdP_K) :
    (idealExtWords f).length = n := List.length_ofFn

/-- Populate a W2 `SwitchCoins` record from the ideal first-switch extension filler `fill` and
the next rung's independent `LaterCoins` (retaining the caller's Merkle salts). -/
noncomputable def idealSwitchCoins {r Q k fl : ℕ} (fill : Fin fl → shdP_K)
    (z : LaterCoins shdP_K r Q k) (salts : ℕ → Dig) : SwitchCoins where
  unusedWords := idealExtWords fill
  freshPads := (List.ofFn (fun i => idealExtWords (z.1 i))).flatten
  freshU := idealExtWords z.2.1 ++ idealExtWords z.2.2
  salts := salts

/-- Extract the head rung's `LaterCoins` from a non-empty `ChainAt` tail. -/
def headLaterCoins {a : FoldShape} {l : List FoldShape} {b : BaseShape}
    (rest : ChainAt shdP_K (a :: l) b) (z : rest.Coins) : LaterCoins shdP_K a.r a.Q a.k := by
  cases rest with
  | cons _ _ => exact z.1.1

/-- Install ONE ideal `JNativeL1Coins` sample `z` across ALL joint and 26-block Level-1
source and first-switch W2 coin lanes in `ShieldSample.Draws` (unifying Astra's
`J8IdealBlockPacking.installSourceDraws` and `J8IdealSwitch.install`). -/
noncomputable def jInstallIdealL1Draws (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB) : ShieldSample.Draws := { d with
  pairs := fun i => pairToFp2 (z.2.1.2.1 i)
  jointUnused := Fp.ofGF ∘ z.2.1.1
  joint := { d.joint with
    sourceU := idealExtWords z.2.1.2.2.1.1.2.1 ++ idealExtWords z.2.1.2.2.1.1.2.2
    switch := { d.joint.switch with
      firstSwitch := idealSwitchCoins z.2.1.2.2.1.2 (headLaterCoins tJ z.2.1.2.2.2)
        d.joint.switch.firstSwitch.salts } }
  compact := fun k => { d.compact k with
    aPairs := fun i => pairToFp2 ((z.2.2 k).2.1 (Fin.castAdd 44 i))
    hPairs := fun i => pairToFp2 ((z.2.2 k).2.1 (Fin.natAdd 111 i))
    aUnused := Fp.ofGF ∘ fun i => (z.2.2 k).1.1 (i.cast (by decide))
    hUnused := Fp.ofGF ∘ fun i => (z.2.2 k).1.2 (i.cast (by decide))
    firstU := idealExtWords (z.2.2 k).2.2.1.1.2.1 ++ idealExtWords (z.2.2 k).2.2.1.1.2.2
    tower := { (d.compact k).tower with
      firstSwitch := idealSwitchCoins (z.2.2 k).2.2.1.2 (headLaterCoins (tB k) (z.2.2 k).2.2.2)
        (d.compact k).tower.firstSwitch.salts } } }

/-! ## 2. Joint Source Custody under `jInstallIdealL1Draws` -/

/-- **Joint entry-seal custody under `jInstallIdealL1Draws`**: starting `InstalledProducer` from
`ShieldSample.fromAdmissible ... (jInstallIdealL1Draws d z)` commits all `54` ideal joint
mask pairs `z.2.1.2.1` and all `524,180` ideal joint base fillers `z.2.1.1` at their exact
physical offsets with full linear pair-ownership initialization. -/
theorem jIdealL1_joint_custody {Source : Type}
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
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallIdealL1Draws d z)).prepared
      (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallIdealL1Draws d z)).unusedJoint =
        some s₀) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv (jInstallIdealL1Draws d z)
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
    (jInstallIdealL1Draws d z) z.2.1.2.1 z.2.1.1 rfl rfl s₀ hstart

/-! ## 3. All 26 Blocks' A & H Source Packing (Credited to Astra `J8IdealBlockPacking`) -/

private theorem rows_length {α : Type} {n m : ℕ} (f : Fin n → Fin m → α) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.length = n * m := by
  rw [List.length_flatten, List.map_ofFn]
  have h : (List.length ∘ fun k => List.ofFn (f k)) = fun _ => m := by
    funext k; exact List.length_ofFn
  rw [h, List.ofFn_const, List.sum_replicate_nat]

private theorem pair_length (ps : List Fp2) :
    (ps.flatMap fun p => [p.c0, p.c1]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]; omega

private theorem pack_ok (g : SourceLayout) (v : SourceWords)
    (hg : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧ 0 < g.dataRows)
    (hcap : g.used ≤ g.capacity) (hd : v.data.length = g.messageWords) (hp : v.pairs.length = g.count)
    (hf : v.unused.length = g.capacity - g.used)
    (dc : ∀ w ∈ v.data, w.Canon) (pc : ∀ p ∈ v.pairs, p.Canon) (fc : ∀ w ∈ v.unused, w.Canon) :
    packSource g v = some (packedWords v) := by
  have hlen : (packedWords v).length = g.capacity := by
    simp only [packedWords, List.length_append, pair_length, hd, hp, hf]
    change g.used + (g.capacity - g.used) = g.capacity
    omega
  have hall : (packedWords v).all (fun w => decide (w.v < P64)) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    apply decide_eq_true
    change w.v.toNat < P64.toNat
    change w.Canon
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_append.mp h with h | h
      · exact dc _ h
      · obtain ⟨p, hpm, hw⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact (pc _ hpm).1
        · exact (pc _ hpm).2
    · exact fc _ h
  simp [packSource, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hd, hp, hf, hlen, hall]

private theorem rows_canon {n m : ℕ} (f : Fin n → Fin m → Fp) (hc : ∀ i j, (f i j).Canon) :
    ∀ w ∈ (List.ofFn fun i => List.ofFn (f i)).flatten, w.Canon := by
  intro w hw
  obtain ⟨row, hr, hwr⟩ := List.mem_flatten.mp hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hwr
  exact hc i j

private theorem canon_if (p : Prop) [Decidable p] (a b : Fp) (ha : a.Canon) (hb : b.Canon) :
    (if p then a else b).Canon := by split <;> assumption

private theorem canon_dif (p : Prop) [Decidable p] (a : p → Fp) (b : ¬p → Fp)
    (ha : ∀ h, (a h).Canon) (hb : ∀ h, (b h).Canon) : (if h : p then a h else b h).Canon := by
  split <;> first | apply ha | apply hb

private theorem a_canon {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (r : Fin 2504) (j : Fin 16384) :
    (blkU1TAData w rnd r j).Canon := by
  unfold blkU1TAData
  repeat' first | apply canon_if | apply canon_dif <;> intro _ | exact Fp.ofGF_canon _ | exact (by decide : Fp.zero.Canon)

private theorem h_canon {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) (r : Fin 2606) (j : Fin 16384) :
    (blkU1THData w rnd bga r j).Canon := by
  unfold blkU1THData
  split
  · dsimp only
    split
    · exact (ZK60.HonestClassify.ofK_canon _ _ _).2
    · exact (ZK60.HonestClassify.ofK_canon _ _ _).1
  · split <;> exact Fp.ofGF_canon _

private theorem ofFn_canon {α : Type} {n : ℕ} {Q : α → Prop} (f : Fin n → α) (h : ∀ i, Q (f i)) :
    ∀ z ∈ List.ofFn f, Q z := by
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact h i

private theorem pack_grid (g : SourceLayout) {n w np nf : ℕ} (row : Fin n → Fin w → Fp)
    (pairs : Fin np → Fp2) (fill : Fin nf → Fp)
    (hg : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧ 0 < g.dataRows)
    (hcap : g.used ≤ g.capacity) (hn : n * w = g.messageWords)
    (hp : np = g.count) (hf : nf = g.capacity - g.used)
    (dc : ∀ i j, (row i j).Canon) (pc : ∀ i, (pairs i).Canon) (fc : ∀ i, (fill i).Canon) :
    let v : SourceWords := ⟨(List.ofFn fun i => List.ofFn (row i)).flatten, List.ofFn pairs, List.ofFn fill⟩
    packSource g v = some (packedWords v) :=
  pack_ok g _ hg hcap ((rows_length row).trans hn) (List.length_ofFn.trans hp)
    (List.length_ofFn.trans hf) (rows_canon row dc) (ofFn_canon pairs pc) (ofFn_canon fill fc)

/-- Any canonical `CompactBlockCoins` passes `packSource` on both `shieldA` and `shieldH`
(credited to Astra, `J8IdealBlockPacking.pack_canonical_block`). -/
theorem jPack_canonical_block {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
    (ap : ∀ i, (c.aPairs i).Canon) (hp : ∀ i, (c.hPairs i).Canon)
    (af : ∀ i, (c.aUnused i).Canon) (hf : ∀ i, (c.hUnused i).Canon) (bga : Fp2 × Fp2 × Fp2) :
    let s := blockOfWitness w rnd c
    packSource shieldA s.a = some (packedWords s.a) ∧
      packSource shieldH (s.h bga) = some (packedWords (s.h bga)) := by
  let a := fun (r : Fin 2280) (j : Fin 16384) => blkU1TAData w rnd ⟨r.val, r.isLt.trans (by decide)⟩ j
  let h := fun (r : Fin 2516) (j : Fin 16384) => blkU1THData w rnd bga ⟨r.val, r.isLt.trans (by decide)⟩ j
  exact ⟨pack_grid shieldA a c.aPairs c.aUnused (by decide) (by decide) rfl rfl rfl
      (fun r j => a_canon w rnd _ j) ap af,
    pack_grid shieldH h c.hPairs c.hUnused (by decide) (by decide) rfl rfl rfl
      (fun r j => h_canon w rnd bga _ j) hp hf⟩

/-- **All 26 blocks' A and H source packing succeeds unconditionally under `jInstallIdealL1Draws`**
(credited to Astra, `J8IdealBlockPacking.admissible_packs`). -/
theorem jIdealL1_block_packs
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
    packSource shieldA s.a = some (packedWords s.a) ∧
      packSource shieldH (s.h bga) = some (packedWords (s.h bga)) :=
  jPack_canonical_block _ _ _ (fun _ => pairToFp2_canon _) (fun _ => pairToFp2_canon _)
    (fun _ => Fp.ofGF_canon _) (fun _ => Fp.ofGF_canon _) bga

private theorem data_length_of_pack (g : SourceLayout) (v : SourceWords)
    (h : packSource g v = some (packedWords v)) : v.data.length = g.messageWords := by
  by_contra hn
  simp [packSource, hn] at h

private theorem unused_word (g : SourceLayout) (v : SourceWords) (j : ℕ)
    (hd : v.data.length = g.messageWords) (hp : v.pairs.length = g.count) :
    (packedWords v)[g.used + j]? = v.unused[j]? := by
  have he : (v.data ++ v.pairs.flatMap (fun p => [p.c0, p.c1])).length = g.used := by
    rw [List.length_append, pair_length, hd, hp, SourceLayout.used]
  unfold packedWords
  rw [List.getElem?_append_right (by omega), he, Nat.add_sub_cancel_left]

private theorem read_fill {n : ℕ} (g : SourceLayout) (v : SourceWords) (f : Fin n → Fp)
    (hpack : packSource g v = some (packedWords v)) (hp : v.pairs.length = g.count)
    (hv : v.unused = List.ofFn f) (i : Fin n) : (packedWords v)[g.used + i.val]? = some (f i) := by
  rw [unused_word g v i (data_length_of_pack _ _ hpack) hp, hv]
  simp

/-- **All 26 blocks' A (`392,994`) and H (`720,808`) base filler words appear at exact packed offsets**
under `jInstallIdealL1Draws` (credited to Astra, `J8IdealBlockPacking.admissible_filler_words`). -/
theorem jIdealL1_block_filler_words
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2)
    (i : Fin (shieldA.capacity - shieldA.used)) (j : Fin (shieldH.capacity - shieldH.used)) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
    (packedWords s.a)[shieldA.used + i.val]? = some (Fp.ofGF ((z.2.2 k).1.1 (i.cast (by decide)))) ∧
      (packedWords (s.h bga))[shieldH.used + j.val]? = some (Fp.ofGF ((z.2.2 k).1.2 (j.cast (by decide)))) := by
  let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
  obtain ⟨ha, hh⟩ := jIdealL1_block_packs P hR hw hi ho tok hv d z k bga
  have au : s.a.unused = List.ofFn ((jInstallIdealL1Draws d z).compact k).aUnused := by
    simp only [s, ShieldSample.fromAdmissible, blockOfWitness]
  have hu : (s.h bga).unused = List.ofFn ((jInstallIdealL1Draws d z).compact k).hUnused := by
    simp only [s, ShieldSample.fromAdmissible, blockOfWitness]
  exact ⟨read_fill shieldA s.a ((jInstallIdealL1Draws d z).compact k).aUnused ha List.length_ofFn au i,
    read_fill shieldH (s.h bga) ((jInstallIdealL1Draws d z).compact k).hUnused hh List.length_ofFn hu j⟩

/-- **All 26 blocks' `111` A pairs and `44` H pairs appear at exact packed limb offsets**
under `jInstallIdealL1Draws` (credited to Astra, `J8IdealBlockPacking.admissible_pair_words`). -/
theorem jIdealL1_block_pair_words
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws)
    {E : JEndpointPcsSpec} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (i : Fin 111) (j : Fin 44) :
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
    let ma := (z.2.2 k).2.1 (Fin.castAdd 44 i)
    let mh := (z.2.2 k).2.1 (Fin.natAdd 111 j)
    ((packedWords s.a)[shieldA.messageWords + 2 * i.val]? = some (Fp.ofGF ma.1) ∧
      (packedWords s.a)[shieldA.messageWords + 2 * i.val + 1]? = some (Fp.ofGF ma.2)) ∧
    ((packedWords (s.h bga))[shieldH.messageWords + 2 * j.val]? = some (Fp.ofGF mh.1) ∧
      (packedWords (s.h bga))[shieldH.messageWords + 2 * j.val + 1]? = some (Fp.ofGF mh.2)) := by
  let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
  obtain ⟨ha, hh⟩ := jIdealL1_block_packs P hR hw hi ho tok hv d z k bga
  have ai : i.val < s.a.pairs.length := by
    change i.val < (List.ofFn ((jInstallIdealL1Draws d z).compact k).aPairs).length
    simpa only [List.length_ofFn] using i.isLt
  have hj : j.val < (s.h bga).pairs.length := by
    change j.val < (List.ofFn ((jInstallIdealL1Draws d z).compact k).hPairs).length
    simpa only [List.length_ofFn] using j.isLt
  have h1 := packedPair_at shieldA s.a i (data_length_of_pack _ _ ha) ai
  have h2 := packedPair_at shieldH (s.h bga) j (data_length_of_pack _ _ hh) hj
  have ea : s.a.pairs[i.val] = pairToFp2 ((z.2.2 k).2.1 (Fin.castAdd 44 i)) := List.getElem_ofFn ..
  have eh : (s.h bga).pairs[j.val] = pairToFp2 ((z.2.2 k).2.1 (Fin.natAdd 111 j)) := List.getElem_ofFn ..
  rw [ea] at h1
  rw [eh] at h2
  exact ⟨h1, h2⟩

/-! ## 4. Joint & 26-Block First-Switch W2 Packing (Credited to Astra `J8IdealSwitch`) -/

private theorem pad_len {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    (List.ofFn (fun i => idealExtWords (p i))).flatten.length = r * Q := by
  rw [List.length_flatten, List.map_ofFn]
  have he : List.length ∘ (fun i => idealExtWords (p i)) = fun _ => Q := by
    funext i; exact idealExtWords_len _
  rw [he, List.ofFn_const, List.sum_replicate_nat]

private theorem pad_canon {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    (List.ofFn (fun i => idealExtWords (p i))).flatten.all canon = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨row, hr, hm⟩ := List.mem_flatten.mp hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact List.all_eq_true.mp (idealExtWords_canon (p i)) x hm

/-- Concatenated folded carry vector `st.data ++ st.pads ++ u` entering `switchPack`. -/
def carryVec (st : RoundState) (u : List Fp2) : List Fp2 := st.data ++ st.pads ++ u

private theorem switch_ok {r w Q checks code k fl : ℕ} (old : Shp)
    (st : RoundState) (u : List Fp2)
    (fill : Fin fl → shdP_K) (z : LaterCoins shdP_K r Q k) (salts : ℕ → Dig)
    (hgeo : 2 ≤ w ∧ 0 < r ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ isPow2 w = true ∧ 2 * k + 1 = 1 + 2 * rowVars r)
    (hcap : old.width + old.pads + (old.maskWords + old.pads) + fl = r * w)
    (hlast : (r - 1) * w < old.width + old.pads + (old.maskWords + old.pads))
    (hd : st.data.length = old.width) (hp : st.pads.length = old.pads)
    (hu : u.length = old.maskWords + old.pads) (hc : (carryVec st u).all canon = true) :
    let c := idealSwitchCoins fill z salts
    switchPack old ⟨.w2, r, w, Q, checks, code⟩ st u c =
      some ⟨carryVec st u ++ idealExtWords fill, c.freshPads, c.freshU⟩ := by
  obtain ⟨hw, hr, hch, hq, hwq, hcode, hdom, hpow, hm⟩ := hgeo
  have hcl : (carryVec st u).length = old.width + old.pads + (old.maskWords + old.pads) := by
    simp [carryVec, hd, hp, hu, Nat.add_assoc]
  have hbound : (carryVec st u).length ≤ r * w := by omega
  have hlast' : (r - 1) * w < (carryVec st u).length := by omega
  let c := idealSwitchCoins fill z salts
  let t : Shp := ⟨.w2, r, w, Q, checks, code⟩
  let rows : SourceRows := ⟨carryVec st u ++ idealExtWords fill, c.freshPads, c.freshU⟩
  have ok : sourceRowsOk t rows = true := by
    change (decide (2 ≤ w ∧ 0 < r ∧ 0 < checks ∧ checks ≤ Q ∧ Q ≤ w ∧ code ≤ 32 ∧
      w + Q + 2 ≤ 2 ^ code ∧ (carryVec st u ++ idealExtWords fill).length = r * w ∧
      (List.ofFn (fun i => idealExtWords (z.1 i))).flatten.length = r * Q ∧
      (idealExtWords z.2.1 ++ idealExtWords z.2.2).length = (1 + 2 * rowVars r) + Q) && isPow2 w &&
      (rows.data ++ rows.pads ++ rows.u).all canon && (true || _)) = true
    simp only [Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hw, hr, hch, hq, hwq, hcode, hdom, ?_, pad_len _, ?_⟩, hpow⟩, ?_⟩
    · rw [List.length_append, hcl, idealExtWords_len, hcap]
    · rw [List.length_append, idealExtWords_len, idealExtWords_len, hm]
    · simp only [rows, c, idealSwitchCoins, List.all_append, hc, idealExtWords_canon, pad_canon, Bool.and_self]
  change switchPack old t st u c = some rows
  unfold switchPack
  change (do
    guard (st.data.length = old.width ∧ st.pads.length = old.pads ∧ u.length = old.maskWords + old.pads)
    guard ((carryVec st u).length ≤ r * w ∧ (r - 1) * w < (carryVec st u).length)
    guard (sourceRowsOk t rows = true)
    some rows) = some rows
  simp [hd, hp, hu, hbound, hlast', ok]

private theorem fill_card {a : FoldShape} {I : Type} [Fintype I] (r : RungAt shdP_K a I) :
    Fintype.card I = a.n + a.Q + (2 * a.k + 1) + a.Q + r.fl := by
  have h := Fintype.card_congr r.e
  simpa only [Cells, Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using h

private theorem fill_joint (r : JJointFirstRung) : r.fl = 15823 := by
  have h := fill_card (I := Fin 33 × Fin 16384) r
  change Fintype.card (Fin 33 × Fin 16384) = 524288 + 275 + (2 * 5 + 1) + 275 + r.fl at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

private theorem fill_block (r : JBlkFirstRung) : r.fl = 32203 := by
  have h := fill_card (I := Fin 33 × Fin 32768) r
  change Fintype.card (Fin 33 × Fin 32768) = 1048576 + 275 + (2 * 7 + 1) + 275 + r.fl at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Installed Shield3B joint source and W2 shapes. -/
abbrev jJointSrcShp : Shp := OutWire.shield3bOutJointGeo.src
abbrev jJointW2Shp : Shp := OutWire.shield3bOutJointGeo.later.w2
/-- Installed Shield3B block union source and W2 shapes. -/
abbrev jBlockSrcShp : Shp :=
  ProverBlockTower.unionShape ⟨ZK60.J.Blk.shpAV2, ZK60.J.Blk.shpHV2, ZK60.J.Blk.laterV2.w2⟩
abbrev jBlockW2Shp : Shp := ZK60.J.Blk.laterV2.w2

private theorem zip_canon (x : Fp2) (ls rs : List Fp2) :
    (List.zipWith (fun (l r : Fp2) => l.add (x.mul (r.sub l))) ls rs).all canon = true := by
  induction ls generalizing rs with
  | nil => rfl
  | cons a as ih =>
    cases rs with
    | nil => rfl
    | cons b bs =>
      have hc : canon (a.add (x.mul (b.sub a))) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Fp.add_canon _ _), decide_eq_true (Fp.add_canon _ _)⟩
      simp only [List.zipWith_cons_cons, List.all_cons, hc, ih, Bool.and_self]

private theorem round_canon (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (s t : RoundState)
    (m : Fp2 × Fp2) (h : makeRound H k u eps s = some (m, t)) : (t.data ++ t.pads).all canon = true := by
  obtain ⟨x, _, _, _, hd, hp⟩ := makeRound_replays H k u eps s t m h
  simp only [hd, hp, shrink, List.all_append, zip_canon, Bool.and_self]

private theorem rounds_canon (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ)
    (s t : RoundState) (ms : List (Fp2 × Fp2)) (h : makeRounds H k u eps n s = some (ms, t))
    (hc : 0 < n ∨ (s.data ++ s.pads).all canon = true) : (t.data ++ t.pads).all canon = true := by
  induction n generalizing s t ms with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hc.resolve_left (by decide)
  | succ n ih =>
    simp only [makeRounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨m, t'⟩, hm, ⟨⟨ms', last⟩, ht, he⟩⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ih t' last ms' ht (.inr (round_canon _ _ _ _ _ _ _ hm))

/-- Executable `ProverFold.proveMaskedFold` outputs exact width, pad length, and canonical words
(credited to Astra, `J8IdealSwitch.fold_outputs`). -/
theorem jFold_outputs (H : HIn → Dig) (g : Shp) (coeff data pads mask : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (st : RoundState)
    (hr : 0 < g.rowVars) (h : proveMaskedFold H g coeff data pads mask start = some (p, st)) :
    st.data.length = g.width ∧ st.pads.length = g.pads ∧ (st.data ++ st.pads).all canon = true := by
  simp only [proveMaskedFold, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ⟨eps, target, tr⟩, _, ⟨ms, written⟩, hm, next, ht, gu, hg, he⟩ := h
  have es := (Prod.mk.inj (Option.some.inj he)).2
  subst st
  have hl : next.data.length = g.width ∧ next.pads.length = g.pads := by
    by_contra hn
    simp [guard, hn] at hg
  obtain ⟨_, hd, hp⟩ := replayFold_cut _ _ _ _ _ ht
  exact ⟨hl.1, hl.2, by rw [hd, hp]; exact rounds_canon _ _ _ _ _ _ _ _ hm (.inl hr)⟩

/-- Exact `.toK shdP_U` recovery of every ideal extension-field filler word placed after `xs`
by `switchPack` (credited to Astra, `J8IdealSwitch.word_at`). -/
theorem jIdealL1_switch_word_at {n : ℕ} (xs : List Fp2) (fill : Fin n → shdP_K) (i : Fin n) :
    ((xs ++ idealExtWords fill)[xs.length + i.val]?).map (fun x => x.toK shdP_U) = some (fill i) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [idealExtWords, ZK60.HonestClassify.toK_ofK]

/-- **Joint first-switch W2 packing succeeds after any successful `proveMaskedFold`** under
`jInstallIdealL1Draws`, placing all `15,823` ideal extension-field switch fillers `z.2.1.2.2.1.2`
(credited to Astra, `J8IdealSwitch.joint_after_fold`). -/
theorem jIdealL1_joint_switch_after_fold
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
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)
    let c := s.joint.switch.firstSwitch
    switchPack jJointSrcShp jJointW2Shp st s.joint.sourceU c =
      some ⟨carryVec st s.joint.sourceU ++ idealExtWords z.2.1.2.2.1.2, c.freshPads, c.freshU⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jJointSrcShp _ _ _ _ _ _ _ (by decide) h
  apply switch_ok (r := 33) (w := 16384) (Q := 120) (checks := 120) (code := 18) (k := 6) jJointSrcShp _
    _ _ (headLaterCoins tJ z.2.1.2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jJointSrcShp.maskWords + jJointSrcShp.pads
    rw [List.length_append, idealExtWords_len, idealExtWords_len]; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon, Bool.and_self]
  · rw [fill_joint]; decide

/-- **All 26 blocks' first-switch W2 packing succeeds after any successful `proveMaskedFold`**
under `jInstallIdealL1Draws`, placing all `32,203` ideal extension-field switch fillers
`(z.2.2 k).2.2.1.2` (credited to Astra, `J8IdealSwitch.block_after_fold`). -/
theorem jIdealL1_block_switch_after_fold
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
    let s := (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallIdealL1Draws d z)).middle k
    let c := s.tower.firstSwitch
    switchPack jBlockSrcShp jBlockW2Shp st s.firstU c =
      some ⟨carryVec st s.firstU ++ idealExtWords (z.2.2 k).2.2.1.2, c.freshPads, c.freshU⟩ := by
  obtain ⟨hd, hp, hc⟩ := jFold_outputs H jBlockSrcShp _ _ _ _ _ _ _ (by decide) h
  apply switch_ok (r := 33) (w := 32768) (Q := 138) (checks := 138) (code := 18) (k := 6) jBlockSrcShp _
    _ _ (headLaterCoins (tB k) (z.2.2 k).2.2.2) _ (by decide) _ (by decide) hd hp
  · change (idealExtWords _ ++ idealExtWords _).length = jBlockSrcShp.maskWords + jBlockSrcShp.pads
    rw [List.length_append, idealExtWords_len, idealExtWords_len]; decide
  · change ((st.data ++ st.pads) ++ (idealExtWords _ ++ idealExtWords _)).all canon = true
    simp only [List.all_append, hc, idealExtWords_canon, Bool.and_self]
  · rw [fill_block]; decide

/-! ## 5. Owned D103 Non-Vacuity Witness & Discriminating Negative Control -/

/-- Discriminating negative control: `packSource shieldA` rejects a truncated `SourceWords`
with empty `data` (`none`), proving `packSource` actively enforces the message-word length guard. -/
theorem jPackSource_rejects_empty_data :
    packSource shieldA ⟨[], [], []⟩ = none := by
  decide +kernel

private noncomputable def toyExtFill : Fin 2 → shdP_K :=
  fun i => algebraMap GF shdP_K (i.val + 19 : ℕ) + shdP_U * algebraMap GF shdP_K (i.val + 37 : ℕ)

/-- Concrete extension-field recovery + negative control witness: verifies exact `.toK shdP_U`
recovery on `idealExtWords toyExtFill`, distinctness of indices `0` and `1`, and `packSource`
rejection on empty data. -/
theorem jIdealL1_fixture :
    ((([Fp2.zero] ++ idealExtWords toyExtFill)[1]?).map (fun x => x.toK shdP_U) =
        some (toyExtFill ⟨0, by decide⟩)) ∧
      ((([Fp2.zero] ++ idealExtWords toyExtFill)[2]?).map (fun x => x.toK shdP_U) =
        some (toyExtFill ⟨1, by decide⟩)) ∧
      packSource shieldA ⟨[], [], []⟩ = none :=
  ⟨jIdealL1_switch_word_at [Fp2.zero] toyExtFill ⟨0, by decide⟩,
   jIdealL1_switch_word_at [Fp2.zero] toyExtFill ⟨1, by decide⟩,
   jPackSource_rejects_empty_data⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 2
  premises i := i.val = 0
  honestAccepts i :=
    ((([Fp2.zero] ++ idealExtWords toyExtFill)[1 + i.val]?).map (fun x => x.toK shdP_U) =
        some (toyExtFill i)) ∧
      packSource shieldA ⟨[], [], []⟩ = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, ⟨jIdealL1_fixture.1, jIdealL1_fixture.2.2⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
