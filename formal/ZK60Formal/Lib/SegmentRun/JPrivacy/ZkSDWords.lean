/-
Route (b1), piece [D], the run's source words at every coin tuple, in the census's terms (the second tower-side fact
the assembler's `hdecomp_some` consumes).

Block `k` (premise `BlkSelOk (blkSelOf ..)`, which `ZkSDBSel.blkSelOf_ok` gives on `jAccepts`):

* `pack_data`, `dataC_self` (canonical words of the layout's length are their own `dataC`), `idxOf_range`,
  `pairsOfA_range` / `pairsOfH_range` (at ordinals `range`, the census pair of site `i` is at position `i`),
  `unused_eqA` / `unused_eqH`, **`words_ofA`** / **`words_ofH`** (generic: words with the run's shape are `wordsA` /
  `wordsH` of their own data);
* the run's sample fields (single-sided `rfl` through `fromAdmissible` and the deployed installer): `dss_a_pairs`,
  `dss_a_unused`, `dss_h_pairs`, `dss_h_unused` (the compact pairs and filler are the Level-1 block coins
  `(cs.1.1.2.2 k).2.1` / `(cs.1.1.2.2 k).1`), `dss_a_facts`, `dss_h_facts` (data length and canonicity, from
  `CompleteNativeCoinsBridge.jComplete_block_packs`);
* **`blk_wordsA`**, **`blk_wordsH`**: `((dSampleStatic .. (admOf y) cs).middle k).a = wordsA (blkSelOf cfg hx0 v k)
  (dAOf .. k verdict y) (cs.1.1.2.2 k).2.1 (cs.1.1.2.2 k).1.1` and the `H` twin at every draws `bga` with
  `dHOf .. k bga verdict y` and `(cs.1.1.2.2 k).1.2`; so the census's `build y m fB` at `m := (cs.1.1.2.2 k).2.1`,
  `fB := (cs.1.1.2.2 k).1` is `buildU` of the run's two packed sources (`blk_build`).

Joint:

* **`dss_prepared`**: `(dSampleStatic .. (admOf y) cs).prepared = ZkSDJCen.prepOf (jointMsgOf .. verdict y) ..
  (cs.1.1.2.1.2.1)`; **`dss_unusedJoint`**: the joint filler is `Fp.ofGF ∘ cs.1.1.2.1.1`;
* **`dss_sourcePlane`**: every site's source plane of the run is `planeOf (jointMsgOf .. verdict y) i`;
* **`step_site_at`**: an accepted selected owned slot step of the run (on the run's prepared source) is at its site
  index (`stage.site lane = some cur.pairs.next`) and checked `tabOf lane df` with the answer-read point and
  extension challenges on `planeOf (jointMsgOf .. verdict y) cur.pairs.next` (`ZkSDSelAt.step_site`); with
  `ZkSDSelAt.selOf_at` the selection at site `i` is `selOf cfg hx0 v i` at every admissible input.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a canonical one-word list of the layout's length is its own `dataC`;
failure control: a non-canonical word is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBOrd
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDMsg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDWords

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield ZK60.J
open ZK60.Circuit (GF)
open ZK60.HonestClassify (SlotData)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords packSource packedWords shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (sourcePlane checkSelected)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstallCompleteDraws jComplete_block_packs)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView (blkTowerSites)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jBlkAFiller jBlkHFiller)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (tabOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite (dataC canonW pairsOf pairsOf_length ords)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk mAt wordsA wordsH wordsA_eq wordsH_eq fillA fillH
  buildU blkCensusOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (blkSelOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf dAOf dHOf blkBgaAt hBal_at)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg (jointMsgOf msgOf_length sample_message)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (prepOf jPairsOf planeOf)

/-! ## 1. Generic: words with the run's shape -/

/-- An accepted packing's data have the layout's length and are canonical. -/
theorem pack_data {g : SourceLayout} {w : SourceWords} {p : List Fp} (h : packSource g w = some p) :
    w.data.length = g.messageWords ∧ ∀ x ∈ w.data, x.v < P64 := by
  unfold packSource at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff,
    Option.some.injEq] at h
  obtain ⟨-, ⟨-, -, -, -, -, hd, -, -⟩, -, ⟨-, hc⟩, rfl⟩ := h
  refine ⟨hd, fun x hx => ?_⟩
  have := List.all_eq_true.mp hc x (by unfold packedWords; simp [hx])
  simpa using this

/-- **Canonical words of the layout's length are their own canonical data words.** -/
theorem dataC_self (g : SourceLayout) (l : List Fp) (hl : l.length = g.messageWords) (hc : ∀ x ∈ l, x.v < P64) :
    dataC g l = l := by
  apply List.ext_getElem
  · rw [ZkSDBCen.dataC_length, hl]
  · intro i h1 h2
    simp only [dataC, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    unfold canonW
    exact Fp.ofGF_toGF _ (StageSampleJ.fpCanon_of_lt _ (hc _ (List.getElem_mem h2)))

theorem idxOf_range {n j : ℕ} (hj : j < n) : (List.range n).idxOf j = j := by
  have h := List.nodup_range.idxOf_getElem j (by rw [List.length_range]; exact hj)
  rwa [List.getElem_range] at h

theorem blkSites155 : blkTowerSites = 155 := rfl

/-- At ordinals `range 111`, the census's `A` pair at position `o` is site `o`'s. -/
theorem pairsOfA_range (m : Fin blkTowerSites → GF × GF) :
    pairsOf shieldA (List.range 111) (mAt m) = List.ofFn fun o : Fin 111 => pairToFp2 (m (Fin.castAdd 44 o)) := by
  apply List.ext_getElem
  · rw [pairsOf_length, List.length_ofFn]
    rfl
  · intro j h1 h2
    rw [List.length_ofFn] at h2
    simp only [pairsOf, List.getElem_ofFn]
    rw [idxOf_range h2]
    unfold mAt
    rw [dif_pos (by rw [blkSites155]; omega)]
    rfl

/-- At ordinals `range 44`, the census's `H` pair at position `o` is site `111 + o`'s. -/
theorem pairsOfH_range (m : Fin blkTowerSites → GF × GF) :
    pairsOf shieldH (List.range 44) (fun j => mAt m (111 + j)) =
      List.ofFn fun o : Fin 44 => pairToFp2 (m (Fin.natAdd 111 o)) := by
  apply List.ext_getElem
  · rw [pairsOf_length, List.length_ofFn]
    rfl
  · intro j h1 h2
    rw [List.length_ofFn] at h2
    simp only [pairsOf, List.getElem_ofFn]
    rw [idxOf_range h2]
    unfold mAt
    rw [dif_pos (by rw [blkSites155]; omega)]
    rfl

theorem unused_eqA (f : Fin jBlkAFiller → GF) :
    List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldA.capacity - shieldA.used) => f (Fin.cast fillA.symm i)) =
      List.ofFn fun i : Fin jBlkAFiller => Fp.ofGF (f i) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, fillA]
  · intro j h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]

theorem unused_eqH (f : Fin jBlkHFiller → GF) :
    List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldH.capacity - shieldH.used) => f (Fin.cast fillH.symm i)) =
      List.ofFn fun i : Fin jBlkHFiller => Fp.ofGF (f i) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, fillH]
  · intro j h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]

/-- **`A` words of the run's shape are `wordsA` of their own data** at ordinals `range 111`. -/
theorem words_ofA (S : BlkSel) (hS : ords shieldA S.ac = List.range 111) (w : SourceWords)
    (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkAFiller → GF)
    (hl : w.data.length = shieldA.messageWords) (hc : ∀ x ∈ w.data, x.v < P64)
    (hp : w.pairs = List.ofFn fun o : Fin 111 => pairToFp2 (m (Fin.castAdd 44 o)))
    (hu : w.unused = List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldA.capacity - shieldA.used) => f (Fin.cast fillA.symm i))) :
    w = wordsA S w.data m f := by
  rw [wordsA_eq, hS, pairsOfA_range, dataC_self shieldA w.data hl hc, ← unused_eqA f, ← hp, ← hu]

/-- **`H` words of the run's shape are `wordsH` of their own data** at ordinals `range 44`. -/
theorem words_ofH (S : BlkSel) (hS : ords shieldH S.hc = List.range 44) (w : SourceWords)
    (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkHFiller → GF)
    (hl : w.data.length = shieldH.messageWords) (hc : ∀ x ∈ w.data, x.v < P64)
    (hp : w.pairs = List.ofFn fun o : Fin 44 => pairToFp2 (m (Fin.natAdd 111 o)))
    (hu : w.unused = List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldH.capacity - shieldH.used) => f (Fin.cast fillH.symm i))) :
    w = wordsH S w.data m f := by
  rw [wordsH_eq, hS, pairsOfH_range, dataC_self shieldH w.data hl hc, ← unused_eqH f, ← hp, ← hu]

/-! ## 2. The run's sample fields -/

theorem prep_ext {a b : PreparedPairSource} (hm : a.message = b.message) (hp : a.pairs = b.pairs) : a = b := by
  obtain ⟨m0, p0, h0, h1⟩ := a
  obtain ⟨m1, p1, h2, h3⟩ := b
  dsimp only at hm hp
  subst hm hp
  rfl

section Fields

variable (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
  (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid) (tok : shieldS0.Tok → ℕ)
  (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws) (k : Fin blocks)

theorem fromAdm_a_pairs :
    ((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).a.pairs = List.ofFn (d.compact k).aPairs := rfl
theorem fromAdm_a_unused :
    ((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).a.unused = List.ofFn (d.compact k).aUnused := by
  rw [ZkSDBRaw.fromAdm_middle]
  dsimp only [NativeWiring.blockOfWitness]
theorem fromAdm_h_pairs (bga : Fp2 × Fp2 × Fp2) :
    (((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).h bga).pairs = List.ofFn (d.compact k).hPairs :=
  rfl
theorem fromAdm_h_unused (bga : Fp2 × Fp2 × Fp2) :
    (((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).h bga).unused =
      List.ofFn (d.compact k).hUnused := by
  rw [ZkSDBRaw.fromAdm_middle]
  dsimp only [NativeWiring.blockOfWitness]
theorem fromAdm_jpairs :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).prepared.pairs =
      List.ofFn fun i => ((d.pairs i).c0, (d.pairs i).c1) := rfl
theorem fromAdm_unusedJoint :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).unusedJoint = d.jointUnused := rfl

end Fields

section Inst

variable (d : ShieldSample.Draws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ tJ rB tB)
  (k : Fin blocks)

theorem instS_aPairs :
    ((jInstallFullSaltedDrawsS d cs).compact k).aPairs = fun o => pairToFp2 ((cs.1.1.2.2 k).2.1 (Fin.castAdd 44 o)) :=
  rfl
theorem instS_aUnused :
    ((jInstallFullSaltedDrawsS d cs).compact k).aUnused =
      Fp.ofGF ∘ fun i => (cs.1.1.2.2 k).1.1 (Fin.cast fillA.symm i) := rfl
theorem instS_hPairs :
    ((jInstallFullSaltedDrawsS d cs).compact k).hPairs = fun o => pairToFp2 ((cs.1.1.2.2 k).2.1 (Fin.natAdd 111 o)) :=
  rfl
theorem instS_hUnused :
    ((jInstallFullSaltedDrawsS d cs).compact k).hUnused =
      Fp.ofGF ∘ fun i => (cs.1.1.2.2 k).1.2 (Fin.cast fillH.symm i) := rfl
theorem instS_jpairs : (jInstallFullSaltedDrawsS d cs).pairs = fun i => pairToFp2 (cs.1.1.2.1.2.1 i) := rfl
theorem instS_jointUnused : (jInstallFullSaltedDrawsS d cs).jointUnused = Fp.ofGF ∘ cs.1.1.2.1.1 := rfl

theorem instC_dataEq : ZkSDBRaw.BlkDataEq (jInstallFullSaltedDrawsS d cs)
    (jInstallCompleteDraws (jInstallTowerSalts d cs.2) cs.1) k :=
  ⟨(ZkSDBRaw.instS_block_aMask d cs k).trans rfl, (ZkSDBRaw.instS_block_aProx d cs k).trans rfl,
    (ZkSDBRaw.instS_block_hMask d cs k).trans rfl, (ZkSDBRaw.instS_block_hProx d cs k).trans rfl,
    (ZkSDBRaw.instS_block_hURaw d cs k).trans rfl⟩

end Inst

section Dss

variable {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)

theorem dss_a_pairs : ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).a.pairs =
    List.ofFn fun o : Fin 111 => pairToFp2 ((cs.1.1.2.2 k).2.1 (Fin.castAdd 44 o)) := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_a_pairs, instS_aPairs]

theorem dss_a_unused : ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).a.unused =
    List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldA.capacity - shieldA.used) => (cs.1.1.2.2 k).1.1 (Fin.cast fillA.symm i)) := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_a_unused, instS_aUnused]

theorem dss_h_pairs (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).h bga).pairs =
      List.ofFn fun o : Fin 44 => pairToFp2 ((cs.1.1.2.2 k).2.1 (Fin.natAdd 111 o)) := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_h_pairs, instS_hPairs]

theorem dss_h_unused (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).h bga).unused =
      List.ofFn (Fp.ofGF ∘ fun i : Fin (shieldH.capacity - shieldH.used) =>
        (cs.1.1.2.2 k).1.2 (Fin.cast fillH.symm i)) := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_h_unused, instS_hUnused]

theorem dss_a_facts :
    ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).a.data.length = shieldA.messageWords ∧
      ∀ w ∈ ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).a.data, w.v < P64 := by
  unfold dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_a_data _ _ _ _ _ _ _ (instC_dataEq dBase cs k)]
  have hp := jComplete_block_packs (dInstStatic cfg (verdictOf x)) (cfg.hStmt₀.symm ▸ hR)
    (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x.1
    (cfg.hStmt₀.symm ▸ B1RunProg.hvOf x) (jInstallTowerSalts dBase cs.2) cs.1 k (Fp2.zero, Fp2.zero, Fp2.zero)
  exact pack_data hp.1

theorem dss_h_facts (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).h bga).data.length = shieldH.messageWords ∧
      ∀ w ∈ (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).h bga).data, w.v < P64 := by
  unfold dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_h_data _ _ _ _ _ _ _ (instC_dataEq dBase cs k)]
  have hp := jComplete_block_packs (dInstStatic cfg (verdictOf x)) (cfg.hStmt₀.symm ▸ hR)
    (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x.1
    (cfg.hStmt₀.symm ▸ B1RunProg.hvOf x) (jInstallTowerSalts dBase cs.2) cs.1 k bga
  exact pack_data hp.2

theorem dss_jpairs : (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).prepared.pairs =
    jPairsOf cs.1.1.2.1.2.1 := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_jpairs, instS_jpairs]
  rfl

/-- **The run's joint filler** is the Level-1 joint filler coins. -/
theorem dss_unusedJoint : (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).unusedJoint =
    Fp.ofGF ∘ cs.1.1.2.1.1 := by
  unfold dSampleStatic
  dsimp only
  rw [fromAdm_unusedJoint, instS_jointUnused]

end Dss

/-! ## 3. The run's words at the deployed run -/

section Run

variable {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig) (k : Fin blocks)
  (verdict : ℕ) (y : AdmissibleFor R verdict)
  {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung}
  {tB' : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ' tJ' rB' tB')

/-- **The run's block `A` source is the census's `wordsA`** of the answer-read selection, the input's data and the
Level-1 block coins (pairs `(cs.1.1.2.2 k).2.1`, filler `(cs.1.1.2.2 k).1.1`). -/
theorem blk_wordsA (hS : BlkSelOk (blkSelOf cfg hx0 v k)) :
    ((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).a =
      wordsA (blkSelOf cfg hx0 v k) (dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict y)
        (cs.1.1.2.2 k).2.1 (cs.1.1.2.2 k).1.1 := by
  rw [← ZkSDBRaw.raw_a R hR hWeights hIn hOut cfg dBase rJ tJ rB tB verdict y cs k]
  obtain ⟨hl, hc⟩ := dss_a_facts R hR hWeights hIn hOut cfg dBase (admOf y) cs k
  exact words_ofA _ (ZkSDBOrd.blkSelOf_ords hR cfg hx0 v k hS).1 _ _ _ hl hc
    (dss_a_pairs R hR hWeights hIn hOut cfg dBase (admOf y) cs k)
    (dss_a_unused R hR hWeights hIn hOut cfg dBase (admOf y) cs k)

/-- **The run's block `H` source at draws `bga` is the census's `wordsH`** (filler `(cs.1.1.2.2 k).1.2`). -/
theorem blk_wordsH (hS : BlkSelOk (blkSelOf cfg hx0 v k)) (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).h bga) =
      wordsH (blkSelOf cfg hx0 v k) (dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k bga verdict y)
        (cs.1.1.2.2 k).2.1 (cs.1.1.2.2 k).1.2 := by
  rw [← ZkSDBRaw.raw_h R hR hWeights hIn hOut cfg dBase rJ tJ rB tB verdict y cs k bga]
  obtain ⟨hl, hc⟩ := dss_h_facts R hR hWeights hIn hOut cfg dBase (admOf y) cs k bga
  exact words_ofH _ (ZkSDBOrd.blkSelOf_ords hR cfg hx0 v k hS).2 _ _ _ hl hc
    (dss_h_pairs R hR hWeights hIn hOut cfg dBase (admOf y) cs k bga)
    (dss_h_unused R hR hWeights hIn hOut cfg dBase (admOf y) cs k bga)

/-- **The census's base data at the run's coins is the union of the run's two sources** (block `k`, `H` at draws
`bga`). -/
theorem blk_build (hS : BlkSelOk (blkSelOf cfg hx0 v k)) (bga : Fp2 × Fp2 × Fp2) :
    buildU (wordsA (blkSelOf cfg hx0 v k) (dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict y)
        (cs.1.1.2.2 k).2.1 (cs.1.1.2.2 k).1.1)
      (wordsH (blkSelOf cfg hx0 v k) (dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k bga verdict y)
        (cs.1.1.2.2 k).2.1 (cs.1.1.2.2 k).1.2) =
      buildU ((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).a
        (((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).h bga) := by
  rw [blk_wordsA R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 v k verdict y cs hS,
    blk_wordsH R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 v k verdict y cs hS bga]

theorem prepOf_message (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF) :
    (prepOf msg hmsg m).message = msg := rfl

theorem prepOf_pairs (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF) :
    (prepOf msg hmsg m).pairs = jPairsOf m := rfl

/-- The run's joint message is the input's (`ZkSDMsg.sample_message` at `admOf y`). -/
theorem dss_message : (dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).prepared.message =
    jointMsgOf R hR hWeights hIn verdict y :=
  sample_message R hR hWeights hIn hOut cfg dBase (admOf y) cs verdict y.2

/-- **The run's prepared joint source** is the census's `prepOf` of the input's message and the Level-1 joint pair
coins `cs.1.1.2.1.2.1`. -/
theorem dss_prepared : (dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).prepared =
    prepOf (jointMsgOf R hR hWeights hIn verdict y) (msgOf_length R hR hWeights hIn verdict y) cs.1.1.2.1.2.1 :=
  prep_ext ((dss_message R hR hWeights hIn hOut cfg dBase verdict y cs).trans (prepOf_message _ _ _).symm)
    ((dss_jpairs R hR hWeights hIn hOut cfg dBase (admOf y) cs).trans (prepOf_pairs _ _ _).symm)

/-- **Every site's source plane of the run** is the input message's plane. -/
theorem dss_sourcePlane (i : ℕ) :
    sourcePlane (dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).prepared i =
      planeOf (jointMsgOf R hR hWeights hIn verdict y) i := by
  rw [dss_prepared R hR hWeights hIn hOut cfg dBase verdict y cs]
  exact ZkSDJCen.sourcePlane_prepOf _ _ _ _

end Run

/-! ## 4. A selected step of the run reads the input message's plane at its site -/

/-- **An accepted selected owned slot step of the run** (on the run's prepared source) is at its site index and
checked `tabOf lane df` with the answer-read point and extension challenges on the input message's plane at that
site. -/
theorem step_site_at {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws) (verdict : ℕ) (y : AdmissibleFor R verdict)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung}
    {tB' : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ' tJ' rB' tB')
    {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ)
    (active : Bool) (cur : SlotCursor) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor}
    (lane : Lane) (hsel : sel s = some lane)
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D
      (dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).prepared stage beta gamma alpha s active
        cur).res H u b).1 = some p) :
    stage.site lane = some cur.pairs.next ∧
      ∃ df r check pair, (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs) (slotDr P u b s) = .ok df ∧
        checkSelected (atLog P (elog s)) (planeOf (jointMsgOf R hR hWeights hIn verdict y) cur.pairs.next) pair lane s
          (histOf beta gamma alpha cur.recs) r = .ok check ∧
        check.table = tabOf lane df ∧ r.2.1.rho = selRhoAt (atLog P (elog s)) u b s ∧
        r.2.1.es = selEsAt (atLog P (elog s)) u b s := by
  obtain ⟨hs, df, r, check, pair, hdf, hchk, htab, hrho, hes⟩ :=
    ZkSDSelAt.step_site hL20 P elog sel D _ stage beta gamma alpha s active cur H u b lane hsel h
  rw [dss_sourcePlane R hR hWeights hIn hOut cfg dBase verdict y cs] at hchk
  exact ⟨hs, df, r, check, pair, hdf, hchk, htab, hrho, hes⟩

/-! ## 5. Non-vacuity -/

/-- A one-word layout (one data row of width `1`). -/
def nvG : SourceLayout := ⟨0, 1, 1, 0⟩

/-- A non-canonical word (`2^64 - 1`). -/
def nvBad : Fp := ⟨0xFFFFFFFFFFFFFFFF⟩

theorem dataC_canon (g : SourceLayout) (l : List Fp) : ∀ x ∈ dataC g l, x.v < P64 := by
  intro x hx
  unfold dataC at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ZkSDBSite.ofGF_lt _

theorem nvG_words : nvG.messageWords = 1 := by
  simp [nvG, SourceLayout.messageWords, SourceLayout.legacyWidth]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Fp
  premises l := l.length = nvG.messageWords ∧ ∀ x ∈ l, x.v < P64
  honestAccepts l := dataC nvG l = l

theorem nv_canon : ∀ x ∈ [Fp.ofGF 0], x.v < P64 := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ZkSDBSite.ofGF_lt 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Fp.ofGF 0], ⟨by rw [nvG_words]; rfl, nv_canon⟩,
    dataC_self nvG [Fp.ofGF 0] (by rw [nvG_words]; rfl) nv_canon⟩

/-- **Failure control**: a non-canonical word is not its own canonical data word. -/
theorem nonVacuity_discriminates : dataC nvG [nvBad] ≠ [nvBad] := by
  intro h
  have h1 := dataC_canon nvG [nvBad] nvBad (by rw [h]; exact List.mem_singleton_self _)
  exact absurd h1 (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDWords
