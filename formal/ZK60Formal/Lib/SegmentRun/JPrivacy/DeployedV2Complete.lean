/-
Release safety and honest opening of the deployed Profile J v2 protocol `jDeployedShieldProtocolS` (D109).

`jDeployedS_prove_ok_verifies` is the v2 twin of `WireVerifyHEndpointBridge.jDeployed_prove_ok_verifies`: when the v2
prover publishes `(some stmt, .ok fs)`, the protocol's verifier accepts `fs`, the statement carries the model's verdict,
`fs` has the 28 segments, the input commitment opens to the input (salted plane, `PlaneCommit.OpensS`) and the output
commitment opens. The ingredients are twins of the v1 lemmas:
* `verifiedPublicViewR_accepts`, `shieldReceiptRC_accepts`, `receiptFromAdmissibleRC_accepts`: the v2 prover publishes
  only frames its own verifier `verifyReceiptR` accepted;
* `verifyReceiptR_segments`: accepted frames are 28 segments (`accept_trace`);
* `verifyReceiptR_first_irrel`, `verifyReceiptR_shieldPublicR_withH`: the verifier does not read the instance's own
  oracle field;
* `map_uniform_ofK_c0`: the installed source-pad word (the base coordinate of a uniform `shdP_K` coin) is a uniform
  base-field word, as the Rust draws it;
* `climbS_eq`, `honestInS_opens`: the salted leaf changes only the leaf query, so the honest salted root opens along
  the honest paths of the unchanged node encoding.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Complete

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (withEntry entryAt)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open private publish stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

/-! ## 1. Release safety at a leaf rule -/

section Release

variable (lr : LeafRule) {PublicBlock : Type}

theorem verifiedPublicViewR_accepts {Owner : Type} (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (tr : Trace Owner (List UInt8)) (frames : List (List UInt8))
    (h : verifiedPublicViewR lr H V tr = .ok frames) :
    tr.publicView = .ok frames ∧ verifyReceiptR lr H V frames = some () := by
  unfold verifiedPublicViewR publish at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨f, ht, h⟩ := h
  cases hv : verifyReceiptR lr H V f with
  | none => simp [hv] at h
  | some u => cases u; simp [hv] at h; subst f; exact ⟨ht, hv⟩

theorem verifyReceiptR_segments (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8))
    (h : verifyReceiptR lr H V frames = some ()) : frames.length = segments := by
  exact (accept_trace V.entry (runStepsR lr H V) (ZK60.J.Run.jBlockSteps H V.blocksAt) (stageSteps H V)
    (wireBlockTowerR lr H V) (wireJointTowerR lr H V) blocks frames h).elim fun checked => checked.hsegs

theorem shieldReceiptRC_accepts {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeWiring.NativeSample)
    (frames : List JRunInterface.Frame) (h : shieldReceiptRC lr P R L s = .ok frames) :
    verifyReceiptR lr P.H (shieldPublicR lr P R) frames = some () := by
  unfold shieldReceiptRC at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact (verifiedPublicViewR_accepts lr P.H _ _ frames h).2

theorem receiptFromAdmissibleRC_accepts {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (frames : List JRunInterface.Frame)
    (h : receiptFromAdmissibleRC lr P R L hR hWeights hIn hOut tok hv d = .ok frames) :
    verifyReceiptR lr P.H (shieldPublicR lr P R) frames = some () ∧ frames.length = segments := by
  have hv' := shieldReceiptRC_accepts lr P R L _ frames h
  exact ⟨hv', verifyReceiptR_segments lr P.H _ frames hv'⟩

/-- The v2 verifier does not read the blocks' first-rung readers (twin of
`WireVerifyHEndpointBridge.verifyReceipt_blocksAt_first_irrel`). -/
theorem verifyReceiptR_first_irrel (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (φ₁ φ₂ : ℕ → ZK60.B6b.TowerExec.BlockSrc → ZK60.B6b.TowerExec.FirstBlock ZK60.B6b.TowerExec.FirstRungP)
    (frames : List (List UInt8)) :
    verifyReceiptR lr H { V with blocksAt := fun k => { V.blocksAt k with first := φ₁ k } } frames =
      verifyReceiptR lr H { V with blocksAt := fun k => { V.blocksAt k with first := φ₂ k } } frames := by
  unfold verifyReceiptR
  have hAcc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂},
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → e₁ = e₂ → f₁ = f₂ →
      @ZK60.J.accept (WireVerify.Layout PublicBlock) a₁ b₁ c₁ d₁ e₁ f₁ blocks frames =
        @ZK60.J.accept (WireVerify.Layout PublicBlock) a₂ b₂ c₂ d₂ e₂ f₂ blocks frames := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    rfl
  apply hAcc <;> rfl

/-- The v2 verifier does not read the instance's own oracle field (twin of
`WireVerifyHEndpointBridge.verifyReceipt_shieldPublic_withH`). -/
theorem verifyReceiptR_shieldPublicR_withH (H H₀ : HIn → Dig)
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (e : Entry (WireVerify.Layout PublicBlock)) (frames : List (List UInt8)) :
    verifyReceiptR lr H (shieldPublicR lr { P with H := H } { R with entry := e }) frames =
      verifyReceiptR lr H (withEntry (shieldPublicR lr { P with H := H₀ } R) e) frames :=
  let G := TowerBackend.blockFirstGeometry P.blockKey 21
  verifyReceiptR_first_irrel lr H (withEntry (shieldPublicR lr { P with H := H₀ } R) e)
    (fun _ src => firstBlockR lr H P.towerTags G P.blockKey 21 true src (firstDecodeR lr H P.towerTags G))
    (fun _ src => firstBlockR lr H₀ P.towerTags G P.blockKey 21 true src (firstDecodeR lr H₀ P.towerTags G))
    frames

end Release

/-! ## 2. The honest salted plane root opens -/

section Plane

/-- The salted and the unsalted encodings share their node query, so their climbs agree. -/
theorem climbS_eq (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 8 * rows ≤ L) (hrS : 32 + 8 * rows ≤ L)
    (G : QB L → Dig) : ∀ (path : List Dig) (j : ℕ) (cur : Dig),
      (saltedMerkleEncB tag L rows h64 hrS).climb G j cur path = (merkleEncB tag L rows h64 hr).climb G j cur path
  | [], _, _ => rfl
  | sib :: rest, j, cur => by
    rw [SaltedMerkleEnc.climb, ZK60.Sound.MerkleEnc.climb]
    have hq : (saltedMerkleEncB tag L rows h64 hrS).stepQ j cur sib = (merkleEncB tag L rows h64 hr).stepQ j cur sib := by
      unfold SaltedMerkleEnc.stepQ ZK60.Sound.MerkleEnc.stepQ
      rfl
    rw [hq]
    exact climbS_eq tag L rows h64 hr hrS G rest (j / 2) _

/-- **The honest salted input commitment opens to the input** (twin of `ProtocolClassify.honestIn_opens`). -/
theorem honestInS_opens {V' St' Salt Coins : Type} (C : PlaneCommit V' St' Salt) (hon : HonestIn Coins C)
    (L : ℕ) (h64 : 64 ≤ L) (hr : 8 * C.R ≤ L) (hrS : 32 + 8 * C.R ≤ L) (G : QB L → Dig) (s : St') (v : V') (c : Coins)
    (hok : C.ok v) (hN : C.N ≤ 2 ^ C.depth) (hroot : C.root s = honestRootS C L h64 hr hrS G v (hon.base c)) :
    ∃ r, PlaneCommit.OpensS C L h64 hrS G s v r := by
  let lv := planeLeavesS C L h64 hrS G v (hon.base c)
  let ps : Fin C.N → List Dig := fun j => Complete.treePath (merkleEncB C.tag L C.R h64 hr) G C.depth lv j
  have hleaves : planeLeavesS C L h64 hrS G v (hon.withPaths (hon.base c) ps) = lv := by
    funext i
    unfold lv planeLeavesS
    split_ifs with hi
    · rw [hon.column_wp, hon.salt_wp]
    · rfl
  refine ⟨hon.withPaths (hon.base c) ps, hok, fun j => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hon.path_wp]
    exact Complete.treePath_length _ G C.depth lv j
  · rw [hon.path_wp, climbS_eq C.tag L C.R h64 hr hrS G, hroot]
    have hlj : lv j.val = (saltedMerkleEncB C.tag L C.R h64 hrS).leafDigest G
        (C.salt (hon.withPaths (hon.base c) ps) j) (C.column v (hon.withPaths (hon.base c) ps) j) := by
      rw [hon.column_wp, hon.salt_wp]
      simp only [lv, planeLeavesS, j.isLt, dite_true]
    rw [← hlj]
    exact Complete.climb_treePath _ G C.depth lv j.val (lt_of_lt_of_le j.isLt hN)

end Plane

/-! ## 3. The v2 prover's published receipts verify -/

section Props

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The v2 statement of a published receipt.** -/
noncomputable abbrev stmtS (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ) :
    ClsStmt Hdr :=
  ⟨cfg.hdr, honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hr cfg.P₀.stageTag hL20)
    (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩

/-- **Twin of `jDeployed_prove_ok_verifies` at v2**: a published v2 receipt verifies, the statement carries the
model's verdict, the receipt has the 28 segments, and both commitments open. -/
theorem jDeployedS_prove_ok_verifies (hRValid : R.Valid) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ) (hv : classifySpecP R tok = some v) (fs : JFrames)
    (hrc : (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs =
      (some (stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v), .ok fs)) :
    let P := jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    let stmt := stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v
    P.verify G () (some stmt) (.ok fs) = true
      ∧ P.ypub (some stmt) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok)
      ∧ fs.length = segments
      ∧ (∃ r, P.opensIn G (some stmt) tok r)
      ∧ (∃ r, P.opensOut G (some stmt) () r) := by
  let stmt := stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v
  have hacc : verifyReceiptR lrV2 (liftH G)
      (shieldPublicR lrV2 (cfg.instAt (liftH G) stmt) (cfg.runDataAt (liftH G) stmt)) fs = some ()
      ∧ fs.length = segments := by
    have h2 := congrArg Prod.snd hrc
    dsimp only [jDeployedShieldProtocolS] at h2
    split at h2
    · rename_i hnone
      rw [hv] at hnone
      cases hnone
    · rename_i v' hv'
      have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
      subst hvv
      dsimp only at h2
      exact receiptFromAdmissibleRC_accepts lrV2 _ _ _ _ _ _ _ _ _ _ fs h2
  have hver : (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt stmt)
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) fs).isSome = true := by
    have e := verifyReceiptR_shieldPublicR_withH lrV2 (liftH G) cfg.P₀.H
      { cfg.P₀ with verdict := stmt.verdict, tokenRoot := stmt.inRoot } cfg.R₀
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt (liftH G)) fs
    change (verifyReceiptR lrV2 (liftH G) (withEntry (cfg.pubAt stmt)
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt (liftH G))) fs).isSome = true
    have e2 : verifyReceiptR lrV2 (liftH G) (withEntry (cfg.pubAt stmt)
        (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt (liftH G))) fs = some () :=
      e.symm.trans hacc.1
    rw [e2]
    rfl
  have hypub : stmt.verdict = (classifyModelP R).publicPart ((classifyModelP R).forward () tok) := by
    change v = (classifySpecP R tok).getD 0
    rw [hv]
    rfl
  have hlt : ∀ t, tok t < gP := (RunShape.classifySpecP_lt R hRValid hv).1
  have hopIn : ∃ r, PlaneCommit.OpensS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
      (shdP_hrS cfg.P₀.stageTag hL20) G stmt tok r := by
    let hon := shdP_honestIn (Hdr := Hdr) (Coins := JFullSaltedCoins rJ tJ rB tB) cfg.P₀.stageTag
      (fun c => jTeCoinsToEpx c.1.1.1.1)
    exact honestInS_opens (shdP_cin Hdr cfg.P₀.stageTag) hon Lq (le64_of_le20S hL20)
      (shdP_hr cfg.P₀.stageTag hL20) (shdP_hrS cfg.P₀.stageTag hL20) G stmt tok cs
      hlt (show 2 ^ 11 ≤ 2 ^ 11 from le_rfl) rfl
  exact ⟨hver, hypub, hacc.2, hopIn, ⟨jTeCoinsToEpx cs.1.1.1.1, trivial⟩⟩

end Props

/-! ## 4. The installed source-pad words are uniform base-field words -/

/-- **The base coordinate of a uniform `shdP_K` coin is a uniform base-field word**: the law of `(ofK z).c0` under the
uniform `z` is the law of `Fp.ofGF` of a uniform `GF` element, the law of the Rust `Coins::base` draw. This is the
coordinate `jInstallSourcePads` installs. -/
theorem map_uniform_ofK_c0 :
    (PMF.uniformOfFintype shdP_K).map (fun z => (ZK60.HonestClassify.ofK shdP_U shdP_hbij z).c0)
      = (PMF.uniformOfFintype GF).map Fp.ofGF := by
  let e := Equiv.ofBijective _ shdP_hbij
  have hs : ∀ z, Function.surjInv shdP_hbij.2 z = e.symm z := fun z =>
    e.injective (by rw [Equiv.apply_symm_apply]; exact Function.surjInv_eq shdP_hbij.2 z)
  have hf : (fun z => (ZK60.HonestClassify.ofK shdP_U shdP_hbij z).c0) = Fp.ofGF ∘ Prod.fst ∘ e.symm := by
    funext z
    simp only [ZK60.HonestClassify.ofK, Function.comp_apply, hs]
  rw [hf, ← PMF.map_comp, ← PMF.map_comp, ZK60.Hiding.map_uniform_equiv, ZK60.Hiding.map_fst_uniform]

/-! ## 5. Non-vacuity -/

/-- **Fixture.** On the empty path the salted and unsalted climbs are the starting digest. -/
theorem climbS_nil_fixture (G : QB 64 → Dig) (d : Dig) :
    (saltedMerkleEncB MTag.legacy 64 0 le_rfl (by norm_num)).climb G 0 d [] = d := rfl

/-- An all-one digest. -/
def ncOneDigS : Dig := ⟨List.replicate 32 1, by simp⟩

/-- **Failure fixture.** On a one-sibling path the climb asks the node hash: under the all-zero oracle it ends at the
zero digest, not at the start. -/
theorem climbS_one_fixture :
    (saltedMerkleEncB MTag.legacy 64 0 le_rfl (by norm_num)).climb (fun _ => zeroDig) 0 ncOneDigS [ncOneDigS] ≠ ncOneDigS := by
  show zeroDig ≠ ncOneDigS
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Dig
  premises path := path = []
  honestAccepts path := (∀ (G : QB 64 → Dig) (d : Dig),
    (saltedMerkleEncB MTag.legacy 64 0 le_rfl (by norm_num)).climb G 0 d path = d) ∧
    (saltedMerkleEncB MTag.legacy 64 0 le_rfl (by norm_num)).climb (fun _ => zeroDig) 0 ncOneDigS [ncOneDigS] ≠ ncOneDigS

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨[], rfl, climbS_nil_fixture, climbS_one_fixture⟩

end ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Complete
