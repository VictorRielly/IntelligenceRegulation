/-
Profile J (`w16b6j-dev-v1`) knowledge soundness, the extraction half: **`hExtractSound` restated through
`RunShapeP.JointExtractP` / `iopExtract_of_jointP`**.

`J7DeployedSoundness.jDeployed_knowledgeSound_d105` takes `hExtractSound`, which asks, pointwise in the oracle `G`,
that an extractor blind to `G` open the statement's input commitment whenever `JRelD` holds. That premise is not
satisfiable as stated (the lane record, finding 2). Here extraction is a log-reading extractor `E` into the run's
extracted data `RunExt`, and the soundness obligation is ONE probability bound over the strengthened relation:

* **`JRelX R P Jrel G s e`** (the `JRelD` twin): J's run relation `Jrel` (at J, `JRelD` at the run's families), plus
  the four conjuncts `JRelD` lacks, all read on the extracted `e`:
  1. stage IN-C's relation on the extracted planes, `InSat R.inp e.tokW (e.planes 0)`;
  2. the endpoint identity `e.epW = e.tokW`;
  3. every block AT ITS PUBLISHED DATA `R.blks[k].pub` on the boundary planes (`BlockOn`);
  4. stage OUT-C's relation at the statement's public verdict `P.ypub s` (at the deployed protocol `s.verdict`);
  5. `EpOkP`: the input commitment of `s` (at the deployed protocol `s.inRoot` under `shdP_cin`) opens to the
     extracted endpoint words.
  `jointOkP_of_jRelX`: `JRelX` gives `JointOkP` (the conjuncts are `JointOkP`'s, so no content is added here).
* **`JRunSoundX R P E Jrel εs`**: for every `q`-query prover choosing its statement adaptively, the probability that
  `P.verify` accepts while `JRelX` fails at `E`'s extraction from the prover's query log is at most `εs q`. This is
  the single soundness obligation; the J7 instance lane delivers it from the adaptive run soundness.
* `jointExtractP_of_runSoundX`, `iopExtract_of_jointP_acc` (`iopExtract_of_jointP` with the output opening asked
  only on accepted transcripts), **`knowledgeSound_of_runSoundX`** (with `Assembly.knowledgeSound_of_extract`).
* **`jDeployed_knowledgeSound_of_runSoundX`**: at `jDeployedShieldProtocol`, `KnowledgeSound (classifyModelP R) P εs`
  from `JRunSoundX` alone. The other premises of the generic theorem are discharged: `CircuitIff` by
  `RunShapeShieldU1.shieldU1_circuitIff`, the output opening on accepted transcripts by `jDeployed_opensOut_acc`
  (`opensOut` at `some s` is `opensUnit`), and `0 < R.blks.length` by `shdU1_blks_length` (`= 26`).

This replaces BOTH `hStmtReduce` and `hExtractSound` of `jDeployed_knowledgeSound_d105` by `JRunSoundX`, which is an
adaptive statement (the prover's output `(A.runLog G).1.1` is the statement).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `JRunSoundX` is inhabited for every protocol at `εs = 1`
(`jRunSoundX_one`), so the reduction applies. Failure fixture `jDeployed_jRelX_none`: at the statement `none` the
strengthened relation fails whatever the extraction (its `EpOkP` conjunct is `False`), so the strengthening is
load-bearing: `JRelX` is not implied by `Jrel`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JExtractX

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.TokenRun ZK60.Sound ZK60.Assembly ZK60.StageX ZK60.Complete ZK60.RunShape
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic BlockSat)
open ZK60.Out (OutCSat)
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP

/-! ## 1. The strengthened relation and the soundness obligation (generic) -/

section Generic

variable {S : BlockShape} {Lq : ℕ} {Coins : Type} (R : ClassifyRunPublicP S)
  (P : Protocol (QB Lq) Dig Coins (classifyModelP R))

/-- **J's strengthened relation at an extracted `e`** (`JRelD`'s twin): J's run relation `Jrel`, stage IN-C on the
extracted planes, the endpoint identity, every block at its published data `R.blks[k].pub`, stage OUT-C at the
statement's verdict `P.ypub s`, and the input commitment's opening to the extracted endpoint words. -/
def JRelX (Jrel : Prop) (G : QB Lq → Dig) (s : P.Stmt) (e : RunExt S P.Salt) : Prop :=
  Jrel
    ∧ InSat R.inp e.tokW (e.planes 0)
    ∧ (∀ t, e.epW t = e.tokW t)
    ∧ (∀ (k : ℕ) (hk : k < R.blks.length), BlockOn R.blks[k].pub (e.planes k) (e.planes (k + 1)))
    ∧ OutOkP R (P.ypub s) e
    ∧ EpOkP P G s e

/-- **`JRelX` gives `JointOkP`.** -/
theorem jointOkP_of_jRelX {Jrel : Prop} {G : QB Lq → Dig} {s : P.Stmt} {e : RunExt S P.Salt}
    (h : JRelX R P Jrel G s e) : JointOkP R P G s e :=
  ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **THE SOUNDNESS OBLIGATION**: for every `q`-query prover choosing its statement and receipt, accepting while the
strengthened relation fails at `E`'s extraction from the prover's log has probability at most `εs q`. -/
def JRunSoundX (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
    (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop) (εs : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (A : OC (QB Lq) Dig (P.Stmt × P.Receipt)), A.Bounded q →
    prH (fun G => P.verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
      ∧ ¬ JRelX R P (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
          (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
      ≤ εs q

/-- **`JointExtractP` from the soundness obligation.** -/
theorem jointExtractP_of_runSoundX (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
    (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop) (εs : ℕ → ℝ≥0∞)
    (h : JRunSoundX R P E Jrel εs) : JointExtractP R P εs :=
  ⟨E, fun q A hA => le_trans (ZK60.ProtocolClassify.prH_mono (fun _G hG =>
    ⟨hG.1, fun hx => hG.2 (jointOkP_of_jRelX R P hx)⟩)) (h q A hA)⟩

/-- **`iopExtract_of_jointP` with the output opening asked on accepted transcripts only.** -/
theorem iopExtract_of_jointP_acc
    (hopenOut : ∀ G s pf y r, P.verify G () s pf = true → P.opensOut G s y r)
    (hpos : 0 < R.blks.length) {εs : ℕ → ℝ≥0∞} (hX : JointExtractP R P εs) :
    IOPExtract (classifyModelP R) (classifyArithP R) P εs := by
  obtain ⟨E, hE⟩ := hX
  refine ⟨fun lg s pf => ((fun t => canonWord ((E lg s pf).epW t)), P.ypub s, (), (E lg s pf).r, (E lg s pf).r'),
    fun W q A hA => ?_⟩
  have hW : W = () := rfl
  subst hW
  refine le_trans (ZK60.ProtocolClassify.prH_mono (B := fun G => P.verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
      ∧ ¬ JointOkP R P G (A.runLog G).1.1 (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) ?_) (hE q A hA)
  intro G hG
  obtain ⟨hver, hbad⟩ := hG
  refine ⟨hver, fun hall => ?_⟩
  obtain ⟨hin, hblk, hout, hep⟩ := hall
  obtain ⟨hInSat, hepw⟩ := hin
  obtain ⟨hb1, hOut, hio⟩ := hout
  exact hbad (classify_inner_of_stagesP R P G (A.runLog G).1.1
    (boundaryFrame (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes R.blks.length)
    (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).tokW (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).epW
    (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).xC (P.ypub (A.runLog G).1.1) hb1
    (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).r (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).r'
    hInSat (runOnP_of_blocks R.blks (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes hpos hblk)
    hOut hio hepw hep rfl (hopenOut _ _ _ _ _ hver))

/-- **`KnowledgeSound` from the soundness obligation** (`JointExtractP` → `IOPExtract` →
`Assembly.knowledgeSound_of_extract`). -/
theorem knowledgeSound_of_runSoundX (hC : CircuitIff (classifyModelP R) (classifyArithP R))
    (hopenOut : ∀ G s pf y r, P.verify G () s pf = true → P.opensOut G s y r)
    (hpos : 0 < R.blks.length) (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
    (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop) (εs : ℕ → ℝ≥0∞)
    (h : JRunSoundX R P E Jrel εs) : KnowledgeSound (classifyModelP R) P εs :=
  knowledgeSound_of_extract hC (iopExtract_of_jointP_acc R P hopenOut hpos (jointExtractP_of_runSoundX R P E Jrel εs h))

/-- Any event has probability at most `1`. -/
private theorem prH_le_oneX {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (B : (Q → D) → Prop) : prH B ≤ 1 := by
  have hm : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | B H} ≤
      (PMF.uniformOfFintype (Q → D)).toOuterMeasure Set.univ :=
    (PMF.uniformOfFintype (Q → D)).toOuterMeasure.mono (Set.subset_univ _)
  exact hm.trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))

/-- **The obligation is inhabited at `εs = 1`** for every protocol, extractor and run relation. -/
theorem jRunSoundX_one (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
    (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop) :
    JRunSoundX R P E Jrel (fun _ => 1) :=
  fun _ _ _ => prH_le_oneX _

end Generic

/-! ## 2. At the deployed protocol -/

section Deployed

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
  (JDeployedConfig jDeployedShieldProtocol)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness (jDeployed_verify_iff)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **On an accepted transcript the deployed output opening holds** (`opensOut` at `some s` is `opensUnit`). -/
theorem jDeployed_opensOut_acc :
    ∀ G s pf y r, (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () s pf = true →
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut G s y r := by
  intro G s pf y r hv
  obtain ⟨s', fs, hs, -, -⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G () s pf).mp hv
  subst hs
  exact True.intro

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS FROM THE ONE OBLIGATION**: `JRunSoundX` at `jDeployedShieldProtocol` gives
`KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …) εs`; `CircuitIff`, the output opening and the block
count are discharged at J. -/
theorem jDeployed_knowledgeSound_of_runSoundX
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (εs : ℕ → ℝ≥0∞)
    (h : JRunSoundX R (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) E Jrel εs) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      εs :=
  knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployed_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega) E Jrel εs h

/-- **Failure fixture: at the statement `none` the strengthened relation fails**, whatever the run relation and the
extraction (`EpOkP` at `none` is `False`). -/
theorem jDeployed_jRelX_none (Jrel : Prop) (G : QB Lq → Dig) (e : RunExt shieldS0 (EpxSalt 6)) :
    ¬ JRelX R (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Jrel G none e :=
  fun h => h.2.2.2.2.2

end Deployed

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at `ShieldU1`'s block count the obligation `JRunSoundX` is inhabited (at `εs = 1`)
for every protocol over `classifyModelP R`, extractor and run relation, so `knowledgeSound_of_runSoundX` applies;
and `JRelX` gives `JointOkP`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n :=
    (∀ {S : BlockShape} {Lq : ℕ} {Coins : Type} (R : ClassifyRunPublicP S)
      (P : Protocol (QB Lq) Dig Coins (classifyModelP R))
      (E : List (QB Lq × Dig) → P.Stmt → P.Receipt → RunExt S P.Salt)
      (Jrel : List (QB Lq × Dig) → P.Stmt → P.Receipt → (QB Lq → Dig) → Prop),
        JRunSoundX R P E Jrel (fun _ => (n : ℝ≥0∞)))
    ∧ (∀ {S : BlockShape} {Lq : ℕ} {Coins : Type} (R : ClassifyRunPublicP S)
      (P : Protocol (QB Lq) Dig Coins (classifyModelP R)) (Jrel : Prop) (G : QB Lq → Dig) (s : P.Stmt)
      (e : RunExt S P.Salt), JRelX R P Jrel G s e → JointOkP R P G s e)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : ℕ), rfl, fun R P E Jrel => ?_, fun R P _ _ _ _ h => jointOkP_of_jRelX R P h⟩
  rw [Nat.cast_one]
  exact jRunSoundX_one R P E Jrel

end ZK60.Lib.SegmentRun.JPrivacy.JExtractX
