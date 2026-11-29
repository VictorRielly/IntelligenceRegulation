/-
D63 Item (7), Wave 3B-part1 (`HonestShieldU1ZK.lean`):
final **`O.zk`** assembly and D76 `ZeroKnowledgeL` / `SemanticHidingL` / `ProductionReadyL`
open-shell bridges for W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `shdU1_runV`, `ShieldU1Run`,
`shdU1_runDomain`, `embFoldL Rp.inp`, `shdU1_Pk0`, `shdU1_outcV`, `shdU1_bndOpen`, `shdU1RunErrRes`).

What this file defines and proves (only standard Lean foundations `propext`, `Classical.choice`,
`Quot.sound`; all proofs complete):
1. **Whole-run W16R2 ZK program witnesses (`ShdU1ZKCountWitness`, `ShdU1ZKProgWitness`)**:
   - `ShdU1ZKCountWitness`: bundles `PProg` run agreement, `PtLE shdU1_zkPts`, `DepAbsorbed`,
     `QLE shdU1_zkQueries`, `DepIn ShdRunDepSet`, `2^512 ∣ |Coins|`, `ShdU1RunVisSpec`,
     `PProg.KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes`, per-kind freshness,
     pairwise collision/dep-hit bounds, and conditional hidden-leaf salt freshness.
   - `ShdU1ZKProgWitness`: extends `ShdU1ZKCountWitness` with the concrete W16R2 84-PCS / 28-segment
     two-level view factorization at `(shdU1_L1Spec, shdP_L2Spec)` (`shdU1_full_twoLevel_hHV`).
2. **Ideal-coin `O.zk`, D76 `ZeroKnowledgeL`, and `SemanticHidingL` (`shdU1RunErrRes` → `εzkTarget`)**:
   - `shdU1_O_zk_ideal_of_hHV`, `shdU1_O_zk_ideal`, `shdU1_O_zk_ideal_UP`,
     `shdU1_zkL_target_ideal`, `shdU1_semL_target_ideal`,
     `shdU1_zkL_exec_target_ideal`, `shdU1_semL_exec_target_ideal`.
3. **Real OS-RNG transfer via explicit named `NativeOsRngIndist`** (reusing `nativeOsRngIndist_UP_of_P`):
   - `shdU1_O_zk_nativeOsRng`, `shdU1_zkL_nativeOsRng`,
     `shdU1_zkL_target_nativeOsRng`, `shdU1_semL_target_nativeOsRng`,
     `shdU1_zkL_exec_target_nativeOsRng`, `shdU1_semL_exec_target_nativeOsRng`.
4. **Direct `RunShieldU1OpenShell` & `ProductionReadyL` plugs**:
   - `shdU1_classifyOpenP_shell_zk`, `shdU1_classifyOpenP_shell_zk_nativeOsRng` (plugging into
     `RunShieldU1OpenShell.shdU1_classifyOpenP_shell`).
   - **`shdU1_productionReadyL_openShell_zk`** and **`shdU1_productionReadyL_openShell_nativeOsRng`**
     (plugging directly into `RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell_zg` with
     `shdU1RunErrRes_hzk` / `shdU1RunErrRes_add_rng_le_target`).
   - `shdU1_productionReadyL_of_stmt1_and_zkRes`, `shdU1_productionReadyL_of_stmt1_and_nativeOsRng`.
-/
import ZK60Formal.HonestShieldU1ZKBase
import ZK60Formal.HonestShieldZK

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open scoped ENNReal
open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.ZKW16 ZK60.ZKCount ZK60.ZKHonest
open ZK60.ProtocolClassify ZK60.HonestShield
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify.RunShapeP (classifyProtocolP classifyProtocolUP classifyProtocolUExecP
  clsStmtOfP zkUP_of_zkP classifyLeakP classifyUP_leaksAtMost)
open ZK60.D76 (zeroKnowledgeL_of_zeroKnowledge zeroKnowledgeL_of_zeroKnowledge_le zeroKnowledgeL_mono
  semanticHidingL_of_zeroKnowledgeL)
open ZK60.Circuit (gP GF)
open ZK60.Exec.StageV (IncV OutcV StageGeom classifyRunV)
open ZK60.Exec.Block (BlockParams)

/-! ## 1. Whole-run W16R2 Shieldstral ZK program witnesses (`ShdU1ZKCountWitness`, `ShdU1ZKProgWitness`) -/

section Witnesses

open Classical in
/-- **Whole-run W16R2 Shieldstral `PProg` visibility and counting witness** at `shdU1RunErrRes`
(`T = 2^20`, `.dep` `colDigest`), parametric in the honest-verifier indistinguishability proof `hHV`. -/
structure ShdU1ZKCountWitness {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) where
  prog : {x // (classifyModelP R).admissible x} → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)
  hprog : ∀ H (x : {x // (classifyModelP R).admissible x}) c,
    (prog x c).run H = (classifyProtocolP R Lq V P Cin h64 hr base).prove H () x.1 c
  hk : ∀ x c, (prog x c).PtLE shdU1_zkPts
  habs : ∀ x c, DepAbsorbed (prog x c)
  hq : ∀ x c, (prog x c).QLE shdU1_zkQueries
  hdep : ∀ x c, (prog x c).DepIn (ShdRunDepSet Lq tag key domain shape)
  h512 : 2 ^ 512 ∣ Fintype.card Coins
  visSpec : ShdU1RunVisSpec Lq hL20 prog P.refused
  hkCount : ∀ x c, (prog x c).KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes
  kOf : {x // (classifyModelP R).admissible x} → (QB Lq → Dig) → Fin shdU1_zkResPts → ShdQKind
  hkind : ∀ x H (s : Coins × (Fin shdU1_zkResPts → Dig)) i,
    shdQKind tag key (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i) = kOf x H i
  hcntT : ∀ x H, (univ.filter (fun i => kOf x H i = .tr)).card ≤ shdU1_zkResT
  hcntL : ∀ x H, (univ.filter (fun i => kOf x H i = .leaf)).card ≤ shdU1_zkLeaves
  hcntN : ∀ x H, (univ.filter (fun i => kOf x H i = .node)).card ≤ shdU1_zkNodes
  hcntD : ∀ x H, (univ.filter (fun i => kOf x H i = .dep)).card = 0
  hfreshT : ∀ x H i, kOf x H i = .tr → ∀ z,
    2 ^ 256 * (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = z)).card
      ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
  hfreshL : ∀ x H i, kOf x H i = .leaf → ∀ z,
    2 ^ 256 * (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = z)).card
      ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
  hfreshN : ∀ x H i, kOf x H i = .node → ∀ z,
    2 ^ 512 * (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = z)).card
      ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
  hpairs : ∀ x H (i j : Fin shdU1_zkResPts), i ≠ j →
    2 ^ 256 * (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
        = PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 j)).card
      ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
  hdeps : ∀ x H (i : Fin shdU1_zkResPts),
    2 ^ 256 * (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
        ∈ ShdRunDepSet Lq tag key domain shape)).card
      ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
  hleaf_hid : ∀ x H v, ¬ visSpec.G v → ∀ c i, ¬ visSpec.vis v i →
    shdQKind tag key (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i) = .leaf
  hhid_card : ∀ v, ¬ visSpec.G v →
    (univ.filter (fun i : Fin shdU1_zkResPts => ¬ visSpec.vis v i)).card ≤ shdU1_zkLeaves
  hcond_hid : ∀ x H v, ¬ visSpec.G v → ∀ i, ¬ visSpec.vis v i → ∀ o z,
    2 ^ 256 * (univ.filter (fun c : Coins =>
      PProg.outOf (prog x c) v = o ∧ PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i = z)).card
      ≤ (univ.filter (fun c : Coins => PProg.outOf (prog x c) v = o)).card

/-- **Complete W16R2 Shieldstral `export_u1` ZK witness**: extends `ShdU1ZKCountWitness` with the concrete
W16R2 84-PCS / 28-segment two-level view decomposition at `(shdU1_L1Spec, shdP_L2Spec)`, discharging `hHV`
automatically via `shdU1_full_twoLevel_hHV`. -/
structure ShdU1ZKProgWitness {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) extends
    ShdU1ZKCountWitness R Lq hL20 tag key domain shape V P Cin h64 hr base where
  π : Coins → ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec
  hπ : (PMF.uniformOfFintype Coins).map π
    = PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec)
  ks : ℕ → (v : Fin shdU1_zkResPts → Dig) → ¬ visSpec.G v → ShdL1OpenK
  qs : ℕ → (v : Fin shdU1_zkResPts → Dig) → ¬ visSpec.G v → (Fin 28 → ℕ)
  hc : ℕ → (v : Fin shdU1_zkResPts → Dig) → ¬ visSpec.G v → ShdHostCoeffs shdP_K
  D1 : (verdict : ℕ) → (v : Fin shdU1_zkResPts → Dig) → (hg : ¬ visSpec.G v) →
    ShdL1Data GF shdP_K (AdmAt R verdict) shdU1_L1Spec (ks verdict v hg)
  D2 : (verdict : ℕ) → (v : Fin shdU1_zkResPts → Dig) → (hg : ¬ visSpec.G v) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmAt R verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (ks verdict v hg))
      (D1 verdict v hg).view (shdSegKind s) (shdSegHosts (hc verdict v hg) s) shdP_U (7 : GF)
      (shdP_L2Spec s) (qs verdict v hg s)
  Rc : (verdict : ℕ) → (v : Fin shdU1_zkResPts → Dig) → (hg : ¬ visSpec.G v) →
    ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (ks verdict v hg) (qs verdict v hg) → ClsStmt Hdr × ClsReceipt
  hout : ∀ (verdict : ℕ) (y : AdmAt R verdict) (c : Coins) (v : Fin shdU1_zkResPts → Dig) (hg : ¬ visSpec.G v),
    PProg.outOf (prog y.1 c) v =
      Rc verdict v hg ((D1 verdict v hg).view y (π c).1, fun s => (D2 verdict v hg s).view y (π c).1 ((π c).2 s))

end Witnesses

/-! ## 2. Ideal-coin `O.zk`, D76 `ZeroKnowledgeL`, and `SemanticHidingL` (`shdU1RunErrRes` → `εzkTarget`) -/

section IdealZK

open Classical in
/-- **Core ideal-coin W16R2 `O.zk` theorem at `shdU1RunErrRes`** given `ShdU1ZKCountWitness` and an explicit
`hHV` proof: discharges every rate, weight, visibility, collision, and hidden-leaf obligation of
`shdU1_zk_of_prog_res`. -/
theorem shdU1_O_zk_ideal_of_hHV {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdU1ZKCountWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hHV : ∀ x x' : {x // (classifyModelP R).admissible x},
      (classifySpecP R x.1).getD 0 = (classifySpecP R x'.1).getD 0 →
      ∀ v : Fin shdU1_zkResPts → Dig, ¬ W.visSpec.G v →
        (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x c) v)
          = (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x' c) v)) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr base) shdU1RunErrRes :=
  shdU1_zk_of_prog_res R Lq hL20 tag key domain shape V P Cin h64 hr base
    W.prog W.hprog W.hk W.habs W.hq W.hdep
    W.visSpec.vis W.visSpec.vp W.visSpec.hvis
    W.visSpec.G W.visSpec.hvisG W.visSpec.hrefG
    hHV
    (shdU1Kf Coins tag key) (shdU1KUf Coins tag key)
    (shdU1Km Coins) (shdU1KUm Coins) (shdU1Wp Coins) (shdU1Wpa Coins) (shdU1Kc Coins)
    (shdU1Km_ge Coins tag key) (shdU1KUm_ge Coins tag key)
    (fun x c => shdU1_hwb_of_kCount Coins (W.hkCount x c))
    (fun x c => shdU1_hwba_of_kCount Coins (W.hkCount x c))
    (fun x H z => hKw_of_shdU1QKind W.h512 tag key
      (fun s : Coins × (Fin shdU1_zkResPts → Dig) => PProg.ptsOf (shdP_zkPad Lq hL20) (W.prog x s.1) H s.2)
      (W.kOf x H) (W.hkind x H) (W.hcntT x H) (W.hcntL x H) (W.hcntN x H) (W.hcntD x H)
      (W.hfreshT x H) (W.hfreshL x H) (W.hfreshN x H) z)
    (fun x H => hKc_of_shdU1Pairs W.h512 (ShdRunDepSet Lq tag key domain shape)
      (fun s : Coins × (Fin shdU1_zkResPts → Dig) => PProg.ptsOf (shdP_zkPad Lq hL20) (W.prog x s.1) H s.2)
      (W.hpairs x H) (W.hdeps x H))
    (shdU1KG Coins tag key)
    (fun x H v hg Zs Wt hWt => hUw_of_u1HiddenLeaves W.h512 tag key
      (W.visSpec.vis v)
      (fun c => PProg.ptsOf (shdP_zkPad Lq hL20) (W.prog x c) H v)
      (fun c => PProg.outOf (W.prog x c) v)
      (W.hleaf_hid x H v hg) (W.hhid_card v hg)
      (fun i hni o z => by convert W.hcond_hid x H v hg i hni o z)
      Zs Wt hWt)
    (shdU1_hrδp Coins W.h512) (shdU1_hrωp Coins W.h512) (shdU1_hrεc Coins W.h512)
    (shdU1_hrδh Coins W.h512) (shdU1_hrωh Coins W.h512)

/-- **MAIN IDEAL-COIN W16R2 `O.zk` THEOREM AT `shdU1RunErrRes`**:
assembles W16R2's 84-PCS / 28-segment two-level `hHV` (`shdU1_full_twoLevel_hHV`), visibility (`ShdU1RunVisSpec`),
and exact 112-tree / 28-segment `shdU1RunErrRes` accounting + zero-rounding-loss rates into
`ZeroKnowledge ... shdU1RunErrRes`. -/
theorem shdU1_O_zk_ideal {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr base) shdU1RunErrRes :=
  shdU1_O_zk_ideal_of_hHV R Lq hL20 tag key domain shape V P Cin h64 hr base W.toShdU1ZKCountWitness
    (shdU1_full_twoLevel_hHV R Lq shdU1_zkResPts W.prog W.visSpec.G
      W.π W.hπ W.ks W.qs W.hc W.D1 W.D2 W.Rc W.hout)

/-- Lift ideal-coin W16R2 `O.zk` (`shdU1RunErrRes`) to the radius-`e` protocol `classifyProtocolUP`. -/
theorem shdU1_O_zk_ideal_UP {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e) shdU1RunErrRes :=
  zkUP_of_zkP R Lq V P Cin h64 hr base e (shdU1_O_zk_ideal R Lq hL20 tag key domain shape V P Cin h64 hr base W)

/-- **D76-approved `ZeroKnowledgeL` at `εzkTarget` (ideal coins, W16R2)** via `shdU1RunErrRes_hzk`. -/
theorem shdU1_zkL_target_ideal {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledgeL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
      (classifyLeakP R) εzkTarget :=
  zeroKnowledgeL_of_zeroKnowledge_le
    (M := classifyModelP R) (P := classifyProtocolUP R Lq V P Cin h64 hr base e)
    (classifyLeakP R) classifyUP_leaksAtMost
    (shdU1_O_zk_ideal_UP R Lq hL20 tag key domain shape V P Cin h64 hr base e W)
    shdU1RunErrRes_hzk

/-- **D76-approved `SemanticHidingL` at `fun q => εzkTarget q 1` (ideal coins, W16R2)**. -/
theorem shdU1_semL_target_ideal {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    SemanticHidingL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
      (classifyLeakP R) (fun q => εzkTarget q 1) :=
  semanticHidingL_of_zeroKnowledgeL
    (M := classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e) (classifyLeakP R)
    (shdU1_zkL_target_ideal R Lq hL20 tag key domain shape V P Cin h64 hr base e W)

/-- **D76 `ZeroKnowledgeL` at `εzkTarget` on the exact W16R2 `RunShieldU1OpenShell` protocol
(`classifyProtocolUExecP` with `shdU1_runDomain`, `embFoldL Rp.inp`, `shdU1_sgeom`, `shdU1_bndOpen tag 38`,
`shdU1_outcV`, radius `768`)**. -/
theorem shdU1_zkL_exec_target_ideal {Hdr Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (epBase : Coins → EpxSalt 6)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ZeroKnowledgeL (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εzkTarget :=
  shdU1_zkL_target_ideal Rp Lq hL20 tag key shdU1_runDomain shape
    (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
      check0 paths digest bndCheck)
    P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := Hdr) tag epBase).base 768 W

/-- **D76 `SemanticHidingL` at `fun q => εzkTarget q 1` on the exact W16R2 `RunShieldU1OpenShell` protocol**. -/
theorem shdU1_semL_exec_target_ideal {Hdr Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (epBase : Coins → EpxSalt 6)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    SemanticHidingL (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  shdU1_semL_target_ideal Rp Lq hL20 tag key shdU1_runDomain shape
    (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
      check0 paths digest bndCheck)
    P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := Hdr) tag epBase).base 768 W

end IdealZK

/-! ## 3. Real OS-RNG transfer via explicit named `NativeOsRngIndist` -/

section RealOsRngZK

/-- **REAL OS-RNG W16R2 `O.zk` THEOREM**: transfers ideal-coin `shdU1RunErrRes` zero knowledge to a 256-bit
OS-RNG seed expanded via `expand : Dig → IdealCoins` under the explicit named hypothesis `NativeOsRngIndist`. -/
theorem shdU1_O_zk_nativeOsRng {S : ZK60.Block.BlockShape} {Hdr Salt IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) IdealCoins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : IdealCoins → Salt) (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hRng : NativeOsRngIndist (classifyProtocolP R Lq V P Cin h64 hr base) expand εrng) :
    ZeroKnowledge (classifyModelP R)
      (classifyProtocolP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)))
      (fun q R' => shdU1RunErrRes q R' + εrng q R') :=
  shdP_nativeOsRng_classifyP_zk R Lq V P Cin h64 hr base expand hRng
    (shdU1_O_zk_ideal R Lq hL20 tag key domain shape V P Cin h64 hr base W)

/-- **Real OS-RNG W16R2 D76 `ZeroKnowledgeL` at `shdU1RunErrRes + εrng`** on `classifyProtocolUP`. -/
theorem shdU1_zkL_nativeOsRng {S : ZK60.Block.BlockShape} {Hdr Salt IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) IdealCoins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : IdealCoins → Salt) (e : ℕ) (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hRng : NativeOsRngIndist (classifyProtocolP R Lq V P Cin h64 hr base) expand εrng) :
    ZeroKnowledgeL (classifyModelP R)
      (classifyProtocolUP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)) e)
      (classifyLeakP R) (fun q R' => shdU1RunErrRes q R' + εrng q R') :=
  shdP_nativeOsRng_classifyUP_zkL R Lq V P Cin h64 hr base e (classifyLeakP R) expand
    (nativeOsRngIndist_UP_of_P R Lq V P Cin h64 hr base e expand hRng)
    (zeroKnowledgeL_of_zeroKnowledge
      (M := classifyModelP R) (P := classifyProtocolUP R Lq V P Cin h64 hr base e)
      (classifyLeakP R) classifyUP_leaksAtMost
      (shdU1_O_zk_ideal_UP R Lq hL20 tag key domain shape V P Cin h64 hr base e W))

/-- **Real OS-RNG W16R2 D76 `ZeroKnowledgeL` at `εzkTarget`**: combines `shdU1RunErrRes_half_cap_85` with any
OS-RNG seed expansion advantage `εrng q R' ≤ q * 2^-129 + R' * 2^-121` on `q, R' ≤ 2^64`. -/
theorem shdU1_zkL_target_nativeOsRng {S : ZK60.Block.BlockShape} {Hdr Salt IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) IdealCoins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : IdealCoins → Salt) (e : ℕ) (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hRng : NativeOsRngIndist (classifyProtocolP R Lq V P Cin h64 hr base) expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ZeroKnowledgeL (classifyModelP R)
      (classifyProtocolUP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)) e)
      (classifyLeakP R) εzkTarget :=
  zeroKnowledgeL_mono
    (M := classifyModelP R)
    (P := classifyProtocolUP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)) e)
    (classifyLeakP R)
    (shdU1_zkL_nativeOsRng R Lq hL20 tag key domain shape V P Cin h64 hr base e expand W hRng)
    (shdU1RunErrRes_add_rng_le_target hεrng)

/-- **Real OS-RNG W16R2 D76 `SemanticHidingL` at `fun q => εzkTarget q 1`**. -/
theorem shdU1_semL_target_nativeOsRng {S : ZK60.Block.BlockShape} {Hdr Salt IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) IdealCoins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : IdealCoins → Salt) (e : ℕ) (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hRng : NativeOsRngIndist (classifyProtocolP R Lq V P Cin h64 hr base) expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    SemanticHidingL (classifyModelP R)
      (classifyProtocolUP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)) e)
      (classifyLeakP R) (fun q => εzkTarget q 1) :=
  semanticHidingL_of_zeroKnowledgeL
    (M := classifyModelP R)
    (classifyProtocolUP R Lq V (runPMapCoins expand P) Cin h64 hr (fun s => base (expand s)) e)
    (classifyLeakP R)
    (shdU1_zkL_target_nativeOsRng R Lq hL20 tag key domain shape V P Cin h64 hr base e expand W hRng hεrng)

/-- **Real OS-RNG W16R2 D76 `ZeroKnowledgeL` at `εzkTarget` on the exact `RunShieldU1OpenShell` protocol
(`classifyProtocolUExecP ... 768`)**. -/
theorem shdU1_zkL_exec_target_nativeOsRng {Hdr IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) IdealCoins) (epBase : IdealCoins → EpxSalt 6)
    (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (hRng : NativeOsRngIndist
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ZeroKnowledgeL (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768)
      (classifyLeakP Rp) εzkTarget :=
  shdU1_zkL_target_nativeOsRng Rp Lq hL20 tag key shdU1_runDomain shape
    (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
      check0 paths digest bndCheck)
    P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := Hdr) tag epBase).base 768 expand W hRng hεrng

/-- **Real OS-RNG W16R2 D76 `SemanticHidingL` at `fun q => εzkTarget q 1` on the exact
`RunShieldU1OpenShell` protocol**. -/
theorem shdU1_semL_exec_target_nativeOsRng {Hdr IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) IdealCoins) (epBase : IdealCoins → EpxSalt 6)
    (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (hRng : NativeOsRngIndist
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    SemanticHidingL (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768)
      (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  shdU1_semL_target_nativeOsRng Rp Lq hL20 tag key shdU1_runDomain shape
    (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
      check0 paths digest bndCheck)
    P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := Hdr) tag epBase).base 768 expand W hRng hεrng

end RealOsRngZK

/-! ## 4. Direct `RunShieldU1OpenShell` & `ProductionReadyL` plugs -/

section OpenShellU1Bridges

/-- **Direct plug-in into `RunShieldU1OpenShell.shdU1_classifyOpenP_shell` (ideal coins,
`εzk := shdU1RunErrRes`)**: discharges `O.zk` completely inside the W16R2 `ClassifyOpenP` shell. -/
theorem shdU1_classifyOpenP_shell_zk {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (domain shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hparts : List.Forall₂
      (SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base))
      (P.parts 26)
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck).parts)
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key domain shape
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ZK60.ProtocolClassify.RunShapeP.ClassifyOpenP Rp Lq
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site shdP_kOf shdP_δOf shdU1RunErrRes :=
  shdU1_classifyOpenP_shell tag Lq hL20 key domain hw preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow Pk check0 paths digest bndCheck
    P epBase site hweights hinPub houtPub hpol hparts hk hδ hcover
    (shdU1_O_zk_ideal Rp Lq hL20 tag key domain shape _ P _ _ _ _ W)

/-- **Direct plug-in into `RunShieldU1OpenShell.shdU1_classifyOpenP_shell` (real OS-RNG via
`NativeOsRngIndist`)**: discharges `O.zk` on `runPMapCoins expand P` at
`fun q R' => shdU1RunErrRes q R' + εrng q R'`. -/
theorem shdU1_classifyOpenP_shell_zk_nativeOsRng {Hdr IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (domain shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) IdealCoins) (epBase : IdealCoins → EpxSalt 6)
    (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Dig shdP_K)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hparts : List.Forall₂
      (SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base))
      ((runPMapCoins expand P).parts 26)
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck).parts)
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G s,
      honestSegs
        (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        (runPMapCoins expand P) (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag (fun seed => epBase (expand seed))).base s))
        ((classifySpecP Rp x).getD 0) x s = .error ()
        → ∃ i, (site x i).fires shdP_U G s)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key domain shape
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (hRng : NativeOsRngIndist
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      expand εrng) :
    ZK60.ProtocolClassify.RunShapeP.ClassifyOpenP Rp Lq
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag (fun s => epBase (expand s))) shdP_U site shdP_kOf shdP_δOf
      (fun q R' => shdU1RunErrRes q R' + εrng q R') :=
  shdU1_classifyOpenP_shell tag Lq hL20 key domain hw preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow Pk check0 paths digest bndCheck
    (runPMapCoins expand P) (fun s => epBase (expand s)) site
    hweights hinPub houtPub hpol hparts hk hδ hcover
    (shdU1_O_zk_nativeOsRng Rp Lq hL20 tag key domain shape _ P _ _ _ _ expand W hRng)

/-- **DIRECT W16R2 OPEN-SHELL `ProductionReadyL` PLUG (ideal coins, `shdU1RunErrRes → εzkTarget`)**:
plugs `shdU1_O_zk_ideal` and `shdU1RunErrRes_hzk` directly into
`RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell_zg`. -/
theorem shdU1_productionReadyL_openShell_zk {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (shape : List UInt8) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Exec.Block.Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_openShell_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow P epBase site hV131072
    hweights hinPub houtPub hpol hsegIn hsegBlk hsegOut hk hδ hcover
    (shdU1_O_zk_ideal Rp Lq hL20 tag key shdU1_runDomain shape _ P _ _ _ _ W)
    shdU1RunErrRes_hzk

/-- **DIRECT W16R2 OPEN-SHELL `ProductionReadyL` PLUG (real OS-RNG via `NativeOsRngIndist`,
`shdU1RunErrRes + εrng → εzkTarget`)**: plugs `shdU1_O_zk_nativeOsRng` and
`shdU1RunErrRes_add_rng_le_target` directly into `RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell_zg`. -/
theorem shdU1_productionReadyL_openShell_nativeOsRng {Hdr IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (shape : List UInt8) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Exec.Block.Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) IdealCoins)
    (epBase : IdealCoins → EpxSalt 6)
    (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Dig shdP_K)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base)
      (runPMapCoins expand P).inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base)
        ((runPMapCoins expand P).blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base)
      (runPMapCoins expand P).outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G s,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        (runPMapCoins expand P) (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag (fun seed => epBase (expand seed))).base s))
        ((classifySpecP Rp x).getD 0) x s = .error ()
        → ∃ i, (site x i).fires shdP_U G s)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (hRng : NativeOsRngIndist
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_openShell_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
    (runPMapCoins expand P) (fun s => epBase (expand s)) site hV131072
    hweights hinPub houtPub hpol hsegIn hsegBlk hsegOut hk hδ hcover
    (shdU1_O_zk_nativeOsRng Rp Lq hL20 tag key shdU1_runDomain shape _ P _ _ _ _ expand W hRng)
    (shdU1RunErrRes_add_rng_le_target hεrng)

/-- **Full W16R2 D76 `ProductionReadyL` assembly on `classifyProtocolUExecP ... 768`** from Statement 1
(`CircuitIff`, `Complete`, `KnowledgeSound`, `Binding`) + `ShdU1ZKProgWitness` (`shdU1RunErrRes → εzkTarget`). -/
theorem shdU1_productionReadyL_of_stmt1_and_zkRes {Hdr Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (epBase : Coins → EpxSalt 6)
    (hC : CircuitIff (classifyModelP Rp) (classifyArithP Rp))
    (hc : Complete (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768) εcTarget)
    (hs : KnowledgeSound (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768) εsTarget)
    (hb : Binding (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768) εsTarget)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  { circuit := hC, complete := hc, sound := hs, binding := hb,
    zk := shdU1_zkL_exec_target_ideal tag Lq hL20 key shape hw preA preB Rp embDigest bInRow
      wDigest bOutRow Pk check0 paths digest bndCheck P epBase W,
    semantic := shdU1_semL_exec_target_ideal tag Lq hL20 key shape hw preA preB Rp embDigest bInRow
      wDigest bOutRow Pk check0 paths digest bndCheck P epBase W }

/-- **Full W16R2 D76 `ProductionReadyL` assembly transferred to real OS-RNG (`runPMapCoins expand P`)**
via explicit named `NativeOsRngIndist` at `εzkTarget`. -/
theorem shdU1_productionReadyL_of_stmt1_and_nativeOsRng {Hdr IdealCoins : Type}
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (shape : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) IdealCoins) (epBase : IdealCoins → EpxSalt 6)
    (expand : Dig → IdealCoins) {εrng : ℕ → ℕ → ℝ≥0∞}
    (hC : CircuitIff (classifyModelP Rp) (classifyArithP Rp))
    (hc : Complete (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768) εcTarget)
    (hs : KnowledgeSound (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768) εsTarget)
    (hb : Binding (classifyModelP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768) εsTarget)
    (W : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (hRng : NativeOsRngIndist
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      expand εrng)
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
          bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (runPMapCoins expand P) (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag (fun s => epBase (expand s))).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  { circuit := hC, complete := hc, sound := hs, binding := hb,
    zk := shdU1_zkL_exec_target_nativeOsRng tag Lq hL20 key shape hw preA preB Rp embDigest bInRow
      wDigest bOutRow Pk check0 paths digest bndCheck P epBase expand W hRng hεrng,
    semantic := shdU1_semL_exec_target_nativeOsRng tag Lq hL20 key shape hw preA preB Rp embDigest bInRow
      wDigest bOutRow Pk check0 paths digest bndCheck P epBase expand W hRng hεrng }

end OpenShellU1Bridges

end ZK60.HonestShieldU1
