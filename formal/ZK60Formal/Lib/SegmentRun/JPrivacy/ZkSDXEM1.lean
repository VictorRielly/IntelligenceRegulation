/-
Route (b1), D110, piece [D]: **the empty-input branch of `ZkSAsm.DPartA`** (scope: EMPTY_BRANCH_ONLY,
typed-data transport). For ANY piece-[B] input `B : ZkSAInst.BPartA ..` and `hX : ¬ Nonempty (JAdmInput R)`,
`emptyDPartA B hX : ZkSAsm.DPartA .. B`, built through `ZkSDAsm.dPartA_of` at the exact field types.

Every Level-1 and Level-2 field is genuine existing canonical data that is TOTAL over the input domain; the branch
condition `hX` is used in exactly one place, `hdecomp_some`, whose quantified admissible input `x` cannot exist.

* Draw readers: `jdOf`, `bdOf` are the constant fixed draw records `ZkSDTow.zkdFixJ` / `zkdFixB`; `hdOf` is the
  deployed host reader `ZkSD2Asm.hdOfAt B` (read from the answers, no admissible input needed).
* `D1 := (emSide ..).D1 emEpF` (`ZkSDAsm.TowSide.idle` joined by `TowData.ofAst`): the deployed coset shift `7`, the
  library's coset and honesty facts of all 27 towers (`astJoint_coset`, `astJoint_honest`, `astBlk_coset`,
  `astBlk_honest`), the idle censuses (`zkdGoodTerm` terminals, mask coefficient `1`, zero batching weights; every
  claim identity proved). Endpoints `emEp R vd`: the deployed fallback endpoint data `SolB1DTokenTotal.idleToken`
  (audited fixture token weights over the actual token map `y ↦ y.val`) and `SolB1DGlobalParts.idleAH` (the actual
  `admRunS` A/H template `fixtureInputData` / `fixtureOutputData` reindexed by `reindexPcs`). `epTot_empty`: in this
  branch these ARE the final-instance endpoint family `ZkSD2TIn.epTot B hdom hsh hPins` (no new data).
* `D2 W v vd s := ZkSD2Pub.segIdle ..`: the deployed fallback segment (`hd`/`hdc` from `shdP_L2_slot_bounds`,
  `c = 1` with `hc`, `ρ = 0`, `θ = 0`, `P = pubIdleP s` with `hy`/`hsum`/`hpad` from `shdP_M_pub_facts`, `hW`, `hm`,
  `hmF`, `w = segMaskW s`, `hlay` proved; `f = 0`, `T = 0` with `hf`/`hstd`/`hterm`/`hsumH` proved for every input).
* `build`: the fixed refusal `(none, .error ())` (`emRefused`).
* Reusable domain-substitution helpers: `pcsStdReindex`, `epReindex`, `l1Reindex`, `segReindex` (every static field
  copied, every input function composed, views `rfl`), `adm_isEmpty`, `admElim`.

Scope: this module never claims `hX` at `admRunS` (`nonVacuity_scope`: `admRunS` HAS an admissible input, so this
constructor cannot be the REAL `admRunS` final `Dp` witness) and does not touch the nonempty `hdecomp`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty-branch Level-1 data and endpoint data, instantiated at the
INHABITED verdict class `AdmissibleFor admRunS 0` (`fixtureInput`), satisfy the Level-1 and endpoint hiding laws at
every pair of inputs: the components are total, not built on emptiness. Controls: `nonVacuity_scope` (the branch
premise is false at `admRunS`), `nonVacuity_discriminates` (the fixed receipt is a refusal: no statement, an error).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Asm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEM1

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB jNativeL1B_law_eq)
open ZK60.Lib.SegmentRun.JPrivacy.B1Witness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm (DPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow (zkdFixJ zkdFixB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide dPartA_of)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub (segIdle pubIdleP)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (hdOfAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal (nativeTokenTotal nativeEndpointsTotal idleToken)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (NativeAH idleAH nativeAH_total reindexPcs)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (fixtureInput)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ (admRunS admTokS admTokS_admissible)

/-! ## 1. Domain substitution (reusable) -/

section Reindex

/-- Domain substitution for one standard PCS table: every public matrix and hiding hypothesis is kept, the data
function is composed with `g`. -/
def pcsStdReindex {F K D D' : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {T : PcsTableSpec} {k : ℕ}
    (d : PcsStdData F K D T k) (g : D' → D) : PcsStdData F K D' T k where
  E := d.E
  ω := d.ω
  d e := d.d (g e)
  hab := d.hab
  hp := d.hp
  hE := d.hE

theorem pcsStdReindex_view {F K D D' : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {T : PcsTableSpec}
    {k : ℕ} (d : PcsStdData F K D T k) (g : D' → D) (e : D') (c : PcsStdCoins F T) :
    (pcsStdReindex d g).view e c = d.view (g e) c := rfl

/-- Domain substitution for the five endpoint PCS tables. -/
noncomputable def epReindex {D D' : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : JEndpointPcsData D E ks) (g : D' → D) : JEndpointPcsData D' E ks :=
  ⟨pcsStdReindex d.te g, reindexPcs d.inAH g, reindexPcs d.outAH g⟩

theorem epReindex_view {D D' : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : JEndpointPcsData D E ks) (g : D' → D) (e : D') (c : JEndpointPcsCoins E) :
    (epReindex d g).view e c = d.view (g e) c := rfl

/-- Domain substitution for the deployed Level-1 data: the coset shift, the coset / honesty facts, the nonzero mask
coefficients and every batching weight are kept; every input function and input-indexed claim is composed with
`g`. -/
noncomputable def l1Reindex {D D' : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (d : JNativeL1DataB D E ks rJ restJ rB restB) (g : D' → D) : JNativeL1DataB D' E ks rJ restJ rB restB where
  endpoints := epReindex d.endpoints g
  cosetHb := d.cosetHb
  hCosetHb := d.hCosetHb
  hcosJ := d.hcosJ
  hhonJ := d.hhonJ
  tsJ e := d.tsJ (g e)
  hevalJ e := d.hevalJ (g e)
  hokJ e := d.hokJ (g e)
  hpubJ e e' := d.hpubJ (g e) (g e')
  buildJ e := d.buildJ (g e)
  batWJ := d.batWJ
  hclaimJ fJ e m := d.hclaimJ fJ (g e) m
  hcosB := d.hcosB
  hhonB := d.hhonB
  cdB := d.cdB
  cmB := d.cmB
  hcmB := d.hcmB
  evalB k e := d.evalB k (g e)
  buildB k e := d.buildB k (g e)
  batWB := d.batWB
  hclaimB k fB e m := d.hclaimB k fB (g e) m

theorem l1Reindex_view {D D' : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (d : JNativeL1DataB D E ks rJ restJ rB restB) (g : D' → D) (e : D')
    (ω : JNativeL1Coins E rJ restJ rB restB) :
    (l1Reindex d g).view e ω = d.view (g e) ω := rfl

/-- Domain substitution for one segment's Level-2 data: every static layout / challenge / opening field is kept
(`hd hdc c hc ρ θ P hm hmF hy hsum hW hpad w hlay`, and `T`); `f` and its claims are composed with `g`. -/
def segReindex {F K D D' Ω₁ V₁ : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    {X₁ : D → Ω₁ → V₁} {ns : ℕ} {kind : Fin ns → ZK60.Exec.Slot.W16R2.Kind} {hosts : Fin ns → List (Fin ns × K)}
    {U : K} {κ : F} {S : SegL2Spec ns} {qOpen : ℕ}
    (d : ShdSegL2Data F K D Ω₁ V₁ X₁ kind hosts U κ S qOpen) (g : D' → D) :
    ShdSegL2Data F K D' Ω₁ V₁ (fun e => X₁ (g e)) kind hosts U κ S qOpen where
  hd := d.hd
  hdc := d.hdc
  c := d.c
  hc := d.hc
  ρ := d.ρ
  f e := d.f (g e)
  hf e := d.hf (g e)
  hstd e := d.hstd (g e)
  T := d.T
  hterm e := d.hterm (g e)
  hsumH e := d.hsumH (g e)
  θ := d.θ
  P := d.P
  hm := d.hm
  hmF := d.hmF
  hy := d.hy
  hsum := d.hsum
  hW := d.hW
  hpad := d.hpad
  w := d.w
  hlay := d.hlay

theorem segReindex_view {F K D D' Ω₁ V₁ : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    {X₁ : D → Ω₁ → V₁} {ns : ℕ} {kind : Fin ns → ZK60.Exec.Slot.W16R2.Kind} {hosts : Fin ns → List (Fin ns × K)}
    {U : K} {κ : F} {S : SegL2Spec ns} {qOpen : ℕ}
    (d : ShdSegL2Data F K D Ω₁ V₁ X₁ kind hosts U κ S qOpen) (g : D' → D) (e : D') (ω₁ : Ω₁)
    (ω₂ : SegL2Coins F K S) :
    (segReindex d g).view e ω₁ ω₂ = d.view (g e) ω₁ ω₂ := rfl

/-- With no admissible input, every verdict class is empty. -/
theorem adm_isEmpty {R : ClassifyRunPublicP shieldS0} (hX : ¬ Nonempty (JAdmInput R)) (vd : ℕ) :
    IsEmpty (AdmissibleFor R vd) :=
  ⟨fun y => hX ⟨⟨y.1, by rw [y.2]; rfl⟩⟩⟩

/-- The map out of an empty verdict class (for `epReindex` / `l1Reindex` / `segReindex` along it). -/
def admElim {R : ClassifyRunPublicP shieldS0} (hX : ¬ Nonempty (JAdmInput R)) (vd : ℕ) {α : Type}
    (y : AdmissibleFor R vd) : α :=
  ((adm_isEmpty hX vd).false y).elim

end Reindex

/-! ## 2. The empty-branch components (total over every input domain) -/

section Parts

/-- The fallback endpoint data the deployed endpoint family uses without an admissible input. -/
noncomputable def emEp (R : ClassifyRunPublicP shieldS0) (vd : ℕ) :
    JEndpointPcsData (AdmissibleFor R vd) jInstalledEpSpec astKs :=
  ⟨(idleToken R vd).data, (idleAH R vd).input, (idleAH R vd).output⟩

/-- The endpoint family over any answer-vector family. -/
noncomputable def emEpF (Vs : Unit → Type) (R : ClassifyRunPublicP shieldS0) :
    (W : Unit) → Vs W → (vd : ℕ) → JEndpointPcsData (AdmissibleFor R vd) jInstalledEpSpec astKs :=
  fun _ _ vd => emEp R vd

/-- The tower side: the idle censuses at the constant fixed draw records. -/
noncomputable def emSide (Vs : Unit → Type) (R : ClassifyRunPublicP shieldS0) : TowSide Vs (AdmissibleFor R) :=
  TowSide.idle (fun _ _ => zkdFixJ) (fun _ _ _ => zkdFixB)

/-- The fixed refusal receipt. -/
def emRefused (Hdr : Type) : Option (ClsStmt Hdr) × Except Unit JFrames := (none, .error ())

theorem emSide_jdOf (Vs : Unit → Type) (R : ClassifyRunPublicP shieldS0) (W : Unit) (v : Vs W) :
    (emSide Vs R).jdOf W v = zkdFixJ := rfl

theorem emSide_bdOf (Vs : Unit → Type) (R : ClassifyRunPublicP shieldS0) (W : Unit) (v : Vs W) (k : Fin blocks) :
    (emSide Vs R).bdOf W v k = zkdFixB := rfl

/-- Without an admissible input the deployed total token data are the fallback token data. -/
theorem tokenTotal_empty {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (vd : ℕ) (hX : ¬ Nonempty (JAdmInput R)) :
    nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd = idleToken R vd := by
  unfold nativeTokenTotal
  rw [dite_eq_right hX]

/-- Without an admissible input the deployed total A/H data are the fallback A/H data. -/
theorem ahTotal_empty {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (vd : ℕ) (hX : ¬ Nonempty (JAdmInput R)) :
    nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd = idleAH R vd := by
  unfold nativeAH_total
  rw [dite_eq_right hX]

/-- **Without an admissible input the deployed total endpoint family IS `emEp`.** -/
theorem endpointsTotal_empty {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (vd : ℕ) (hX : ¬ Nonempty (JAdmInput R)) :
    nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd = emEp R vd := by
  unfold nativeEndpointsTotal
  rw [tokenTotal_empty hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd hX,
    ahTotal_empty hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd hX]
  rfl

end Parts

/-! ## 3. The empty-branch `DPartA` -/

section Main

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The empty-input branch of piece [D]**: for ANY `B` and no admissible input, a `DPartA` at exactly its field
types. Only `hdecomp_some` uses `hX` (its quantified admissible input `x` cannot exist). -/
noncomputable def emptyDPartA
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hX : ¬ Nonempty (JAdmInput R)) :
    DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB B :=
  dPartA_of B (emSide (fun W => Fin (B.FM W).k → Dig) R) (hdOfAt B) (emEpF (fun W => Fin (B.FM W).k → Dig) R)
    (fun W v _vd s => segIdle s (astHostCoeffs (hdOfAt B W v)) _ _ _ _)
    (fun _ _ _ _ => emRefused Hdr)
    (fun _ _ _ x _ _ => absurd ⟨x⟩ hX)

variable (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hX : ¬ Nonempty (JAdmInput R))

theorem emptyDPartA_jdOf (W : Unit) (v : Fin (B.FM W).k → Dig) : (emptyDPartA B hX).jdOf W v = zkdFixJ := rfl

theorem emptyDPartA_bdOf (W : Unit) (v : Fin (B.FM W).k → Dig) (k : Fin blocks) :
    (emptyDPartA B hX).bdOf W v k = zkdFixB := rfl

theorem emptyDPartA_hdOf (W : Unit) (v : Fin (B.FM W).k → Dig) : (emptyDPartA B hX).hdOf W v = hdOfAt B W v := rfl

theorem emptyDPartA_endpoints (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    ((emptyDPartA B hX).D1 W v vd).endpoints = emEp R vd := rfl

theorem emptyDPartA_cosetHb (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    ((emptyDPartA B hX).D1 W v vd).cosetHb = 7 := rfl

theorem emptyDPartA_batWJ (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    ((emptyDPartA B hX).D1 W v vd).batWJ = 0 := rfl

theorem emptyDPartA_D2_c (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) (s : Fin 28) :
    ((emptyDPartA B hX).D2 W v vd s).c = fun _ => 1 := rfl

theorem emptyDPartA_D2_P (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) (s : Fin 28) :
    ((emptyDPartA B hX).D2 W v vd s).P = pubIdleP s := rfl

theorem emptyDPartA_build (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
    (p : (JNativeL1View jInstalledEpSpec astKs (astJointRung ((emptyDPartA B hX).jdOf W v))
        (fun k => astBlkRung ((emptyDPartA B hX).bdOf W v k)) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s))) × JTowerSaltCoins) :
    (emptyDPartA B hX).build W v vd p = (none, .error ()) := rfl

/-- **In this branch the endpoints are the final-instance endpoint family `epTot`** (at any public `hdom`, `hsh`,
`hPins`): the empty branch adds no endpoint data of its own. -/
theorem epTot_empty (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hPins : JConfigPinsS R cfg)
    (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    epTot B hdom hsh hPins W v vd = ((emptyDPartA B hX).D1 W v vd).endpoints := by
  unfold epTot
  exact endpointsTotal_empty hL20 R hR hWeights hIn hOut hPins.hV cfg hdom hsh dBase rJ tJ rB tB _ vd hX

end Main

/-! ## 4. Non-vacuity (EMPTY_BRANCH_ONLY component data at an INHABITED domain) -/

section NonVac

/-- The empty-branch Level-1 data over the verdict class `vd` of `admRunS`. -/
noncomputable def emD1Adm (vd : ℕ) :
    JNativeL1DataB (AdmissibleFor admRunS vd) jInstalledEpSpec astKs (astJointRung zkdFixJ) (astJointTail zkdFixJ)
      (fun _ => astBlkRung zkdFixB) (fun _ => astBlkTail zkdFixB) :=
  (emSide (fun _ => Unit) admRunS).D1 (emEpF (fun _ => Unit) admRunS) () () vd

/-- Premise: the component domain is INHABITED (an actual admissible input of `admRunS`). Honest: the empty-branch
Level-1 data and endpoint data satisfy the Level-1 and endpoint hiding laws at every pair of inputs. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises vd := Nonempty (AdmissibleFor admRunS vd)
  honestAccepts vd := ∀ y y' : AdmissibleFor admRunS vd,
    (PMF.uniformOfFintype (JNativeL1Coins jInstalledEpSpec (astJointRung zkdFixJ) (astJointTail zkdFixJ)
        (fun _ => astBlkRung zkdFixB) (fun _ => astBlkTail zkdFixB))).map ((emD1Adm vd).view y)
      = (PMF.uniformOfFintype (JNativeL1Coins jInstalledEpSpec (astJointRung zkdFixJ) (astJointTail zkdFixJ)
        (fun _ => astBlkRung zkdFixB) (fun _ => astBlkTail zkdFixB))).map ((emD1Adm vd).view y') ∧
    (PMF.uniformOfFintype (JEndpointPcsCoins jInstalledEpSpec)).map ((emEp admRunS vd).view y)
      = (PMF.uniformOfFintype (JEndpointPcsCoins jInstalledEpSpec)).map ((emEp admRunS vd).view y')

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), ⟨fixtureInput⟩, fun y y' =>
    ⟨jNativeL1B_law_eq (emD1Adm 0) y y', jEndpointPcs_law_eq (emEp admRunS 0) y y'⟩⟩

/-- **Scope control**: `admRunS` HAS an admissible input, so the branch premise `hX` is FALSE there and
`emptyDPartA` cannot serve as the REAL `admRunS` final `Dp` witness. -/
theorem nonVacuity_scope : ¬ ¬ Nonempty (JAdmInput admRunS) :=
  fun h => h ⟨⟨admTokS, by rw [admTokS_admissible]; rfl⟩⟩

/-- The receipt-shape check the fixed receipt fails: a statement and a frame list. -/
def emAccepted {Hdr : Type} (o : Option (ClsStmt Hdr) × Except Unit JFrames) : Prop :=
  o.1.isSome = true ∧ ∃ fr, o.2 = .ok fr

/-- **Failure control**: the fixed receipt of the empty branch is a refusal (no statement, an error). -/
theorem nonVacuity_discriminates (Hdr : Type) : ¬ emAccepted (emRefused Hdr) := by
  rintro ⟨h, _⟩
  exact Bool.false_ne_true h

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEM1
