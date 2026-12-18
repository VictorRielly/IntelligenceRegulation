/-
Route (b1), piece [D], the tower half of the Level-1 data (`B1L1Base.JNativeL1DataB`), factored apart from the
endpoint half so that one constructor joins them.

* `JointCensus`, `BlkCensus`: the census fields of the joint boundary tower (`tsJ` .. `hclaimJ`) and of one `/2` block
  tower (`cdB k` .. `hclaimB k`), at a fixed first rung and tail.
* `TowData`: EVERY field of `JNativeL1DataB` except `endpoints` (the coset shift, the coset and honesty facts of the
  27 towers, the joint census and the 26 block censuses).
* **`TowData.withEp`**: a tower part and any endpoint part `JEndpointPcsData Dt E ks` give the full
  `JNativeL1DataB Dt E ks rJ restJ rB restB`; `withEp_endpoints`, `withEp_tsJ`, `withEp_buildB` (field readback, `rfl`)
  and **`withEp_view`** (its view is the endpoint view beside `TowData.view`, `rfl`).
* **`TowData.ofPrv`**: at the deployed tower parameters of the parameter library (`PrvParams.prvJointRung` /
  `prvJointTail` / `prvBlkRung` / `prvBlkTail` over ANY draw records), the coset shift is the deployed `7`
  (`PrvParams.cosetHb`) and the coset / honesty facts are the library's (`prvJoint_coset`, `prvJoint_honest`,
  `prvBlk_coset`, `prvBlk_honest`), so only the two censuses remain as inputs.
* `zkdGoodTerm` (a selected terminal whose one challenge is `2`), `JointCensus.idle`, `BlkCensus.idle`: a census with
  zero batching weights and a zero source, inhabited at EVERY rung and tail with no premise.
* **`JointCensus.pick`, `BlkCensus.pick`**: the census at a value vector: the actual census where the named
  challenge condition `good` holds, the idle census elsewhere (`pick_pos`, `pick_neg`). The idle census serves only
  value vectors at which the deployed run refuses; that every value vector outside `good` is refused (so the
  output there is constant in the input and the coins) is the refusal split's obligation, not proved here.
* `TowData.joint_law_eq`, `TowData.blk_law_eq`: each tower's deployed-view law at two inputs is equal
  (`B1L1Base.jExec54_boundaryTowerB_law_eq`, `jBlockTowerV2B_law_eq` at the tower part's own fields).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at fixed draw records of the deployed geometry the idle tower part
exists, its joint tower law is equal at two inputs; failure control (`bad_census_fails`): a block census whose
source ignores a nonzero claimed terminal breaks the claim identity.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1L1Base
import ZK60Formal.Lib.SegmentRun.JPrivacy.PrvParams

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow

open scoped BigOperators
open ZK60 ZK60.B6b ZK60.Circuit ZK60.Exec ZK60.HonestShield
open ZK60.J (blocks sites)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.Lib
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.B1Shear (basePad)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB JJointBaseData JBlkBaseData liftB padsCoinsVia
  jExec54_boundaryTowerB_law_eq jBlockTowerV2B_law_eq)
open ZK60.Lib.SegmentRun.JPrivacy.PrvParams (JointTowerDraws BlkTowerDraws RungDraws prvJointRung prvJointTail
  prvBlkRung prvBlkTail prvJoint_coset prvJoint_honest prvBlk_coset prvBlk_honest cosetHb_ne_zero)

/-! ## 1. The census parts -/

/-- **The joint boundary tower's census** (fields `tsJ` .. `hclaimJ` of `JNativeL1DataB`) at a fixed first rung and
tail. -/
structure JointCensus (Dt : Type) (rJ : JJointFirstRung) (restJ : JJointTailChain) where
  tsJ : Dt → Fin sites → SelectedTerminal
  hevalJ : ∀ d i, (tsJ d i).eval.Canon
  hokJ : ∀ d i, ChallengesOk (tsJ d i)
  hpubJ : ∀ d d', SameChallenges (tsJ d) (tsJ d')
  buildJ : Dt → (Fin sites → GF × GF) → (Fin pairFillerCount → GF) → JJointBaseData
  batWJ : Fin sites → shdP_K
  hclaimJ : ∀ fJ d m,
    (ChainAt.cons rJ restJ).claim (liftB (buildJ d m fJ)) =
      ∑ i : Fin sites, batWJ i * execTerminals shdP_U (tsJ d) m i

/-- **One `/2` block tower's census** (fields `cdB k` .. `hclaimB k` of `JNativeL1DataB`) at a fixed first rung and
tail. -/
structure BlkCensus (Dt : Type) (rB : JBlkFirstRung) (restB : JBlkTailChain) where
  cd : Fin blkTowerSites → shdP_K
  cm : Fin blkTowerSites → shdP_K
  hcm : ∀ i, cm i ≠ 0
  eval : Dt → Fin blkTowerSites → shdP_K
  build : Dt → (Fin blkTowerSites → GF × GF) → OneBlkSourceFill → JBlkBaseData
  batW : Fin blkTowerSites → shdP_K
  hclaim : ∀ fB d m,
    (ChainAt.cons rB restB).claim (liftB (build d m fB)) =
      ∑ i : Fin blkTowerSites, batW i * compactTerminals shdP_U cd cm (eval d) m i

/-! ## 2. The tower part and its join with an endpoint part -/

/-- **Every field of `JNativeL1DataB` except `endpoints`**. -/
structure TowData (Dt : Type) (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) where
  cosetHb : GF
  hCosetHb : cosetHb ≠ 0
  hcosJ : (ChainAt.cons rJ restJ).Coset (algebraMap GF shdP_K cosetHb)
  hhonJ : (ChainAt.cons rJ restJ).Honest
  J : JointCensus Dt rJ restJ
  hcosB : ∀ k, (ChainAt.cons (rB k) (restB k)).Coset (algebraMap GF shdP_K cosetHb)
  hhonB : ∀ k, (ChainAt.cons (rB k) (restB k)).Honest
  B : (k : Fin blocks) → BlkCensus Dt (rB k) (restB k)

section Join

variable {Dt : Type} {rJ : JJointFirstRung} {restJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}

/-- **The join**: a tower part and an endpoint part give the full Level-1 data. -/
def TowData.withEp {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) :
    JNativeL1DataB Dt E ks rJ restJ rB restB where
  endpoints := ep
  cosetHb := T.cosetHb
  hCosetHb := T.hCosetHb
  hcosJ := T.hcosJ
  hhonJ := T.hhonJ
  tsJ := T.J.tsJ
  hevalJ := T.J.hevalJ
  hokJ := T.J.hokJ
  hpubJ := T.J.hpubJ
  buildJ := T.J.buildJ
  batWJ := T.J.batWJ
  hclaimJ := T.J.hclaimJ
  hcosB := T.hcosB
  hhonB := T.hhonB
  cdB := fun k => (T.B k).cd
  cmB := fun k => (T.B k).cm
  hcmB := fun k => (T.B k).hcm
  evalB := fun k => (T.B k).eval
  buildB := fun k => (T.B k).build
  batWB := fun k => (T.B k).batW
  hclaimB := fun k => (T.B k).hclaim

/-- The tower half of the deployed Level-1 view (the second component of `JNativeL1DataB.view`). -/
noncomputable def TowData.view {E : JEndpointPcsSpec} (T : TowData Dt rJ restJ rB restB) (d : Dt)
    (ω : JNativeL1Coins E rJ restJ rB restB) :
    ((Fin pairFillerCount → GF) ×
        ((Fin sites → shdP_K) ×
          ((Fin rJ.fl → shdP_K) ×
            ChainAt.ViewT shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape))) ×
      ((k : Fin blocks) → OneBlkSourceFill ×
        ((Fin blkTowerSites → shdP_K) ×
          ((Fin (rB k).fl → shdP_K) ×
            ChainAt.ViewT shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape))) :=
  ((ω.2.1.1,
      (execTerminals shdP_U (T.J.tsJ d) ω.2.1.2.1,
        (ω.2.1.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (T.J.buildJ d ω.2.1.2.1 ω.2.1.1))
          (padsCoinsVia basePad rJ restJ ω.2.1.2.2)))),
    fun k =>
      ((ω.2.2 k).1,
        (compactTerminals shdP_U (T.B k).cd (T.B k).cm ((T.B k).eval d) (ω.2.2 k).2.1,
          ((ω.2.2 k).2.2.1.2,
            (ChainAt.cons (rB k) (restB k)).view (liftB ((T.B k).build d (ω.2.2 k).2.1 (ω.2.2 k).1))
              (padsCoinsVia basePad (rB k) (restB k) (ω.2.2 k).2.2)))))

theorem TowData.withEp_endpoints {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) : (T.withEp ep).endpoints = ep := rfl

theorem TowData.withEp_tsJ {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) : (T.withEp ep).tsJ = T.J.tsJ := rfl

theorem TowData.withEp_buildB {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) (k : Fin blocks) :
    (T.withEp ep).buildB k = (T.B k).build := rfl

/-- **The joined view** is the endpoint view beside the tower view. -/
theorem TowData.withEp_view {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) (d : Dt)
    (ω : JNativeL1Coins E rJ restJ rB restB) :
    (T.withEp ep).view d ω = (ep.view d ω.1, T.view d ω) := rfl

/-- The joint tower's deployed-view law is equal at two inputs, from the tower part alone. -/
theorem TowData.joint_law_eq (T : TowData Dt rJ restJ rB restB) (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (T.J.tsJ d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (T.J.buildJ d z.2.1 z.1))
              (padsCoinsVia basePad rJ restJ z.2.2)))))
      = (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (T.J.tsJ d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (T.J.buildJ d' z.2.1 z.1))
              (padsCoinsVia basePad rJ restJ z.2.2))))) :=
  jExec54_boundaryTowerB_law_eq T.cosetHb T.hCosetHb rJ restJ T.hcosJ T.hhonJ T.J.tsJ T.J.hevalJ T.J.hokJ
    T.J.hpubJ T.J.buildJ T.J.batWJ T.J.hclaimJ d d'

/-- Block `k`'s tower deployed-view law is equal at two inputs, from the tower part alone. -/
theorem TowData.blk_law_eq (T : TowData Dt rJ restJ rB restB) (k : Fin blocks) (d d' : Dt) :
    (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U (T.B k).cd (T.B k).cm ((T.B k).eval d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB ((T.B k).build d z.2.1 z.1))
              (padsCoinsVia basePad (rB k) (restB k) z.2.2)))))
      = (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U (T.B k).cd (T.B k).cm ((T.B k).eval d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB ((T.B k).build d' z.2.1 z.1))
              (padsCoinsVia basePad (rB k) (restB k) z.2.2))))) :=
  jBlockTowerV2B_law_eq T.cosetHb T.hCosetHb (rB k) (restB k) (T.hcosB k) (T.hhonB k)
    (T.B k).cd (T.B k).hcm (T.B k).eval (T.B k).build (T.B k).batW (T.B k).hclaim d d'

end Join

/-! ## 3. The deployed coset and honesty facts from the parameter library -/

/-- **The tower part at the deployed tower parameters**: the coset shift is the deployed `7` and the coset and
honesty facts are the parameter library's, at any draw records; the two censuses are the inputs. -/
noncomputable def TowData.ofPrv {Dt : Type} (dJ : JointTowerDraws) (dB : Fin blocks → BlkTowerDraws)
    (J : JointCensus Dt (prvJointRung dJ) (prvJointTail dJ))
    (B : (k : Fin blocks) → BlkCensus Dt (prvBlkRung (dB k)) (prvBlkTail (dB k))) :
    TowData Dt (prvJointRung dJ) (prvJointTail dJ) (fun k => prvBlkRung (dB k)) (fun k => prvBlkTail (dB k)) where
  cosetHb := PrvParams.cosetHb
  hCosetHb := cosetHb_ne_zero
  hcosJ := prvJoint_coset dJ
  hhonJ := prvJoint_honest dJ
  J := J
  hcosB := fun k => prvBlk_coset (dB k)
  hhonB := fun k => prvBlk_honest (dB k)
  B := B

theorem TowData.ofPrv_cosetHb {Dt : Type} (dJ : JointTowerDraws) (dB : Fin blocks → BlkTowerDraws)
    (J : JointCensus Dt (prvJointRung dJ) (prvJointTail dJ))
    (B : (k : Fin blocks) → BlkCensus Dt (prvBlkRung (dB k)) (prvBlkTail (dB k))) :
    (TowData.ofPrv dJ dB J B).cosetHb = 7 := rfl

/-! ## 4. The idle census and the per-value-vector choice -/

/-- A selected terminal whose one challenge is `2` (not `0`, not `1`) and whose evaluation is `0`. -/
def zkdGoodTerm : SelectedTerminal :=
  ⟨[], 0, [], [], ⟨Fp.ofGF (2 : GF), Fp.zero⟩, [], Fp2.zero⟩

theorem zkdGoodTerm_ok : ChallengesOk zkdGoodTerm := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [zkdGoodTerm, SelectedTerminal.challenges, List.nil_append, List.mem_singleton] at he
    subst he
    exact ⟨Fp.ofGF_canon _, Fp2.canon_zero.1⟩
  · simp only [zkdGoodTerm, SelectedTerminal.challenges, List.nil_append]
    decide

private theorem claim_cons_zero {a : FoldShape} {l : List FoldShape} {c : BaseShape}
    (r : RungAt shdP_K a (NextIdx l c)) (rest : ChainAt shdP_K l c) :
    (ChainAt.cons r rest).claim (liftB (fun (_ : Fin a.r) (_ : Fin a.n) => (0 : GF))) = 0 := by
  show rowClaim r.P.w _ = 0
  simp only [rowClaim, liftB, map_zero, mul_zero, Finset.sum_const_zero]

/-- **The idle joint census**: zero batching weights, zero source, the terminal `zkdGoodTerm` at every site. -/
noncomputable def JointCensus.idle {Dt : Type} {rJ : JJointFirstRung} {restJ : JJointTailChain} : JointCensus Dt rJ restJ where
  tsJ := fun _ _ => zkdGoodTerm
  hevalJ := fun _ _ => Fp2.canon_zero
  hokJ := fun _ _ => zkdGoodTerm_ok
  hpubJ := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  buildJ := fun _ _ _ _ _ => 0
  batWJ := 0
  hclaimJ := fun _ _ _ => by
    rw [claim_cons_zero rJ restJ]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- **The idle block census**: zero batching weights, zero source, mask coefficient `1`. -/
noncomputable def BlkCensus.idle {Dt : Type} {rB : JBlkFirstRung} {restB : JBlkTailChain} : BlkCensus Dt rB restB where
  cd := 0
  cm := 1
  hcm := fun _ => one_ne_zero
  eval := 0
  build := fun _ _ _ _ _ => 0
  batW := 0
  hclaim := fun _ _ _ => by
    rw [claim_cons_zero rB restB]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- **The joint census at a value vector**: the actual census where `good` holds, the idle census elsewhere. -/
noncomputable def JointCensus.pick {Dt : Type} {rJ : JJointFirstRung} {restJ : JJointTailChain}
    (good : Prop) (act : good → JointCensus Dt rJ restJ) : JointCensus Dt rJ restJ :=
  @dite _ good (Classical.propDecidable good) act (fun _ => JointCensus.idle)

theorem JointCensus.pick_pos {Dt : Type} {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {good : Prop} (act : good → JointCensus Dt rJ restJ) (h : good) : JointCensus.pick good act = act h := by
  unfold JointCensus.pick
  rw [dite_eq_left h]

theorem JointCensus.pick_neg {Dt : Type} {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {good : Prop} (act : good → JointCensus Dt rJ restJ) (h : ¬ good) :
    JointCensus.pick good act = JointCensus.idle := by
  unfold JointCensus.pick
  rw [dite_eq_right h]

/-- **A block census at a value vector**: the actual census where `good` holds, the idle census elsewhere. -/
noncomputable def BlkCensus.pick {Dt : Type} {rB : JBlkFirstRung} {restB : JBlkTailChain}
    (good : Prop) (act : good → BlkCensus Dt rB restB) : BlkCensus Dt rB restB :=
  @dite _ good (Classical.propDecidable good) act (fun _ => BlkCensus.idle)

theorem BlkCensus.pick_pos {Dt : Type} {rB : JBlkFirstRung} {restB : JBlkTailChain}
    {good : Prop} (act : good → BlkCensus Dt rB restB) (h : good) : BlkCensus.pick good act = act h := by
  unfold BlkCensus.pick
  rw [dite_eq_left h]

theorem BlkCensus.pick_neg {Dt : Type} {rB : JBlkFirstRung} {restB : JBlkTailChain}
    {good : Prop} (act : good → BlkCensus Dt rB restB) (h : ¬ good) :
    BlkCensus.pick good act = BlkCensus.idle := by
  unfold BlkCensus.pick
  rw [dite_eq_right h]

/-! ## 5. Non-vacuity -/

/-- Zero draws of one rung. -/
noncomputable def zkdRungDraws (a : Rung) : RungDraws a :=
  ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩

/-- Fixed joint draw records (all scalars `0`, claim weights `1`). -/
noncomputable def zkdFixJ : JointTowerDraws :=
  ⟨zkdRungDraws _, zkdRungDraws _, zkdRungDraws _, fun _ _ => 1, fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- Fixed block draw records (all scalars `0`, claim weights `1`). -/
noncomputable def zkdFixB : BlkTowerDraws :=
  ⟨zkdRungDraws _, zkdRungDraws _, zkdRungDraws _, fun _ _ => 1, fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- The idle tower part at the fixed draw records. -/
noncomputable def zkdFixTow : TowData Bool (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)
    (fun _ => prvBlkRung zkdFixB) (fun _ => prvBlkTail zkdFixB) :=
  TowData.ofPrv zkdFixJ (fun _ => zkdFixB) JointCensus.idle (fun _ => BlkCensus.idle)

/-- The first block site. -/
def zkdSite0 : Fin blkTowerSites := ⟨0, by decide⟩

/-- **Failure control**: a block census whose source is zero cannot carry a nonzero claimed terminal (site `0`
weighted `1`, `cd = cm = 1`, evaluation `1`, zero mask pair): the claim identity fails. -/
theorem bad_census_fails (rB : JBlkFirstRung) (restB : JBlkTailChain) (fB : OneBlkSourceFill) :
    ¬ ((ChainAt.cons rB restB).claim (liftB ((fun (_ : Bool) (_ : Fin blkTowerSites → GF × GF)
        (_ : OneBlkSourceFill) (_ : Fin firstRungV2.foldShape.r) (_ : Fin firstRungV2.foldShape.n) => (0 : GF))
        true 0 fB)) =
      ∑ i : Fin blkTowerSites, (fun j : Fin blkTowerSites => if j = zkdSite0 then (1 : shdP_K) else 0) i *
        compactTerminals (F := GF) shdP_U 1 1 (fun _ => 1) 0 i) := by
  intro h
  rw [claim_cons_zero rB restB] at h
  have hterm : ∀ i : Fin blkTowerSites,
      (fun j : Fin blkTowerSites => if j = zkdSite0 then (1 : shdP_K) else 0) i *
        compactTerminals (F := GF) shdP_U 1 1 (fun _ => 1) 0 i = if i = zkdSite0 then 1 else 0 := by
    intro i
    simp only [compactTerminals, ZK60.J.compactTerminal, ZK60.Hiding.fp2, Pi.one_apply, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero, add_zero, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq' Finset.univ zkdSite0
    (fun _ => (1 : shdP_K)), ite_eq_left (Finset.mem_univ _)] at h
  exact zero_ne_one h

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    (ChainAt.cons (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)).Coset (algebraMap GF shdP_K zkdFixTow.cosetHb) ∧
    zkdFixTow.cosetHb = 7
  honestAccepts _ :=
    ((PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (zkdFixTow.J.tsJ false) z.2.1,
            (z.2.2.1.2, (ChainAt.cons (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)).view
              (liftB (zkdFixTow.J.buildJ false z.2.1 z.1))
              (padsCoinsVia basePad (prvJointRung zkdFixJ) (prvJointTail zkdFixJ) z.2.2)))))
      = (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (zkdFixTow.J.tsJ true) z.2.1,
            (z.2.2.1.2, (ChainAt.cons (prvJointRung zkdFixJ) (prvJointTail zkdFixJ)).view
              (liftB (zkdFixTow.J.buildJ true z.2.1 z.1))
              (padsCoinsVia basePad (prvJointRung zkdFixJ) (prvJointTail zkdFixJ) z.2.2)))))) ∧
    ∀ fB : OneBlkSourceFill, ¬ ((ChainAt.cons (prvBlkRung zkdFixB) (prvBlkTail zkdFixB)).claim
      (liftB ((fun (_ : Bool) (_ : Fin blkTowerSites → GF × GF)
        (_ : OneBlkSourceFill) (_ : Fin firstRungV2.foldShape.r) (_ : Fin firstRungV2.foldShape.n) => (0 : GF))
        true 0 fB)) =
      ∑ i : Fin blkTowerSites, (fun j : Fin blkTowerSites => if j = zkdSite0 then (1 : shdP_K) else 0) i *
        compactTerminals (F := GF) shdP_U 1 1 (fun _ => 1) 0 i)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨zkdFixTow.hcosJ, rfl⟩, zkdFixTow.joint_law_eq false true,
    fun fB => bad_census_fails (prvBlkRung zkdFixB) (prvBlkTail zkdFixB) fB⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow
