/-
Honest completeness of the B6b tower, part 12: the later suffix, J's whole joint tower, and J8's joint input.

* `SuffixGeoOk`, **`proveSuffix_complete`**: on a true W2 batch over an honest W2 commitment, with the suffix's public
  geometry and shaped coins, `proveSuffix` returns; the verifier's `laterChain` accepts the suffix with the returned
  terminal transcript; the suffix is one the wire reader reads back.
* `JointGeoOkJ`, **`produceJointTower_complete`**: on a keyed outer transcript, an honest J commitment, well-formed sites
  TRUE about the source and shaped coins, the honest J tower prover returns (its own final `jointVerifyX` re-check on
  the encoded bytes included).
* `switchCoins_of_J8`, `baseCoins_of_J8`: J8's coin shapes (`HonestTowerInputK.TowerCoinsOk`) give this lane's.
* `jointGeoOkJ_installed`: the geometry at the installed joint configuration, closed arithmetic.
* **`jointTowerOkK_holds`**: J8's `HonestTowerInputK.JointTowerOkK P t0 s` holds for every instance, sample and start
  transcript (no premise: every fact it needs is a hypothesis of `JointTowerOkK` itself or closed arithmetic at J).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJoint
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWire

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerJointTower

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerLater (LaterGeoOk SwitchCoinsOk TrueBatch proveLater_complete)
open ZK60.Lib.SegmentRun.JHonest.TowerBase (proveBaseLine_complete)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol (FirstSwitchOk firstSwitchOk_joint)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint
open ZK60.Lib.SegmentRun.JHonest.TowerWire
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (SitesWellFormed TowerClaimsTrue AllCanon JointTowerOkK jointCfgJ)
open private openAt afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. The later suffix -/

/-- **The public geometry of a tower's later suffix** (W2 → W3 → BASE): closed numbers at J's shapes. -/
structure SuffixGeoOk (nttLog : ℕ) (G : LaterGeo) : Prop where
  l23 : LaterGeoOk nttLog ⟨G.w2, G.w3⟩
  l34 : LaterGeoOk nttLog ⟨G.w3, G.w4⟩
  role4 : G.w4.role = .w4
  rows4 : G.w4.rows = 1
  cl : G.w2.codeLog ≤ 64 ∧ G.w3.codeLog ≤ 64 ∧ G.w4.codeLog ≤ 64

/-- **The later suffix is complete.** -/
theorem proveSuffix_complete (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (G : LaterGeo) (GS : SuffixGeoOk nttLog G)
    (w2 : Committed) (salts : ℕ → Dig) (b2 : Batch) (coins : TowerCoins)
    (C2 : SwitchCoinsOk ⟨G.w2, G.w3⟩ coins.secondSwitch) (C3 : SwitchCoinsOk ⟨G.w3, G.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk G.w4 coins.base)
    (hc : commitRows H tags G.w2 w2.source salts = some w2.oracle) (B : TrueBatch G.w2 w2.source.data b2) :
    ∃ tail ending, proveSuffix H tags nttLog G w2 b2 coins = some (tail, ending) ∧
      laterChain H tags nttLog G w2.oracle.root b2 tail = some ending ∧ TailOk G tail := by
  obtain ⟨p2, w3, b3, h2, hc3, hr2, hn2, B3⟩ :=
    proveLater_complete H tags nttLog ⟨G.w2, G.w3⟩ w2 salts b2 coins.secondSwitch GS.l23 C2 hc B
  obtain ⟨p3, w4, b4, h3, hc4, hr3, hn3, B4⟩ :=
    proveLater_complete H tags nttLog ⟨G.w3, G.w4⟩ w3 coins.secondSwitch.salts b3 coins.thirdSwitch GS.l34 C3 hc3 B3
  obtain ⟨pb, et, hb, hvb⟩ :=
    proveBaseLine_complete H tags G.w4 w4 coins.thirdSwitch.salts b4 coins.base GS.role4 GS.rows4 CB hc4 B4
  refine ⟨⟨p2, p3, pb⟩, et, ?_, ?_, laterOk_of_replay H tags nttLog _ _ _ _ _ hr2,
    laterOk_of_replay H tags nttLog _ _ _ _ _ hr3, baseOk_of_verifyBase H tags _ _ _ _ _ hvb GS.role4⟩
  · unfold proveSuffix
    simp only [Option.bind_eq_bind]
    rw [h2]
    simp only [Option.bind_some]
    rw [h3]
    simp only [Option.bind_some]
    rw [hb]
    rfl
  · unfold laterChain
    simp only [Option.bind_eq_bind]
    rw [hr2]
    simp only [Option.bind_some]
    rw [hn2, hr3]
    simp only [Option.bind_some]
    rw [hn3, hvb]

/-! ## 2. J's whole joint tower -/

/-- **The public geometry of J's joint tower**: the first rung's, the suffix's, the source code log. -/
structure JointGeoOkJ (C : JointCfg) : Prop where
  first : JointFirstGeoOk C
  suf : SuffixGeoOk C.nttLog C.geo.later
  srcCl : C.geo.src.codeLog ≤ 64

/-- **J's joint tower is complete.** On a keyed outer transcript, an honestly committed J source, well-formed sites
TRUE about the source, J's geometry and shaped coins, the honest J tower prover returns: every rung, the encoding,
and its own final `jointVerifyX` re-check on the encoded bytes. -/
theorem produceJointTower_complete (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (G : JointGeoOkJ C)
    (source : Committed) (salts : ℕ → Dig) (hc : commitRows H tags C.geo.src source.source salts = some source.oracle)
    (sites : List SiteJ) (W : SitesWellFormed C sites)
    (T : TowerClaimsTrue C.geo.src source.source.data 0 (sites.map fun c => (c.terms, c.value)))
    (coins : TowerCoins) (C1 : SwitchCoinsOk ⟨C.geo.src, C.geo.later.w2⟩ coins.firstSwitch)
    (C2 : SwitchCoinsOk ⟨C.geo.later.w2, C.geo.later.w3⟩ coins.secondSwitch)
    (C3 : SwitchCoinsOk ⟨C.geo.later.w3, C.geo.later.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk C.geo.later.w4 coins.base) (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ out, produceJointTower H tags C source sites outer coins = some out := by
  obtain ⟨trial, child, ws, tgt, ts, coeff, fp, fold, w2, pos, t3, cols, b2, hbind, hcb, hiw, hpf, hAS, hidx, hoa, hfj,
    hc2, B2⟩ := jointFirst_complete H tags C G.first source salts hc sites W T coins.firstSwitch C1 outer hk
  obtain ⟨tail, ending, hsuf, hchain, htail⟩ :=
    proveSuffix_complete H tags C.nttLog C.geo.later G.suf w2 coins.firstSwitch.salts b2 coins C2 C3 CB hc2 B2
  have hsh : source.oracle.shape = C.geo.src := (TowerColumn.commitRowsWith_rows H tags C.geo.src _ _ _ _ hc).2
  have hFirstOk := laterOk_of_firstJoint H tags C sites child ws source.oracle.root _ b2 hfj
  have hdec := decodeJoint_encode C.geo ⟨G.srcCl, G.suf.cl⟩ ⟨w2.oracle.root, fp, cols⟩ tail hFirstOk htail
  obtain ⟨ending', hver⟩ : ∃ e, jointVerifyX H tags C outer source.oracle.root sites
      (encodeJointTower ⟨w2.oracle.root, fp, cols⟩ tail) = some e :=
    ⟨_, (jointVerifyX_ok_iff H tags C outer source.oracle.root sites _ _).mpr
      ⟨_, tail, trial, child, ws, b2, ending, hdec, hbind, hfj, hchain, rfl⟩⟩
  refine ⟨(encodeJointTower ⟨w2.oracle.root, fp, cols⟩ tail, ending'), ?_⟩
  have hg : (guard (source.oracle.shape = C.geo.src ∧ C.geo.src.role = .joint ∧ sites ≠ []) : Option Unit) =
      some () := by
    rw [guard, if_pos ⟨hsh, G.first.role, W.1⟩]
    rfl
  unfold produceJointTower
  simp only [Option.bind_eq_bind]
  rw [hg]
  simp only [Option.bind_some]
  rw [hbind]
  simp only [Option.bind_some]
  rw [hcb]
  simp only [Option.bind_some]
  rw [hiw]
  simp only [Option.bind_some]
  rw [hpf]
  simp only [Option.bind_some]
  rw [hAS]
  simp only [Option.bind_some]
  rw [hidx]
  simp only [Option.bind_some]
  rw [hoa]
  simp only [Option.bind_some]
  rw [hfj]
  simp only [Option.bind_some]
  rw [hsuf]
  simp only [Option.bind_some]
  rw [hver]
  rfl

/-! ## 3. J8's coin shapes, and the geometry at J -/

theorem canon_of_all (xs : List Fp2) (h : AllCanon xs) : ∀ x ∈ xs, x.Canon := fun x hx => (canon_iff x).mp (h x hx)

/-- J8's switch-coin shapes give this lane's (a W2/W3 next rung carries U, BASE none). -/
theorem switchCoins_of_J8 (old next : Shp) (uLen : ℕ) (c : SwitchCoins)
    (hu : uLen = if next.role = .w4 then 0 else next.maskWords + next.pads)
    (h : HonestTowerInputK.SwitchCoinsOk old next uLen c) : SwitchCoinsOk ⟨old, next⟩ c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, by rw [h3, hu], fun x hx => ?_⟩
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact canon_of_all _ h4 x hx
  · exact canon_of_all _ h5 x hx
  · exact canon_of_all _ h6 x hx

/-- J8's BASE-coin shapes give this lane's. -/
theorem baseCoins_of_J8 (w4 : Shp) (c : BaseCoins) (h : HonestTowerInputK.BaseCoinsOk w4 c) :
    TowerBase.BaseCoinsOk w4 c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact canon_of_all _ h3 x hx
  · exact canon_of_all _ h4 x hx

/-- **J's joint geometry holds at the installed configuration** (closed arithmetic). -/
theorem jointGeoOkJ_installed (key : Dig) : JointGeoOkJ (InstalledProducer.attachmentCfg key 21) := by
  refine ⟨jointFirstGeoOk_installed key, ?_, ?_⟩
  · show SuffixGeoOk 21 OutWire.shield3bOutJointGeo.later
    refine ⟨⟨Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨Or.inr rfl, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    all_goals decide
  · show OutWire.shield3bOutJointGeo.src.codeLog ≤ 64
    decide

/-! ## 4. J8's joint input -/

/-- **J8's `JointTowerOkK` holds** at every shield instance, start transcript and sample: from `JointTowerOkK`'s own
hypotheses (the honest commitment `jointCommit`, well-formed sites true about it, J8's coin shapes, a keyed ending)
and the closed geometry at J, the installed joint tower prover succeeds. -/
theorem jointTowerOkK_holds (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    JointTowerOkK P t0 s := by
  intro trIn pairs census _ _ _ _ _ vo head bga cur0 slots cur1 _ src hsrc sites hW hT hC ending hk
  have hsrc' : ProverTower.commitSource P.H P.towerTags (jointCfgJ P).geo.src
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt = some src := hsrc
  unfold commitSource at hsrc'
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp hsrc'
  have hc : commitRows P.H P.towerTags (jointCfgJ P).geo.src src.source s.joint.sourceSalt = some src.oracle := by
    rw [← hoe]
    exact ho
  obtain ⟨c1, c2, c3, cb⟩ := hC
  have G := jointGeoOkJ_installed P.jointKey
  have hw2 : (jointCfgJ P).geo.later.w2.role = .w2 := rfl
  have hw3 : (jointCfgJ P).geo.later.w3.role = .w3 := rfl
  have hw4 : (jointCfgJ P).geo.later.w4.role = .w4 := rfl
  have c1' : SwitchCoinsOk ⟨(jointCfgJ P).geo.src, (jointCfgJ P).geo.later.w2⟩ s.joint.switch.firstSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw2, if_neg (by decide)]) c1
  have c2' : SwitchCoinsOk ⟨(jointCfgJ P).geo.later.w2, (jointCfgJ P).geo.later.w3⟩ s.joint.switch.secondSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw3, if_neg (by decide)]) c2
  have c3' : SwitchCoinsOk ⟨(jointCfgJ P).geo.later.w3, (jointCfgJ P).geo.later.w4⟩ s.joint.switch.thirdSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw4, if_pos rfl]) c3
  exact produceJointTower_complete P.H P.towerTags (jointCfgJ P) G src s.joint.sourceSalt hc sites hW hT s.joint.switch
    c1' c2' c3' (baseCoins_of_J8 _ _ cb) ending hk

/-! ## 5. Non-vacuity: the installed joint geometry -/

/-- Non-vacuity: the installed joint geometry at `(zero key, nttLog 21)`; failure control: past the NTT bound
(`nttLog = 0`) the geometry check fails. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig × ℕ
  premises p := p = (List.Vector.replicate 32 0, 21)
  honestAccepts p := JointGeoOkJ (InstalledProducer.attachmentCfg p.1 p.2) ∧
    ¬ JointGeoOkJ (InstalledProducer.attachmentCfg p.1 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, jointGeoOkJ_installed _, fun h => absurd h.first.ntt ?_⟩
  show ¬ OutWire.shield3bOutJointGeo.src.codeLog ≤ 0
  decide

end ZK60.Lib.SegmentRun.JHonest.TowerJointTower
