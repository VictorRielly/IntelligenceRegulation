/-
Route (b1), D110: exact `PProg.res` evaluation lemmas, `Fp`/`Fp2` canonicality and tower-oracle
column opening helpers, exact `RetainedFrontier.packCandidate` totality/length/payload-injectivity
theorems, and zero-query pure wire encoder injectivity for Profile J v2 frames and towers.

Used jointly by `B1ShapeIndep` (whole-run `.isOk` independence), `B1FSModel` (visible-point
determinism from emitted frames), and `B1ExpSpec` (unopened leaf salt independence).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1RunProg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1PackRes

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Circuit (GF gP)
open ZK60.HonestOpen (Table MTable)
open ZK60.HonestClassify (WProver WHonest honestW)
open ZK60.B6b.TowerExec (Shp Trans LaterGeo JointGeo Col Opened LaterP BaseCol BaseP LaterTail FoldP
  FirstGeo OldCol FirstRungP canon towerMagic dbl shrink)
open ZK60.ProtocolClassify (ClsHdrW abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData physicalRows sourceRowsOkWith encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns sortedUnique_exact sibling_eq_xor)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInWireGeomOk jInWirePrefix jInWireLimit
  inEnvelope validateStageWireShape)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit jOutWireGeomOk jOutWirePrefix jOutWireLimit
  encodeInstalledJOut)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth jLeafSalt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2TowerTags jV2StageTranscript)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre eiPost ebPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open private Records Nodes compareNode sortedUnique sibling missingSiblings nativeTake nativeDig rdPosition
  node rdRecord packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private geometry plainRecord foldBytes wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire
open private encBody encFold encLater encBase from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private stepCoefficients transmitted qpAdd from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold

/-! ## 1. Exact `PProg.res` Evaluation Lemmas -/

section ResLemmas

private theorem ptLen_andThen_ret {Q D α β : Type} {p : PProg Q D α} {f : α → β} {n : ℕ}
    (hp : p.PtLen n) : (p.andThen fun a => .ret (f a)).PtLen n :=
  (Nat.add_zero n) ▸ PProg.PtLen.andThen hp fun _ => rfl

theorem scProveFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (active : Bool) (strat : WProver n) (t : Tr),
      (scProveFixedProg Lq hL20 key n active strat t).PtLen (2 * n)
  | 0, _, _, _ => rfl
  | n + 1, active, strat, t => by
    unfold scProveFixedProg
    rw [show 2 * (n + 1) = 1 + (1 + 2 * n) by omega]
    exact PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key t scLabel (by decide) _) fun t1 =>
      PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key t1) fun r =>
        ptLen_andThen_ret (scProveFixedProg_ptLen Lq hL20 key n active (strat.2 r.1) r.2)

theorem foldRoundsFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ∀ (n : ℕ) (s : RoundState), (foldRoundsFixedProg Lq hL20 tk k u eps n s).PtLen (2 * n)
  | 0, _ => rfl
  | n + 1, s => by
    unfold foldRoundsFixedProg
    rw [show 2 * (n + 1) = 1 + (1 + 2 * n) by omega]
    exact PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 tk.key s.tr _ (by decide +kernel) _) fun t1 =>
      PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t1) fun r =>
        ptLen_andThen_ret (foldRoundsFixedProg_ptLen Lq hL20 tk k u eps n _)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem trChallengeFp2Keyed_res (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (trChallengeFp2Keyed Lq h47 key t).res H v base =
      (challengeFp2Of (v base), ⟨v base, t.counter + 1, key⟩) := rfl

private theorem u64_add_one_ofNat (c : UInt64) (m : ℕ) :
    c + 1 + UInt64.ofNat m = c + UInt64.ofNat (m + 1) := by
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
  omega

theorem trSqueezeVecKeyed_res (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (t : Tr) (base : ℕ),
      (trSqueezeVecKeyed Lq h47 key n t).res H v base =
        ((List.range n).map (fun k => v (base + k)),
          if n = 0 then t else ⟨v (base + n - 1), t.counter + UInt64.ofNat n, key⟩)
  | 0, t, base => by simp [trSqueezeVecKeyed, PProg.res]
  | n + 1, t, base => by
    unfold trSqueezeVecKeyed
    rw [PProg.res_andThen H v _ _ 1 base (trSqueezeKeyed_ptLen Lq h47 key t)]
    have h1 : (trSqueezeKeyed Lq h47 key t).res H v base = (v base, ⟨v base, t.counter + 1, key⟩) := rfl
    rw [h1, PProg.res_andThen H v _ _ n (base + 1) (trSqueezeVecKeyed_ptLen Lq h47 key n _)]
    rw [trSqueezeVecKeyed_res Lq h47 key H v n _ (base + 1)]
    dsimp only [PProg.res]
    apply Prod.ext
    · dsimp only
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      exact congrArg (v base :: ·) (List.map_congr_left fun k _ => by
        simp only [Function.comp_apply]; congr 1; omega)
    · dsimp only
      cases n with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hidx : base + 1 + (m + 1) - 1 = base + (m + 1 + 1) - 1 := by omega
        rw [hidx, u64_add_one_ofNat]

theorem trChallengeFp2VecKeyed_res (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (t : Tr) (base : ℕ),
      (trChallengeFp2VecKeyed Lq h47 key n t).res H v base =
        ((List.range n).map (fun k => challengeFp2Of (v (base + k))),
          if n = 0 then t else ⟨v (base + n - 1), t.counter + UInt64.ofNat n, key⟩)
  | 0, t, base => by simp [trChallengeFp2VecKeyed, PProg.res]
  | n + 1, t, base => by
    unfold trChallengeFp2VecKeyed
    rw [PProg.res_andThen H v _ _ 1 base (trChallengeFp2Keyed_ptLen Lq h47 key t)]
    rw [trChallengeFp2Keyed_res Lq h47 key t H v base]
    rw [PProg.res_andThen H v _ _ n (base + 1) (trChallengeFp2VecKeyed_ptLen Lq h47 key n _)]
    rw [trChallengeFp2VecKeyed_res Lq h47 key H v n _ (base + 1)]
    dsimp only [PProg.res]
    apply Prod.ext
    · dsimp only
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      exact congrArg (challengeFp2Of (v base) :: ·) (List.map_congr_left fun k _ => by
        simp only [Function.comp_apply]; congr 2; omega)
    · dsimp only
      cases n with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hidx : base + 1 + (m + 1) - 1 = base + (m + 1 + 1) - 1 := by omega
        rw [hidx, u64_add_one_ofNat]

theorem trAbsOpsFixedProg_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (t : Tr) (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64) (base : ℕ),
      (trAbsOpsFixedProg Lq hL20 tk t ops hlab).res H v base =
        if ops = [] then t else ⟨v (base + ops.length - 1), t.counter, tk.key⟩
  | t, [], _, base => rfl
  | t, (l, d) :: rest, hlab, base => by
    unfold trAbsOpsFixedProg
    rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key t l _ d)]
    rw [trAbsorbKeyed_res Lq hL20 tk.key t l _ d H v base]
    rw [trAbsOpsFixedProg_res Lq hL20 tk H v _ rest _ (base + 1)]
    cases rest with
    | nil =>
      simp only [↓reduceIte, List.cons_ne_nil, List.length_singleton, Nat.add_sub_cancel]
    | cons p ps =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
      have hidx : base + 1 + (ps.length + 1) - 1 = base + (ps.length + 1 + 1) - 1 := by omega
      rw [hidx]

theorem trAbsorbVecsFixed_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (vs : List (List Fp2)) (t : Tr) (base : ℕ),
      (trAbsorbVecsFixed Lq hL20 key n vs t).res H v base =
        if n = 0 then t else ⟨v (base + n - 1), t.counter, key⟩
  | 0, _, t, _ => rfl
  | n + 1, vs, t, base => by
    unfold trAbsorbVecsFixed
    rw [PProg.res_andThen H v _ _ 1 base (trAbsorbFp2Keyed_ptLen Lq hL20 key t pcsVecLabel _ _)]
    rw [trAbsorbFp2Keyed_res Lq hL20 key t pcsVecLabel _ _ H v base]
    rw [trAbsorbVecsFixed_res Lq hL20 key H v n vs.tail _ (base + 1)]
    cases n with
    | zero => simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hidx : base + 1 + (m + 1) - 1 = base + (m + 1 + 1) - 1 := by omega
      rw [hidx]

theorem posTagKeyed_res (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (posTagKeyed Lq h47 key t).res H v base = posTagOfVJ v base := by
  unfold posTagKeyed posTagOfVJ
  rw [PProg.res_andThen H v _ _ 1 base (trChallengeFp2Keyed_ptLen Lq h47 key t)]
  rw [trChallengeFp2Keyed_res Lq h47 key t H v base]
  rw [PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen Lq h47 key _)]
  rw [trChallengeFp2Keyed_res Lq h47 key _ H v (base + 1)]
  rfl

theorem chIdxFixedProg_res (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let m := (n + 3) / 4
    (chIdxFixedProg Lq h47 tk n bound t).res H v base =
      (decodeChIdx bound n ((List.range m).map (fun k => v (base + k))),
        if m = 0 then t else ⟨v (base + m - 1), t.counter + UInt64.ofNat m, tk.key⟩) := by
  intro m
  unfold chIdxFixedProg
  rw [PProg.res_andThen H v _ _ m base (trSqueezeVecKeyed_ptLen Lq h47 tk.key m t)]
  rw [trSqueezeVecKeyed_res Lq h47 tk.key H v m t base]
  rfl

theorem commitTableFixedProg_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (T : Table) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (commitTableFixedProg Lq hL20 cs tid T).res H v base = levelsOfV v (jTreeDepth tid) base :=
  saltedMerkleFixedProg_res_eq Lq (by omega) jV2StageTag (jTreeDepth tid) _ _ _ H v base

theorem commitTowerTreeFixedProg_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (uW : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let tr := levelsOfV v (jTreeDepth tid) base
    let enc := (physicalRows s uW src).map fun r => encodeCoeffRow s r.1 r.2
    (commitTowerTreeFixedProg Lq hL20 cs tid s uW src salts).res H v base =
      ⟨s, tr.getRoot, enc, salts, merkleLevelsToArrays tr⟩ := by
  intro tr enc
  unfold commitTowerTreeFixedProg
  rw [PProg.res_andThen H v _ _ (2 ^ jTreeDepth tid + (2 ^ jTreeDepth tid - 1)) base
      (saltedMerkleFixedProg_ptLen Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _)]
  rw [saltedMerkleFixedProg_res_eq Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _ H v base]
  rfl

theorem jHdrFixedProg_res (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (jHdrFixedProg Lq hL20 domain w hdom hsh inRoot verdict).res H v base =
      ⟨v (base + 6), 0, some jV2StageTranscript⟩ := by
  unfold jHdrFixedProg
  dsimp only [PProg.res]
  rw [trAbsOpsFixedProg_res Lq hL20 .stage H v _ (jHdrTailOps w inRoot verdict) _ base]
  rfl

/-- A sumcheck strategy whose round polynomials have length `d + 1` and canonical words at every canonical challenge. -/
def WLenCanon (d : ℕ) : (n : ℕ) → WProver n → Prop
  | 0, _ => True
  | n + 1, p => p.1.length = d + 1 ∧ (∀ a ∈ p.1, a.Canon) ∧ ∀ r : Fp2, r.Canon → WLenCanon d n (p.2 r)

theorem wLenCanon_of_whonest {K : Type} [Field K] [Algebra GF K] (U : K) (d : ℕ) :
    ∀ (n : ℕ) (p : WProver n) (f : (Fin n → K) → K), WHonest U d n p f → WLenCanon d n p
  | 0, _, _, _ => trivial
  | n + 1, _, _, hp => ⟨hp.1, hp.2.1, fun r hr => wLenCanon_of_whonest U d n _ _ (hp.2.2.2 r hr)⟩

theorem scProveFixedProg_res_shape (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (active : Bool) (strat : WProver n) (t : Tr) (base : ℕ),
      let r := (scProveFixedProg Lq hL20 key n active strat t).res H v base
      r.1.length = n ∧
      r.2.1 = (List.range n).map (fun k => challengeFp2Of (v (base + 2 * k + 1))) ∧
      r.2.2 = (if n = 0 then t else ⟨v (base + 2 * n - 1), t.counter + UInt64.ofNat n, key⟩) ∧
      ∀ d, active = true → WLenCanon d n strat →
        ∀ rd ∈ r.1, rd.length = d + 1 ∧ ∀ a ∈ rd, a.Canon
  | 0, _, _, t, _ => ⟨rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | n + 1, active, strat, t, base => by
    dsimp only
    unfold scProveFixedProg
    rw [PProg.res_andThen H v _ _ 1 base (trAbsorbFp2Keyed_ptLen Lq hL20 key t scLabel _ _)]
    rw [trAbsorbFp2Keyed_res Lq hL20 key t scLabel _ _ H v base]
    rw [PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _)]
    rw [trChallengeFp2Keyed_res Lq (by omega) key _ H v (base + 1)]
    rw [PProg.res_andThen H v _ _ (2 * n) (base + 1 + 1)
        (scProveFixedProg_ptLen Lq hL20 key n active _ _)]
    have ih := scProveFixedProg_res_shape Lq hL20 key H v n active
      (strat.2 (challengeFp2Of (v (base + 1)))) ⟨v (base + 1), t.counter + 1, key⟩ (base + 1 + 1)
    dsimp only [PProg.res] at ih ⊢
    refine ⟨by simp only [List.length_cons, ih.1], ?_, ?_, ?_⟩
    · rw [ih.2.1, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply]; congr 2; omega
    · rw [ih.2.2.1]
      cases n with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h1 : base + 1 = base + 2 * 1 - 1 := by omega
        rw [h1]; rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hidx : base + 1 + 1 + 2 * (m + 1) - 1 = base + 2 * (m + 1 + 1) - 1 := by omega
        rw [hidx, u64_add_one_ofNat]
    · intro d hact hw rd hrd
      rw [ite_eq_left hact] at hrd
      rcases List.mem_cons.mp hrd with rfl | hmem
      · exact ⟨hw.1, hw.2.1⟩
      · exact ih.2.2.2 d hact (hw.2.2 _ (canon_challengeFp2Of _)) rd hmem

theorem drawsFixedProg_res_tr (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (n : ℕ) (t : Tr)
    (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((drawsFixedProg Lq hL20 tk n t label hlab target gens).res H v base).2.2.2 =
      ⟨v (base + 1 + 2 * n), t.counter + UInt64.ofNat (1 + 2 * n), tk.key⟩ := by
  unfold drawsFixedProg
  rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key t label hlab _)]
  rw [trAbsorbKeyed_res Lq hL20 tk.key t label hlab _ H v base]
  rw [PProg.res_andThen H v _ _ (1 + 2 * n) (base + 1) (trChallengeFp2VecKeyed_ptLen Lq (by omega) tk.key (1 + 2 * n) _)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) tk.key H v (1 + 2 * n) _ (base + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, PProg.res]
  have hidx : base + 1 + (1 + 2 * n) - 1 = base + 1 + 2 * n := by omega
  rw [hidx]

end ResLemmas

/-! ## 2. `Fp`/`Fp2` Canonicality & Tower Oracle Column Opening -/

section CanonAndTower

theorem fp_new_lt (x : UInt64) : (Fp.new x).v.toNat < P64.toNat := by
  unfold Fp.new
  split_ifs with h
  · have hge : P64.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp h
    have hlt : x.toNat < 2 ^ 64 := x.toNat_lt
    have hp : P64.toNat = 18446744069414584321 := P64_toNat
    have hsub : (x - P64).toNat = x.toNat - P64.toNat := UInt64.toNat_sub_of_le x P64 h
    rw [hsub]; omega
  · exact Nat.lt_of_not_ge (fun hle => h (UInt64.le_iff_toNat_le.mpr hle))

theorem fp_add_lt (a b : Fp) : (a.add b).v.toNat < P64.toNat :=
  fp_new_lt _

theorem fp_mul_lt (a b : Fp) : (a.mul b).v.toNat < P64.toNat :=
  fp_new_lt _

theorem fp_sub_lt {a b : Fp} (ha : a.v.toNat < P64.toNat) (hb : b.v.toNat < P64.toNat) :
    (a.sub b).v.toNat < P64.toNat := by
  unfold Fp.sub
  dsimp only
  have hp : P64.toNat = 18446744069414584321 := P64_toNat
  have heps : EPS.toNat = 4294967295 := EPS_toNat
  split_ifs with h
  · have hlt : a.v.toNat < b.v.toNat := UInt64.lt_iff_toNat_lt.mp h
    have h1 : (a.v - b.v).toNat = 2 ^ 64 + a.v.toNat - b.v.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - b.v.toNat + a.v.toNat) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]; omega
    have hge : EPS ≤ a.v - b.v := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ hge, h1]; omega
  · have hle : b.v ≤ a.v := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)))
    rw [UInt64.toNat_sub_of_le _ _ hle]; omega

theorem fp_neg_lt {a : Fp} (ha : a.v.toNat < P64.toNat) : (a.neg).v.toNat < P64.toNat := by
  unfold Fp.neg
  split_ifs with h
  · exact ha
  · have hne : a.v.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp h0)
    have hle : a.v ≤ P64 := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt ha)
    rw [UInt64.toNat_sub_of_le _ _ hle]; omega

theorem fp2_canon_iff (x : Fp2) : canon x = true ↔ x.c0.v.toNat < P64.toNat ∧ x.c1.v.toNat < P64.toNat := by
  simp [canon]

theorem fp2_add_canon (a b : Fp2) : canon (a.add b) = true :=
  (fp2_canon_iff _).mpr ⟨fp_add_lt _ _, fp_add_lt _ _⟩

theorem fp2_mul_canon (a b : Fp2) : canon (a.mul b) = true :=
  (fp2_canon_iff _).mpr ⟨fp_add_lt _ _, fp_add_lt _ _⟩

theorem fp2_sub_canon {a b : Fp2} (ha : canon a = true) (hb : canon b = true) : canon (a.sub b) = true := by
  obtain ⟨ha0, ha1⟩ := (fp2_canon_iff a).mp ha
  obtain ⟨hb0, hb1⟩ := (fp2_canon_iff b).mp hb
  exact (fp2_canon_iff _).mpr ⟨fp_sub_lt ha0 hb0, fp_sub_lt ha1 hb1⟩

theorem fp2_zero_canon : canon Fp2.zero = true := by decide

theorem canon_fromBase {x : Fp} (hx : x.v.toNat < P64.toNat) : canon (Fp2.fromBase x) = true :=
  (fp2_canon_iff _).mpr ⟨hx, show (0 : ℕ) < P64.toNat by decide⟩

theorem fp2_dbl_canon (x : Fp2) : canon (dbl x) = true :=
  fp2_add_canon x x

theorem fp2_canon_of_Canon {x : Fp2} (hx : x.Canon) : canon x = true := by
  have hp : P64.toNat = gP := by decide
  exact (fp2_canon_iff x).mpr ⟨hp.symm ▸ hx.1, hp.symm ▸ hx.2⟩

theorem shrink_length_canon (xs : List Fp2) (r : Fp2) :
    (shrink xs r).length = xs.length / 2 ∧ ∀ y ∈ shrink xs r, canon y = true := by
  unfold shrink
  refine ⟨by simp only [List.length_zipWith, List.length_take, List.length_drop]; omega, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [List.getElem_zipWith]
  exact fp2_add_canon _ _

theorem foldRoundsFixedProg_res_shape (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag)
    (k : ℕ) (u : List Fp2) (eps : Fp2) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (s : RoundState) (base : ℕ),
      let r := (foldRoundsFixedProg Lq hL20 tk k u eps n s).res H v base
      r.1.length = n ∧
      (∀ w ∈ r.1, canon w.1 = true ∧ canon w.2 = true) ∧
      r.2.point = s.point ++ (List.range n).map (fun j => challengeFp2Of (v (base + 2 * j + 1))) ∧
      r.2.tr = (if n = 0 then s.tr else ⟨v (base + 2 * n - 1), s.tr.counter + UInt64.ofNat n, tk.key⟩) ∧
      r.2.data.length = s.data.length / 2 ^ n ∧
      r.2.pads.length = s.pads.length / 2 ^ n ∧
      r.2.coeff.length = s.coeff.length / 2 ^ n ∧
      (n ≠ 0 → (∀ x ∈ r.2.data, canon x = true) ∧ (∀ x ∈ r.2.pads, canon x = true) ∧ (∀ x ∈ r.2.coeff, canon x = true))
  | 0, s, _ => ⟨rfl, (fun _ h => by cases h), by simp [foldRoundsFixedProg, PProg.res], rfl,
      by simp [foldRoundsFixedProg, PProg.res], by simp [foldRoundsFixedProg, PProg.res],
      by simp [foldRoundsFixedProg, PProg.res], fun h => absurd rfl h⟩
  | n + 1, s, base => by
    dsimp only
    unfold foldRoundsFixedProg
    have hlab : (ascii "b6b-source-fold-round").length ≤ 64 := by decide +kernel
    rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key s.tr _ hlab _)]
    rw [trAbsorbKeyed_res Lq hL20 tk.key s.tr _ hlab _ H v base]
    rw [PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _)]
    rw [trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 1)]
    rw [PProg.res_andThen H v _ _ (2 * n) (base + 1 + 1) (foldRoundsFixedProg_ptLen Lq hL20 tk k u eps n _)]
    let words := transmitted (stepCoefficients k u eps s)
    let r1 := challengeFp2Of (v (base + 1))
    let t2 : Tr := ⟨v (base + 1), s.tr.counter + 1, tk.key⟩
    let lin := (s.sum.sub (dbl words.1)).sub words.2
    let target := words.1.add (r1.mul (lin.add (r1.mul words.2)))
    let next : RoundState := ⟨s.point ++ [r1], target, t2, shrink s.coeff r1, shrink s.data r1, shrink s.pads r1⟩
    have ih := foldRoundsFixedProg_res_shape Lq hL20 tk k u eps H v n next (base + 1 + 1)
    dsimp only [next, target, lin, t2, r1, words, PProg.res] at ih ⊢
    have hsc := shrink_length_canon s.coeff (challengeFp2Of (v (base + 1)))
    have hsd := shrink_length_canon s.data (challengeFp2Of (v (base + 1)))
    have hsp := shrink_length_canon s.pads (challengeFp2Of (v (base + 1)))
    have hwC : canon (transmitted (stepCoefficients k u eps s)).1 = true ∧
        canon (transmitted (stepCoefficients k u eps s)).2 = true := by
      unfold transmitted stepCoefficients qpAdd
      exact ⟨fp2_add_canon _ _, fp2_add_canon _ _⟩
    refine ⟨by simp only [List.length_cons, ih.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hwC
      · exact ih.2.1 w hmem
    · rw [ih.2.2.1, List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.singleton_append]
      exact congrArg (s.point ++ ·) <|
        congrArg₂ List.cons rfl
          (List.map_congr_left fun j _ => by simp only [Function.comp_apply]; congr 2; omega)
    · rw [ih.2.2.2.1]
      cases n with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h1 : base + 1 = base + 2 * 1 - 1 := by omega
        rw [h1]; rfl
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hidx : base + 1 + 1 + 2 * (m + 1) - 1 = base + 2 * (m + 1 + 1) - 1 := by omega
        rw [hidx, u64_add_one_ofNat]
    · rw [ih.2.2.2.2.1, hsd.1, Nat.div_div_eq_div_mul, pow_succ']
    · rw [ih.2.2.2.2.2.1, hsp.1, Nat.div_div_eq_div_mul, pow_succ']
    · rw [ih.2.2.2.2.2.2.1, hsc.1, Nat.div_div_eq_div_mul, pow_succ']
    · intro _
      cases n with
      | zero => exact ⟨hsd.2, hsp.2, hsc.2⟩
      | succ m => exact ih.2.2.2.2.2.2.2 (Nat.succ_ne_zero m)

theorem merkleLevelsToArrays_levelsOfV_length (v : ℕ → Dig) :
    ∀ (d base : ℕ), (merkleLevelsToArrays (levelsOfV v d base)).length = d + 1
  | 0, _ => rfl
  | d + 1, base => by
    have hcons : merkleLevelsToArrays (levelsOfV v (d + 1) base) =
        (Array.ofFn fun j : Fin (2 ^ (d + 1)) => v (base + j.val)) ::
          merkleLevelsToArrays (levelsOfV v d (base + 2 ^ (d + 1))) := rfl
    rw [hcons, List.length_cons, merkleLevelsToArrays_levelsOfV_length v d (base + 2 ^ (d + 1))]

theorem merkleLevelsToArrays_levelsOfV_size (v : ℕ → Dig) :
    ∀ (d base i : ℕ) (hi : i < d + 1),
      ((merkleLevelsToArrays (levelsOfV v d base))[i]'(by
        rw [merkleLevelsToArrays_levelsOfV_length]; exact hi)).size = 2 ^ (d - i)
  | 0, base, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | d + 1, base, 0, _ => by
    have hcons : merkleLevelsToArrays (levelsOfV v (d + 1) base) =
        (Array.ofFn fun j : Fin (2 ^ (d + 1)) => v (base + j.val)) ::
          merkleLevelsToArrays (levelsOfV v d (base + 2 ^ (d + 1))) := rfl
    simp only [hcons, List.getElem_cons_zero, Array.size_ofFn, Nat.sub_zero]
  | d + 1, base, m + 1, hi => by
    have hcons : merkleLevelsToArrays (levelsOfV v (d + 1) base) =
        (Array.ofFn fun j : Fin (2 ^ (d + 1)) => v (base + j.val)) ::
          merkleLevelsToArrays (levelsOfV v d (base + 2 ^ (d + 1))) := rfl
    simp only [hcons, List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
    exact merkleLevelsToArrays_levelsOfV_size v d (base + 2 ^ (d + 1)) m (by omega)

/-- `ProverCommit.opening` on any `OracleData` whose `.tree = merkleLevelsToArrays (levelsOfV v d base)`
and `d = data.shape.codeLog` ALWAYS succeeds at `pos < 2 ^ d` and returns a path of length `d` depending ONLY on `v`! -/
theorem proverCommit_opening_levelsOfV (s : Shp) (root : Dig) (rows : List (Array Fp))
    (salts : ℕ → Dig) (v : ℕ → Dig) (base : ℕ) (pos : ℕ) (hpos : pos < 2 ^ s.codeLog) :
    ∃ path : List Dig,
      path.length = s.codeLog ∧
      ProverCommit.opening ⟨s, root, rows, salts, merkleLevelsToArrays (levelsOfV v s.codeLog base)⟩ pos =
        some ⟨rows.map (fun row => vget row pos), salts pos, path⟩ := by
  have hdom : pos < s.domain := hpos
  set tree := merkleLevelsToArrays (levelsOfV v s.codeLog base)
  have htreeLen : tree.length = s.codeLog + 1 := merkleLevelsToArrays_levelsOfV_length v s.codeLog base
  have htake : (tree.take s.codeLog).length = s.codeLog := by
    rw [List.length_take, htreeLen]; omega
  have hall : ∀ x ∈ (tree.take s.codeLog).zipIdx,
      ∃ d : Dig, x.1[if (pos / 2 ^ x.2) % 2 = 0 then pos / 2 ^ x.2 + 1 else pos / 2 ^ x.2 - 1]? = some d := by
    intro ⟨lv, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hilt : i < s.codeLog := by
      by_contra hge
      rw [List.getElem?_eq_none (by rw [htake]; omega)] at hmem
      cases hmem
    have hiltT : i < tree.length := by rw [htreeLen]; omega
    have hlv : lv = tree[i]'hiltT := by
      rw [List.getElem?_take_of_lt hilt, List.getElem?_eq_getElem hiltT] at hmem
      exact (Option.some.inj hmem).symm
    have hsz : lv.size = 2 ^ (s.codeLog - i) := by
      rw [hlv]; exact merkleLevelsToArrays_levelsOfV_size v s.codeLog base i (by omega)
    have hq : pos / 2 ^ i < 2 ^ (s.codeLog - i) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hpos
    have hev : ∃ m, 2 ^ (s.codeLog - i) = 2 * m := by
      obtain ⟨k, hk⟩ : ∃ k, s.codeLog - i = k + 1 := ⟨s.codeLog - i - 1, by omega⟩
      exact ⟨2 ^ k, by rw [hk, pow_succ']⟩
    have hidx : (if (pos / 2 ^ i) % 2 = 0 then pos / 2 ^ i + 1 else pos / 2 ^ i - 1) < lv.size := by
      rw [hsz]
      obtain ⟨m, hm⟩ := hev
      rw [hm] at hq ⊢
      generalize pos / 2 ^ i = q at hq ⊢
      split_ifs with h0 <;> omega
    exact ⟨lv[if (pos / 2 ^ i) % 2 = 0 then pos / 2 ^ i + 1 else pos / 2 ^ i - 1]'hidx,
      Array.getElem?_eq_getElem hidx⟩
  have hmapM : ∀ (xs : List (Array Dig × ℕ)) (f : Array Dig × ℕ → Option Dig),
      (∀ x ∈ xs, ∃ d, f x = some d) → ∃ ys : List Dig, xs.mapM f = some ys ∧ ys.length = xs.length := by
    intro xs f h
    induction xs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons x rest ih =>
      obtain ⟨d, hd⟩ := h x List.mem_cons_self
      obtain ⟨ys, hys, hlen⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨d :: ys, by simp [List.mapM_cons, hd, hys], by simp [hlen]⟩
  obtain ⟨path, hpath, hplen⟩ := hmapM _ _ hall
  refine ⟨path, by rw [hplen, List.length_zipIdx, htake], ?_⟩
  unfold ProverCommit.opening
  simp only [Bind.bind, Pure.pure, guard, hdom, ↓reduceIte, Option.bind_some, hpath]

end CanonAndTower

/-! ## 3. Exact `packCandidate` Totality, Length Formula, and Payload Injectivity -/

section PackCandidate

private instance : Std.TransCmp compareNode where
  eq_swap {a b} := by
    unfold compareNode
    have hsw : compare b.1 a.1 = (compare a.1 b.1).swap := Std.OrientedCmp.eq_swap
    rw [hsw]
    cases compare a.1 b.1
    · rfl
    · exact Std.OrientedCmp.eq_swap (cmp := (compare : ℕ → ℕ → Ordering))
    · rfl
  isLE_trans {a b c} h1 h2 := by
    unfold compareNode at h1 h2 ⊢
    cases hab : compare a.1 b.1 <;> cases hbc : compare b.1 c.1 <;> simp [hab, hbc] at h1 h2 ⊢
    · rw [Std.TransCmp.lt_trans hab hbc]; rfl
    · rw [Std.TransCmp.lt_of_lt_of_eq hab hbc]; rfl
    · rw [Std.TransCmp.lt_of_eq_of_lt hab hbc]; rfl
    · rw [Std.TransCmp.eq_trans hab hbc]; exact Std.TransCmp.isLE_trans h1 h2

private instance : Std.LawfulEqCmp compareNode where
  eq_of_compare {a b} h := by
    unfold compareNode at h
    cases h1 : compare a.1 b.1
    · rw [h1] at h; cases h
    · rw [h1] at h; dsimp only at h
      exact Prod.ext (Std.LawfulEqCmp.eq_of_compare h1) (Std.LawfulEqCmp.eq_of_compare h)
    · rw [h1] at h; cases h

/-- Pure frontier digest count at depth `d` for a sorted unique position set `sel`. -/
def frontierCount : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | d + 1, sel => (missingSiblings sel).length + frontierCount d (sortedUnique (sel.map (· / 2)))

/-- Encoded record bytes `(pos, payload, path)` matching `rdRecord`. -/
def encRec (x : ℕ × List UInt8 × List Dig) : List UInt8 :=
  le64 (UInt64.ofNat x.1) ++ x.2.1 ++ x.2.2.flatMap (fun d => d.toList)

theorem encRec_length (x : ℕ × List UInt8 × List Dig) :
    (encRec x).length = 8 + x.2.1.length + 32 * x.2.2.length := by
  unfold encRec
  have hflat : ∀ ds : List Dig, (ds.flatMap (fun d => d.toList)).length = 32 * ds.length := fun ds => by
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      rw [List.flatMap_cons, List.length_append, d.toList_length, ih, List.length_cons]; omega
  rw [List.length_append, List.length_append, le64_length, hflat]

theorem encColumn_eq_encRec (c : Block.Column) :
    encColumn c = encRec (c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path) := by
  unfold encColumn encRec; simp only [List.append_assoc]

theorem plainRecord_eq_encRec (pos : ℕ) (col : Col) :
    plainRecord pos col = encRec (pos, col.words.flatMap Fp.toBytes ++ col.salt.toList, col.path) := by
  unfold plainRecord encRec; simp only [List.append_assoc]

private theorem nativeTake_app (bs rest : List UInt8) :
    nativeTake bs.length (bs ++ rest) = .ok (bs, rest) := by
  unfold nativeTake rdBytes
  split_ifs with h
  · simp_all
  · simp_all

private theorem nativeDig_app (d : Dig) (rest : List UInt8) :
    nativeDig (d.toList ++ rest) = .ok (d, rest) := by
  unfold nativeDig
  have h := nativeTake_app d.toList rest
  rw [d.toList_length] at h
  rw [Rd.bnd_of_ok h]
  simp [digOf?_toList, Rd.ret]

private theorem rdMany_nativeDig_app : ∀ (ds : List Dig) (rest : List UInt8),
    rdMany nativeDig ds.length (ds.flatMap (fun d => d.toList) ++ rest) = .ok (ds, rest)
  | [], rest => rfl
  | d :: ds, rest => by
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany, Rd.bnd_of_ok (nativeDig_app d _),
      Rd.bnd_of_ok (rdMany_nativeDig_app ds rest)]
    rfl

private theorem rdPosition_app (D : Columns) (i : ℕ) (hi : i < 2 ^ D.depth) (hd : D.depth ≤ 64)
    (rest : List UInt8) :
    rdPosition D (le64 (UInt64.ofNat i) ++ rest) = .ok (i, rest) := by
  have h64 : i < 2 ^ 64 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hd)
  have ht := nativeTake_app (le64 (UInt64.ofNat i)) rest
  rw [le64_length] at ht
  unfold rdPosition
  rw [Rd.bnd_of_ok ht, leNat_le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64,
    Rd.bnd_of_ok (Rd.guard_enc _ (by omega))]
  rfl

private theorem rdRecord_app (D : Columns) (hd : D.depth ≤ 64) (x : ℕ × List UInt8 × List Dig)
    (hi : x.1 < 2 ^ D.depth) (hp : x.2.1.length = 8 * D.rows + 32) (hpa : x.2.2.length = D.depth)
    (rest : List UInt8) :
    rdRecord D (encRec x ++ rest) = .ok (x, rest) := by
  unfold rdRecord encRec
  rw [List.append_assoc, List.append_assoc, Rd.bnd_of_ok (rdPosition_app D x.1 hi hd _)]
  have h1 := nativeTake_app x.2.1 (x.2.2.flatMap (fun d => d.toList) ++ rest)
  rw [hp] at h1
  rw [Rd.bnd_of_ok h1]
  have h2 := rdMany_nativeDig_app x.2.2 rest
  rw [hpa] at h2
  rw [Rd.bnd_of_ok h2]
  rfl

private theorem rdMany_rdRecord_app (D : Columns) (hd : D.depth ≤ 64) :
    ∀ (xs : List (ℕ × List UInt8 × List Dig)) (rest : List UInt8),
      (∀ x ∈ xs, x.1 < 2 ^ D.depth ∧ x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth) →
      rdMany (rdRecord D) xs.length (xs.flatMap encRec ++ rest) = .ok (xs, rest)
  | [], rest, _ => rfl
  | x :: xs, rest, hall => by
    have hx := hall x List.mem_cons_self
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany,
      Rd.bnd_of_ok (rdRecord_app D hd x hx.1 hx.2.1 hx.2.2 _),
      Rd.bnd_of_ok (rdMany_rdRecord_app D hd xs rest (fun y hy => hall y (List.mem_cons_of_mem _ hy)))]
    rfl

private theorem treeMap_get?_insertIfNew {α β : Type} {cmp : α → α → Ordering}
    [DecidableEq α] [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (t : Std.TreeMap α β cmp) (k a : α) (v : β) :
    (t.insertIfNew k v).get? a = if k = a ∧ ¬ k ∈ t then some v else t.get? a := by
  change (t.insertIfNew k v)[a]? = _
  rw [Std.TreeMap.getElem?_insertIfNew]
  have heq : (cmp k a = .eq) ↔ (k = a) := Std.LawfulEqCmp.compare_eq_iff_eq
  simp only [heq, Std.TreeMap.get?_eq_getElem?]

private theorem payloads_get?_mem (items : List (ℕ × List UInt8 × List Dig)) :
    ∀ (acc : Records) (i : ℕ),
      (∃ data, acc.get? i = some data) ∨ (∃ x ∈ items, x.1 = i) →
      ∃ data, (items.foldl (fun (table : Records) (x : ℕ × List UInt8 × List Dig) => table.insertIfNew x.1 x.2.1) acc).get? i = some data
  | acc, i, h => by
    induction items generalizing acc with
    | nil =>
      rcases h with h1 | ⟨_, hm, _⟩
      · exact h1
      · cases hm
    | cons x rest ih =>
      simp only [List.foldl_cons]
      refine ih (acc.insertIfNew x.1 x.2.1) ?_
      rcases h with ⟨d, hd⟩ | ⟨y, hy, rfl⟩
      · left
        rw [treeMap_get?_insertIfNew]
        split_ifs
        · exact ⟨x.2.1, rfl⟩
        · exact ⟨d, hd⟩
      · rcases List.mem_cons.mp hy with hxy | hmem
        · subst hxy
          left
          rw [treeMap_get?_insertIfNew]
          by_cases hc : y.1 ∈ acc
          · rw [ite_eq_right (fun h => h.2 hc)]
            obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((Std.TreeMap.isSome_getElem?_iff_mem (t := acc) (a := y.1)).mpr hc)
            exact ⟨d, hd⟩
          · rw [ite_eq_left ⟨rfl, hc⟩]; exact ⟨y.2.1, rfl⟩
        · exact Or.inr ⟨y, hmem, rfl⟩

private theorem payloads_get?_eq_of_consistent (items : List (ℕ × List UInt8 × List Dig)) :
    ∀ (acc : Records) (i : ℕ) (data : List UInt8),
      (∀ d, acc.get? i = some d → d = data) →
      (∀ x ∈ items, x.1 = i → x.2.1 = data) →
      ∀ d, (items.foldl (fun (table : Records) (x : ℕ × List UInt8 × List Dig) => table.insertIfNew x.1 x.2.1) acc).get? i = some d →
      d = data := by
  induction items with
  | nil => intro acc i data hacc _ d hd; exact hacc d hd
  | cons x rest ih =>
    intro acc i data hacc hitems d hd
    simp only [List.foldl_cons] at hd
    refine ih (acc.insertIfNew x.1 x.2.1) i data ?_ (fun y hy => hitems y (List.mem_cons_of_mem _ hy)) d hd
    intro d' hd'
    rw [treeMap_get?_insertIfNew] at hd'
    split_ifs at hd' with h
    · exact (Option.some.inj hd').symm.trans (hitems x List.mem_cons_self h.1)
    · exact hacc d' hd'

private theorem siblings_insert_zipIdx (pos : ℕ) (path : List Dig) :
    ∀ (acc : Nodes) (start : ℕ) (lvl : ℕ) (nd : ℕ),
      (∃ d, acc.get? (lvl, nd) = some d) ∨ (start ≤ lvl ∧ lvl - start < path.length ∧ nd = sibling (pos / 2 ^ lvl)) →
      ∃ d, ((path.zipIdx start).foldl (fun (t : Nodes) (p : Dig × ℕ) =>
        t.insertIfNew (p.2, sibling (pos / 2 ^ p.2)) p.1) acc).get? (lvl, nd) = some d := by
  induction path with
  | nil =>
    intro acc start lvl nd h
    rcases h with h1 | ⟨_, hlt, _⟩
    · exact h1
    · simp at hlt
  | cons dig rest ih =>
    intro acc start lvl nd h
    simp only [List.zipIdx_cons, List.foldl_cons]
    refine ih (acc.insertIfNew (start, sibling (pos / 2 ^ start)) dig) (start + 1) lvl nd ?_
    rcases h with ⟨d, hd⟩ | ⟨hle, hlt, hnd⟩
    · left
      rw [treeMap_get?_insertIfNew]
      split_ifs
      · exact ⟨dig, rfl⟩
      · exact ⟨d, hd⟩
    · by_cases hsl : start = lvl
      · subst hsl
        left
        have heq : (start, sibling (pos / 2 ^ start)) = (start, nd) := Prod.ext rfl hnd.symm
        rw [treeMap_get?_insertIfNew]
        by_cases hc : (start, sibling (pos / 2 ^ start)) ∈ acc
        · rw [ite_eq_right (fun h => h.2 hc)]
          rw [heq] at hc
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((Std.TreeMap.isSome_getElem?_iff_mem (t := acc) (a := (start, nd))).mpr hc)
          exact ⟨d, hd⟩
        · rw [ite_eq_left ⟨heq, hc⟩]; exact ⟨dig, rfl⟩
      · right; simp only [List.length_cons] at hlt; exact ⟨by omega, by omega, hnd⟩

private theorem siblings_get?_mem (depth : ℕ) (items : List (ℕ × List UInt8 × List Dig))
    (hpa : ∀ x ∈ items, x.2.2.length = depth) :
    ∀ (acc : Nodes) (lvl nd : ℕ),
      (∃ d, acc.get? (lvl, nd) = some d) ∨ (lvl < depth ∧ ∃ x ∈ items, nd = sibling (x.1 / 2 ^ lvl)) →
      ∃ d, (items.foldl (fun (tree : Nodes) (x : ℕ × List UInt8 × List Dig) =>
        (x.2.2.zipIdx).foldl (fun t (d, level) => t.insertIfNew (level, sibling (x.1 / 2 ^ level)) d) tree) acc).get? (lvl, nd) = some d := by
  induction items with
  | nil =>
    intro acc lvl nd h
    rcases h with h1 | ⟨_, _, hm, _⟩
    · exact h1
    · cases hm
  | cons x rest ih =>
    intro acc lvl nd h
    simp only [List.foldl_cons]
    refine ih (fun y hy => hpa y (List.mem_cons_of_mem _ hy)) _ lvl nd ?_
    rcases h with hacc | ⟨hlvl, y, hy, hnd⟩
    · left; exact siblings_insert_zipIdx x.1 x.2.2 acc 0 lvl nd (Or.inl hacc)
    · rcases List.mem_cons.mp hy with hxy | hmem
      · subst hxy
        left
        have hlen := hpa y List.mem_cons_self
        exact siblings_insert_zipIdx y.1 y.2.2 acc 0 lvl nd (Or.inr ⟨Nat.zero_le _, by omega, hnd⟩)
      · exact Or.inr ⟨hlvl, y, hmem, hnd⟩

private theorem sibling_involutive (i : ℕ) : sibling (sibling i) = i := by
  unfold sibling
  split_ifs with h1 h2 h2 <;> omega

private theorem div_pow_succ_eq (x k : ℕ) : x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- Exact totality, length formula, and prefix decomposition of `packCandidate` on well-shaped column records. -/
theorem packCandidate_ok_of_items (D : Columns) (size : ℕ)
    (hlim : jOutColumnsLimit D.count D.rows D.depth = .ok size)
    (items : List (ℕ × List UInt8 × List Dig))
    (hlen : items.length = D.count)
    (hwell : ∀ x ∈ items, x.1 < 2 ^ D.depth ∧ x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth) :
    let positions := items.map Prod.fst
    let selected := sortedUnique positions
    let payloads : Records := items.foldl (fun table (i, data, _) => table.insertIfNew i data) ∅
    ∃ cols : List (List UInt8), ∃ frontBytes : List UInt8,
      cols.length = selected.length ∧
      (∀ c ∈ cols, c.length = 8 * D.rows + 32) ∧
      (∀ k (hk : k < selected.length) (hk' : k < cols.length), payloads.get? selected[k] = some cols[k]) ∧
      frontBytes.length = 32 * frontierCount D.depth selected ∧
      packCandidate D (items.flatMap encRec) =
        .ok (positions.flatMap (le64 ∘ UInt64.ofNat) ++ cols.flatten ++ frontBytes) := by
  intro positions selected payloads
  have ⟨hdepth30, hsize⟩ : D.depth ≤ 30 ∧ size = D.count * (8 + (D.rows * 8 + 32) + 32 * D.depth) := by
    unfold jOutColumnsLimit at hlim
    dsimp only at hlim
    split_ifs at hlim
    exact ⟨by omega, (Except.ok.inj hlim).symm⟩
  have hflatLen : (items.flatMap encRec).length = size := by
    have haux : ∀ xs : List (ℕ × List UInt8 × List Dig),
        (∀ x ∈ xs, x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth) →
        (xs.flatMap encRec).length = xs.length * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hall
        have hx := hall x List.mem_cons_self
        rw [List.flatMap_cons, List.length_append, encRec_length, hx.1, hx.2,
          ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)), List.length_cons]
        ring
    rw [haux items (fun x hx => ⟨(hwell x hx).2.1, (hwell x hx).2.2⟩), hlen, hsize]
    ring
  have hrd := rdMany_rdRecord_app D (by omega) items [] hwell
  rw [List.append_nil, hlen] at hrd
  -- Payloads lookup for every `i ∈ selected`
  have hpay_all : ∀ i ∈ selected, ∃ data, payloads.get? i = some data ∧ data.length = 8 * D.rows + 32 := by
    intro i hi
    have him : i ∈ positions := (sortedUnique_exact positions).2 i |>.mp hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp him
    obtain ⟨data, hdata⟩ := payloads_get?_mem items ∅ x.1 (Or.inr ⟨x, hx, rfl⟩)
    have hlen_d : ∀ (xs : List (ℕ × List UInt8 × List Dig)) (acc : Records),
        (∀ k d, acc.get? k = some d → d.length = 8 * D.rows + 32) →
        (∀ y ∈ xs, y.2.1.length = 8 * D.rows + 32) →
        ∀ k d, (xs.foldl (fun (t : Records) (y : ℕ × List UInt8 × List Dig) => t.insertIfNew y.1 y.2.1) acc).get? k = some d →
        d.length = 8 * D.rows + 32 := by
      intro xs; induction xs with
      | nil => intro acc hacc _ k d hd; exact hacc k d hd
      | cons y ys ih =>
        intro acc hacc hys k d hd
        simp only [List.foldl_cons] at hd
        refine ih (acc.insertIfNew y.1 y.2.1) ?_ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) k d hd
        intro k' d' hd'
        rw [treeMap_get?_insertIfNew] at hd'
        split_ifs at hd' with hc
        · rw [← Option.some.inj hd']; exact hys y List.mem_cons_self
        · exact hacc k' d' hd'
    exact ⟨data, hdata, hlen_d items ∅ (fun _ _ h => by simp at h) (fun y hy => (hwell y hy).2.1) x.1 data hdata⟩
  have hcols_mapM : ∀ (xs : List ℕ),
      (∀ i ∈ xs, ∃ data, payloads.get? i = some data ∧ data.length = 8 * D.rows + 32) →
      ∃ cols : List (List UInt8),
        xs.mapM (fun i => match payloads.get? i with | some data => Except.ok data | none => Except.error "missing native column") = .ok cols ∧
        cols.length = xs.length ∧ (∀ c ∈ cols, c.length = 8 * D.rows + 32) ∧
        ∀ k (hk : k < xs.length) (hk' : k < cols.length), payloads.get? xs[k] = some cols[k] := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, (fun _ h => by cases h), (fun _ h _ => by simp at h)⟩
    | cons i rest ih =>
      intro hall
      obtain ⟨d, hd, hdl⟩ := hall i List.mem_cons_self
      obtain ⟨cs, hcs, hcl, hcm, hget⟩ := ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      refine ⟨d :: cs, ?_, by simp [hcl], ?_, ?_⟩
      · simp only [List.mapM_cons, hd, bind, Except.bind, hcs, pure, Except.pure]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hdl
        · exact hcm c hm
      · intro k hk hk'
        cases k with
        | zero => simpa using hd
        | succ m => simpa using hget m (by simp at hk; omega) (by simp at hk'; omega)
  obtain ⟨cols, hcolsM, hcolsLen, hcolsMem, hcolsGet⟩ := hcols_mapM selected hpay_all
  -- Frontier fold
  let siblings : Nodes := items.foldl (fun tree (i, _, path) =>
    (path.zipIdx).foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) ∅
  have hfrontFold : ∀ (rem start : ℕ) (cur : List ℕ) (acc : List (List Dig)),
      start + rem = D.depth →
      (∀ s ∈ cur, ∃ x ∈ items, x.1 / 2 ^ start = s) →
      ∃ cur' : List ℕ, ∃ frs : List (List Dig),
        ((List.range' start rem).foldlM (fun (a : List ℕ × List (List Dig)) (level : ℕ) => do
          let frontier ← (missingSiblings a.1).mapM (node siblings level)
          pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (cur, acc)) = .ok (cur', frs) ∧
        (frs.reverse.flatten.flatMap (fun d => d.toList)).length =
          (acc.reverse.flatten.flatMap (fun d => d.toList)).length + 32 * frontierCount rem cur := by
    intro rem
    induction rem with
    | zero =>
      intro start cur acc _ _
      exact ⟨cur, acc, rfl, by simp [frontierCount]⟩
    | succ rem ih =>
      intro start cur acc hsum hcur
      have hms : ∀ s ∈ missingSiblings cur, ∃ d, node siblings start s = .ok d := by
        intro s hs
        unfold missingSiblings at hs
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        have huc : u ∈ cur := (List.mem_filter.mp hu).1
        obtain ⟨x, hx, hdiv⟩ := hcur u huc
        obtain ⟨d, hd⟩ := siblings_get?_mem D.depth items (fun y hy => (hwell y hy).2.2) ∅ start (sibling u)
          (Or.inr ⟨by omega, x, hx, by rw [hdiv]⟩)
        exact ⟨d, by unfold node; rw [hd]⟩
      have hmap : ∀ (xs : List ℕ), (∀ s ∈ xs, ∃ d, node siblings start s = .ok d) →
          ∃ ys : List Dig, xs.mapM (node siblings start) = .ok ys ∧ ys.length = xs.length := by
        intro xs; induction xs with
        | nil => intro _; exact ⟨[], rfl, rfl⟩
        | cons s rs ihr =>
          intro hall
          obtain ⟨d, hd⟩ := hall s List.mem_cons_self
          obtain ⟨ys, hys, hyl⟩ := ihr (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          exact ⟨d :: ys, by simp [List.mapM_cons, hd, hys, bind, Except.bind, pure, Except.pure], by simp [hyl]⟩
      obtain ⟨fr, hfrM, hfrLen⟩ := hmap (missingSiblings cur) hms
      have hnext : ∀ s ∈ sortedUnique (cur.map (· / 2)), ∃ x ∈ items, x.1 / 2 ^ (start + 1) = s := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((sortedUnique_exact _).2 s |>.mp hs)
        obtain ⟨x, hx, hdiv⟩ := hcur u hu
        exact ⟨x, hx, by rw [div_pow_succ_eq, hdiv]⟩
      obtain ⟨cur', frs, hfold, hflen⟩ := ih (start + 1) (sortedUnique (cur.map (· / 2))) (fr :: acc) (by omega) hnext
      have hdigLen : ∀ ds : List Dig, (ds.flatMap (fun d => d.toList)).length = 32 * ds.length := fun ds => by
        induction ds with
        | nil => rfl
        | cons d rs ihd => rw [List.flatMap_cons, List.length_append, d.toList_length, ihd, List.length_cons]; omega
      refine ⟨cur', frs, ?_, ?_⟩
      · rw [List.range'_succ, List.foldlM_cons]
        simp only [bind, Except.bind, pure, Except.pure, hfrM]
        exact hfold
      · rw [hflen, List.reverse_cons, List.flatten_append, List.flatten_singleton, List.flatMap_append,
          List.length_append, hdigLen fr, hfrLen, frontierCount]
        omega
  have hcur0 : ∀ s ∈ selected, ∃ x ∈ items, x.1 / 2 ^ 0 = s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((sortedUnique_exact positions).2 s |>.mp hs)
    exact ⟨x, hx, by simp⟩
  obtain ⟨cur', frs, hfrFold, hfrLen⟩ := hfrontFold D.depth 0 selected [] (Nat.zero_add _) hcur0
  rw [← List.range_eq_range'] at hfrFold
  simp only [List.reverse_nil, List.flatten_nil, List.flatMap_nil, List.length_nil, Nat.zero_add] at hfrLen
  refine ⟨cols, frs.reverse.flatten.flatMap (fun d => d.toList), hcolsLen, hcolsMem, hcolsGet, hfrLen, ?_⟩
  unfold packCandidate
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hlim, hflatLen, ne_eq, not_true_eq_false, ↓reduceIte,
    hrd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
  change (do
    let columns ← selected.mapM (fun i => match payloads.get? i with | some data => Except.ok data | none => Except.error "missing native column")
    let (_, frontiers) ← (List.range D.depth).foldlM (fun (a : List ℕ × List (List Dig)) (level : ℕ) => do
      let frontier ← (missingSiblings a.1).mapM (node siblings level)
      pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (selected, [])
    pure (positions.flatMap (le64 ∘ UInt64.ofNat) ++ columns.flatten ++ frontiers.reverse.flatten.flatMap (fun d : Dig => d.toList))) = _
  rw [hcolsM]
  dsimp only [Bind.bind, Except.bind] at hfrFold ⊢
  rw [hfrFold]
  rfl

theorem list_flatten_inj_of_len {α : Type} (c : ℕ) :
    ∀ {xs ys : List (List α)}, xs.length = ys.length →
      (∀ x ∈ xs, x.length = c) → (∀ y ∈ ys, y.length = c) →
      xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hx, hy, hfl => by
    simp only [List.flatten_cons] at hfl
    have hxy : x.length = y.length := (hx x List.mem_cons_self).trans (hy y List.mem_cons_self).symm
    obtain ⟨rfl, hrest⟩ := List.append_inj hfl hxy
    exact congrArg (x :: ·) (list_flatten_inj_of_len c (Nat.succ.inj hlen)
      (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun b hb => hy b (List.mem_cons_of_mem _ hb)) hrest)

/-- **Payload injectivity of `packCandidate`**: equal compact bytes at identical positions recover every opened
`(col, salt)` payload verbatim (zero oracle queries!). -/
theorem packCandidate_inj_payloads (D : Columns) (size : ℕ)
    (hlim : jOutColumnsLimit D.count D.rows D.depth = .ok size)
    (items₁ items₂ : List (ℕ × List UInt8 × List Dig))
    (hlen₁ : items₁.length = D.count) (hlen₂ : items₂.length = D.count)
    (hwell₁ : ∀ x ∈ items₁, x.1 < 2 ^ D.depth ∧ x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth)
    (hwell₂ : ∀ x ∈ items₂, x.1 < 2 ^ D.depth ∧ x.2.1.length = 8 * D.rows + 32 ∧ x.2.2.length = D.depth)
    (hpos : items₁.map Prod.fst = items₂.map Prod.fst)
    (hcon₁ : ∀ a ∈ items₁, ∀ b ∈ items₁, a.1 = b.1 → a.2.1 = b.2.1)
    (hcon₂ : ∀ a ∈ items₂, ∀ b ∈ items₂, a.1 = b.1 → a.2.1 = b.2.1)
    (compact : List UInt8)
    (h1 : packCandidate D (items₁.flatMap encRec) = .ok compact)
    (h2 : packCandidate D (items₂.flatMap encRec) = .ok compact) :
    ∀ a ∈ items₁, ∀ b ∈ items₂, a.1 = b.1 → a.2.1 = b.2.1 := by
  obtain ⟨cols₁, fr₁, hcl₁, hcm₁, hcg₁, _, hpk₁⟩ := packCandidate_ok_of_items D size hlim items₁ hlen₁ hwell₁
  obtain ⟨cols₂, fr₂, hcl₂, hcm₂, hcg₂, _, hpk₂⟩ := packCandidate_ok_of_items D size hlim items₂ hlen₂ hwell₂
  have heq : (items₁.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cols₁.flatten ++ fr₁ =
      (items₂.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cols₂.flatten ++ fr₂ :=
    (Except.ok.inj (hpk₁.symm.trans h1)).trans (Except.ok.inj (hpk₂.symm.trans h2)).symm
  rw [hpos] at heq
  simp only [List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  have hflLen : ∀ (cs : List (List UInt8)), (∀ c ∈ cs, c.length = 8 * D.rows + 32) →
      cs.flatten.length = cs.length * (8 * D.rows + 32) := fun cs hc => by
    induction cs with
    | nil => simp
    | cons c rs ih =>
      rw [List.flatten_cons, List.length_append, hc c List.mem_cons_self,
        ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  have hflatEq : cols₁.flatten = cols₂.flatten :=
    (List.append_inj htail (by rw [hflLen cols₁ hcm₁, hflLen cols₂ hcm₂, hcl₁, hcl₂, hpos])).1
  have hcolsEq : cols₁ = cols₂ :=
    list_flatten_inj_of_len (8 * D.rows + 32) (by rw [hcl₁, hcl₂, hpos]) hcm₁ hcm₂ hflatEq
  intro a ha b hb hab
  have hmem : a.1 ∈ sortedUnique (items₁.map Prod.fst) :=
    (sortedUnique_exact _).2 a.1 |>.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hp1 := hcg₁ k hk (by omega)
  have hp2 := hcg₂ k (by rw [← hpos]; exact hk) (by rw [hcl₂, ← hpos]; exact hk)
  have hidxEq : (sortedUnique (items₂.map Prod.fst))[k]'(by rw [← hpos]; exact hk) = a.1 := by
    have : sortedUnique (items₂.map Prod.fst) = sortedUnique (items₁.map Prod.fst) := congrArg sortedUnique hpos.symm
    simpa [this] using hget
  rw [hget] at hp1
  rw [hidxEq] at hp2
  have hcolsAt : cols₂[k]'(by rw [hcl₂, ← hpos]; exact hk) = cols₁[k]'(by omega) := by
    cases hcolsEq; rfl
  rw [hcolsAt] at hp2
  have hval1 : cols₁[k]'(by omega) = a.2.1 :=
    payloads_get?_eq_of_consistent items₁ ∅ a.1 a.2.1 (fun _ h => by simp at h)
      (fun x hx hxa => hcon₁ x hx a ha hxa) _ hp1
  have hval2 : cols₁[k]'(by omega) = b.2.1 :=
    payloads_get?_eq_of_consistent items₂ ∅ a.1 b.2.1 (fun _ h => by simp at h)
      (fun x hx hxa => hcon₂ x hx b hb (hxa.trans hab)) _ hp2
  exact hval1.symm.trans hval2

end PackCandidate

/-! ## 4. Zero-Query Pure Wire Encoder Injectivity -/

section WireInj

theorem leBytes_inj (k : ℕ) {a b : ℕ} (ha : a < 2 ^ (8 * k)) (hb : b < 2 ^ (8 * k))
    (h : leBytes k a = leBytes k b) : a = b := by
  have h256 : 256 ^ k = 2 ^ (8 * k) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  have h1 := congrArg leNat h
  rw [leNat_leBytes, leNat_leBytes, h256, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

theorem le64_inj {a b : UInt64} (h : le64 a = le64 b) : a = b := by
  have h1 := congrArg leNat h
  rw [leNat_le64, leNat_le64] at h1
  exact UInt64.toNat_inj.mp h1

theorem fp_toBytes_inj {a b : Fp} (h : a.toBytes = b.toBytes) : a = b := by
  cases a; cases b; exact congrArg Fp.mk (le64_inj h)

theorem fp_toBytes_length (a : Fp) : a.toBytes.length = 8 := le64_length _

theorem fp2_toBytes_inj {a b : Fp2} (h : a.toBytes = b.toBytes) : a = b := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  unfold Fp2.toBytes at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by rw [fp_toBytes_length, fp_toBytes_length])
  exact congrArg₂ Fp2.mk (fp_toBytes_inj h0) (fp_toBytes_inj h1)

theorem dig_toList_inj {a b : Dig} (h : a.toList = b.toList) : a = b :=
  Subtype.ext h

theorem flatMap_inj_of_const_len {α β : Type} (c : ℕ) (f : α → List β)
    (hlen : ∀ a, (f a).length = c) (hinj : ∀ {a b}, f a = f b → a = b) :
    ∀ {xs ys : List α}, xs.length = ys.length → xs.flatMap f = ys.flatMap f → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hfm => by
    simp only [List.flatMap_cons] at hfm
    obtain ⟨h1, h2⟩ := List.append_inj hfm ((hlen x).trans (hlen y).symm)
    exact congrArg₂ List.cons (hinj h1) (flatMap_inj_of_const_len c f hlen hinj (Nat.succ.inj hl) h2)

theorem flatMap_fp_toBytes_inj {xs ys : List Fp} (hlen : xs.length = ys.length)
    (h : xs.flatMap Fp.toBytes = ys.flatMap Fp.toBytes) : xs = ys :=
  flatMap_inj_of_const_len 8 Fp.toBytes fp_toBytes_length (fun h' => fp_toBytes_inj h') hlen h

theorem flatMap_fp_toBytes_length (xs : List Fp) : (xs.flatMap Fp.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.flatMap_cons, List.length_append, fp_toBytes_length, ih, List.length_cons]; omega

theorem encFp2s_length (xs : List Fp2) : (encFp2s xs).length = 16 * xs.length := by
  unfold encFp2s; exact fp2_flatMap_toBytes_length xs

theorem encFp2s_inj {xs ys : List Fp2} (hlen : xs.length = ys.length) (h : encFp2s xs = encFp2s ys) :
    xs = ys :=
  flatMap_inj_of_const_len 16 Fp2.toBytes Exec.Block.fp2_toBytes_length (fun h' => fp2_toBytes_inj h') hlen h

theorem encSlot_length (spec : (ℕ × ℕ × ℕ) × ℕ) (p : SlotProof)
    (hr : p.rounds.length = spec.1.1 + spec.1.2.1)
    (hrr : ∀ r ∈ p.rounds, r.length = spec.1.2.2 + 1)
    (ht : p.terms.length = spec.2) :
    (encSlot p).length = 16 + (spec.1.1 + spec.1.2.1) * (16 * (spec.1.2.2 + 1)) + 16 * spec.2 := by
  unfold encSlot
  have hrl : ∀ rs : List (List Fp2), (∀ r ∈ rs, r.length = spec.1.2.2 + 1) →
      (rs.flatMap encFp2s).length = rs.length * (16 * (spec.1.2.2 + 1)) := by
    intro rs; induction rs with
    | nil => intro _; simp
    | cons r rest ih =>
      intro hall
      rw [List.flatMap_cons, List.length_append, encFp2s_length, hall r List.mem_cons_self,
        ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  rw [List.length_append, List.length_append, Exec.Block.fp2_toBytes_length, hrl p.rounds hrr,
    hr, encFp2s_length, ht]
  omega

theorem encSlot_inj (spec : (ℕ × ℕ × ℕ) × ℕ) {p₁ p₂ : SlotProof}
    (hr₁ : p₁.rounds.length = spec.1.1 + spec.1.2.1) (hr₂ : p₂.rounds.length = spec.1.1 + spec.1.2.1)
    (hrr₁ : ∀ r ∈ p₁.rounds, r.length = spec.1.2.2 + 1) (hrr₂ : ∀ r ∈ p₂.rounds, r.length = spec.1.2.2 + 1)
    (ht₁ : p₁.terms.length = spec.2) (ht₂ : p₂.terms.length = spec.2)
    (h : encSlot p₁ = encSlot p₂) : p₁ = p₂ := by
  unfold encSlot at h
  obtain ⟨hsc, hrest⟩ := List.append_inj h (by rw [Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length])
  have hrl : ∀ rs : List (List Fp2), (∀ r ∈ rs, r.length = spec.1.2.2 + 1) →
      (rs.flatMap encFp2s).length = rs.length * (16 * (spec.1.2.2 + 1)) := by
    intro rs; induction rs with
    | nil => intro _; simp
    | cons r rest ih =>
      intro hall
      rw [List.flatMap_cons, List.length_append, encFp2s_length, hall r List.mem_cons_self,
        ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  obtain ⟨hrds, htms⟩ := List.append_inj hrest (by rw [hrl p₁.rounds hrr₁, hrl p₂.rounds hrr₂, hr₁, hr₂])
  have hroundsEq : ∀ {rs₁ rs₂ : List (List Fp2)}, rs₁.length = rs₂.length →
      (∀ r ∈ rs₁, r.length = spec.1.2.2 + 1) → (∀ r ∈ rs₂, r.length = spec.1.2.2 + 1) →
      rs₁.flatMap encFp2s = rs₂.flatMap encFp2s → rs₁ = rs₂ := by
    intro rs₁; induction rs₁ with
    | nil => intro rs₂ hl _ _ _; cases rs₂ with | nil => rfl | cons _ _ => cases hl
    | cons r₁ t₁ ih =>
      intro rs₂ hl h1 h2 hfm
      cases rs₂ with
      | nil => cases hl
      | cons r₂ t₂ =>
        simp only [List.flatMap_cons] at hfm
        have hlen1 := h1 r₁ List.mem_cons_self
        have hlen2 := h2 r₂ List.mem_cons_self
        obtain ⟨hrEq, htEq⟩ := List.append_inj hfm (by rw [encFp2s_length, encFp2s_length, hlen1, hlen2])
        exact congrArg₂ List.cons (encFp2s_inj (hlen1.trans hlen2.symm) hrEq)
          (ih (Nat.succ.inj hl) (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
            (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htEq)
  cases p₁; cases p₂
  congr 1
  · exact fp2_toBytes_inj hsc
  · exact hroundsEq (hr₁.trans hr₂.symm) hrr₁ hrr₂ hrds
  · exact encFp2s_inj (ht₁.trans ht₂.symm) htms

theorem encSlots_inj :
    ∀ (specs : List ((ℕ × ℕ × ℕ) × ℕ)) {s₁ s₂ : List SlotProof},
      s₁.length = specs.length → s₂.length = specs.length →
      (∀ x ∈ specs.zip s₁, x.2.rounds.length = x.1.1.1 + x.1.1.2.1 ∧
        (∀ r ∈ x.2.rounds, r.length = x.1.1.2.2 + 1) ∧ x.2.terms.length = x.1.2) →
      (∀ x ∈ specs.zip s₂, x.2.rounds.length = x.1.1.1 + x.1.1.2.1 ∧
        (∀ r ∈ x.2.rounds, r.length = x.1.1.2.2 + 1) ∧ x.2.terms.length = x.1.2) →
      s₁.flatMap encSlot = s₂.flatMap encSlot → s₁ = s₂
  | [], [], [], _, _, _, _, _ => rfl
  | sp :: specs, p₁ :: s₁, p₂ :: s₂, hl₁, hl₂, h1, h2, hfm => by
    simp only [List.flatMap_cons] at hfm
    have hp₁ := h1 (sp, p₁) List.mem_cons_self
    have hp₂ := h2 (sp, p₂) List.mem_cons_self
    have hlenEq : (encSlot p₁).length = (encSlot p₂).length :=
      (encSlot_length sp p₁ hp₁.1 hp₁.2.1 hp₁.2.2).trans (encSlot_length sp p₂ hp₂.1 hp₂.2.1 hp₂.2.2).symm
    obtain ⟨he, hrest⟩ := List.append_inj hfm hlenEq
    exact congrArg₂ List.cons (encSlot_inj sp hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2 he)
      (encSlots_inj specs (Nat.succ.inj hl₁) (Nat.succ.inj hl₂)
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) hrest)

/-- Pure injectivity of `encBody` (fixed word count `rows` and path depth `depth`, zero canonicality premise!). -/
theorem encBody_length (rows depth : ℕ) (c : Col) (hw : c.words.length = rows) (hp : c.path.length = depth) :
    (encBody c).length = 8 * rows + 32 + 32 * depth := by
  unfold encBody
  have hflat : ∀ ds : List Dig, (ds.flatMap (fun d => d.toList)).length = 32 * ds.length := fun ds => by
    induction ds with
    | nil => rfl
    | cons d rest ih => rw [List.flatMap_cons, List.length_append, d.toList_length, ih, List.length_cons]; omega
  rw [List.length_append, List.length_append, flatMap_fp_toBytes_length, hw, c.salt.toList_length, hflat, hp]

theorem encBody_inj (rows depth : ℕ) {c₁ c₂ : Col}
    (hw₁ : c₁.words.length = rows) (hw₂ : c₂.words.length = rows)
    (hp₁ : c₁.path.length = depth) (hp₂ : c₂.path.length = depth)
    (h : encBody c₁ = encBody c₂) : c₁ = c₂ := by
  unfold encBody at h
  simp only [List.append_assoc] at h
  obtain ⟨hws, h1⟩ := List.append_inj h (by rw [flatMap_fp_toBytes_length, flatMap_fp_toBytes_length, hw₁, hw₂])
  obtain ⟨hsa, hpa⟩ := List.append_inj h1 (by rw [c₁.salt.toList_length, c₂.salt.toList_length])
  have hpathEq : c₁.path = c₂.path :=
    flatMap_inj_of_const_len 32 (fun d : Dig => d.toList) (fun d => d.toList_length)
      (fun h' => dig_toList_inj h') (hp₁.trans hp₂.symm) hpa
  cases c₁; cases c₂
  congr 1
  · exact flatMap_fp_toBytes_inj (hw₁.trans hw₂.symm) hws
  · exact dig_toList_inj hsa

/-- Pure injectivity of `encFold` and `foldBytes` (zero canonicality premise!). -/
theorem encFold_eq_foldBytes (p : FoldP) : encFold p = foldBytes p := rfl

theorem encFold_length (k : ℕ) (p : FoldP) (hr : p.rounds.length = k) :
    (encFold p).length = 16 + 32 * k := by
  unfold encFold
  have hflat : ∀ rs : List (Fp2 × Fp2), (rs.flatMap (fun m => m.1.toBytes ++ m.2.toBytes)).length = 32 * rs.length := fun rs => by
    induction rs with
    | nil => rfl
    | cons m rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append,
        Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length, ih, List.length_cons]; omega
  rw [List.length_append, Exec.Block.fp2_toBytes_length, hflat, hr]

theorem encFold_inj (k : ℕ) {p₁ p₂ : FoldP} (hr₁ : p₁.rounds.length = k) (hr₂ : p₂.rounds.length = k)
    (h : encFold p₁ = encFold p₂) : p₁ = p₂ := by
  unfold encFold at h
  obtain ⟨hm, hrs⟩ := List.append_inj h (by rw [Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length])
  have hpInj : ∀ {a b : Fp2 × Fp2}, a.1.toBytes ++ a.2.toBytes = b.1.toBytes ++ b.2.toBytes → a = b := by
    intro a b heq
    obtain ⟨h1, h2⟩ := List.append_inj heq (by rw [Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length])
    exact Prod.ext (fp2_toBytes_inj h1) (fp2_toBytes_inj h2)
  have hrEq : p₁.rounds = p₂.rounds :=
    flatMap_inj_of_const_len 32 (fun m : Fp2 × Fp2 => m.1.toBytes ++ m.2.toBytes)
      (fun m => by rw [List.length_append, Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length])
      hpInj (hr₁.trans hr₂.symm) hrs
  cases p₁; cases p₂
  exact congrArg₂ FoldP.mk (fp2_toBytes_inj hm) hrEq

/-- Pure fixed-length injectivity of `encLater` (`LaterP`), needing only shapes & `pos < 2^64`. -/
def LaterShape (s : Shp) (p : LaterP) : Prop :=
  p.fold.rounds.length = s.rowVars ∧ p.cols.length = s.checks ∧
    ∀ o ∈ p.cols, o.pos < 2 ^ 64 ∧ o.col.words.length = s.lanes ∧ o.col.path.length = s.codeLog

theorem encLater_length (s : Shp) (p : LaterP) (h : LaterShape s p) :
    (encLater p).length = 32 + (16 + 32 * s.rowVars) + s.checks * (8 + (8 * s.lanes + 32 + 32 * s.codeLog)) := by
  unfold encLater
  have hflat : ∀ os : List Opened,
      (∀ o ∈ os, o.col.words.length = s.lanes ∧ o.col.path.length = s.codeLog) →
      (os.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.col)).length =
        os.length * (8 + (8 * s.lanes + 32 + 32 * s.codeLog)) := by
    intro os; induction os with
    | nil => intro _; simp
    | cons o rest ih =>
      intro hall
      have ho := hall o List.mem_cons_self
      rw [List.flatMap_cons, List.length_append, List.length_append, le64_length,
        encBody_length s.lanes s.codeLog o.col ho.1 ho.2,
        ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  rw [List.length_append, List.length_append, p.nextRoot.toList_length, encFold_length s.rowVars p.fold h.1,
    hflat p.cols (fun o ho => ⟨(h.2.2 o ho).2.1, (h.2.2 o ho).2.2⟩), h.2.1]

theorem encLater_inj (s : Shp) {p₁ p₂ : LaterP} (h₁ : LaterShape s p₁) (h₂ : LaterShape s p₂)
    (h : encLater p₁ = encLater p₂) : p₁ = p₂ := by
  unfold encLater at h
  simp only [List.append_assoc] at h
  obtain ⟨hr, h1⟩ := List.append_inj h (by rw [p₁.nextRoot.toList_length, p₂.nextRoot.toList_length])
  obtain ⟨hf, hcs⟩ := List.append_inj h1 (by rw [encFold_length s.rowVars p₁.fold h₁.1, encFold_length s.rowVars p₂.fold h₂.1])
  have hcolsEq : ∀ {os₁ os₂ : List Opened}, os₁.length = os₂.length →
      (∀ o ∈ os₁, o.pos < 2 ^ 64 ∧ o.col.words.length = s.lanes ∧ o.col.path.length = s.codeLog) →
      (∀ o ∈ os₂, o.pos < 2 ^ 64 ∧ o.col.words.length = s.lanes ∧ o.col.path.length = s.codeLog) →
      os₁.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.col) =
        os₂.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.col) →
      os₁ = os₂ := by
    intro os₁; induction os₁ with
    | nil => intro os₂ hl _ _ _; cases os₂ with | nil => rfl | cons _ _ => cases hl
    | cons o₁ r₁ ih =>
      intro os₂ hl ho₁ ho₂ hfm
      cases os₂ with
      | nil => cases hl
      | cons o₂ r₂ =>
        simp only [List.flatMap_cons, List.append_assoc] at hfm
        have h1' := ho₁ o₁ List.mem_cons_self
        have h2' := ho₂ o₂ List.mem_cons_self
        obtain ⟨hpEq, hbRest⟩ := List.append_inj hfm (by rw [le64_length, le64_length])
        obtain ⟨hbEq, hrRest⟩ := List.append_inj hbRest
          (by rw [encBody_length s.lanes s.codeLog o₁.col h1'.2.1 h1'.2.2,
                  encBody_length s.lanes s.codeLog o₂.col h2'.2.1 h2'.2.2])
        have hposEq : o₁.pos = o₂.pos := by
          have hu := congrArg UInt64.toNat (le64_inj hpEq)
          rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1'.1, Nat.mod_eq_of_lt h2'.1] at hu
          exact hu
        have hoEq : o₁ = o₂ := by
          cases o₁; cases o₂
          exact congrArg₂ Opened.mk hposEq (encBody_inj s.lanes s.codeLog h1'.2.1 h2'.2.1 h1'.2.2 h2'.2.2 hbEq)
        exact congrArg₂ List.cons hoEq (ih (Nat.succ.inj hl)
          (fun z hz => ho₁ z (List.mem_cons_of_mem _ hz)) (fun z hz => ho₂ z (List.mem_cons_of_mem _ hz)) hrRest)
  cases p₁; cases p₂
  congr 1
  · exact dig_toList_inj hr
  · exact encFold_inj s.rowVars h₁.1 h₂.1 hf
  · exact hcolsEq (h₁.2.1.trans h₂.2.1.symm) h₁.2.2 h₂.2.2 hcs

/-- Pure fixed-length injectivity of `encBase` (`BaseP`), needing only shapes & `pos < 2^64`. -/
def BaseShape (s : Shp) (p : BaseP) : Prop :=
  p.msg.length = s.width ∧ p.pads.length = s.pads ∧ p.cols.length = s.checks ∧
    ∀ c ∈ p.cols, c.pos < 2 ^ 64 ∧ c.data.words.length = s.lanes ∧ c.data.path.length = s.codeLog ∧
      c.mask.words.length = s.lanes ∧ c.mask.path.length = s.codeLog

theorem encBase_length (s : Shp) (p : BaseP) (h : BaseShape s p) :
    (encBase p).length = 32 + 16 + 16 * s.width + 16 * s.pads +
      s.checks * (8 + 2 * (8 * s.lanes + 32 + 32 * s.codeLog)) := by
  unfold encBase
  have hflat : ∀ cs : List BaseCol,
      (∀ c ∈ cs, c.data.words.length = s.lanes ∧ c.data.path.length = s.codeLog ∧
        c.mask.words.length = s.lanes ∧ c.mask.path.length = s.codeLog) →
      (cs.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask)).length =
        cs.length * (8 + 2 * (8 * s.lanes + 32 + 32 * s.codeLog)) := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons c rest ih =>
      intro hall
      have hc := hall c List.mem_cons_self
      rw [List.flatMap_cons, List.length_append, List.length_append, List.length_append, le64_length,
        encBody_length s.lanes s.codeLog c.data hc.1 hc.2.1,
        encBody_length s.lanes s.codeLog c.mask hc.2.2.1 hc.2.2.2,
        ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  rw [List.length_append, List.length_append, List.length_append,
    p.maskRoot.toList_length, Exec.Block.fp2_toBytes_length,
    fp2_flatMap_toBytes_length, List.length_append, h.1, h.2.1,
    hflat p.cols (fun c hc => (h.2.2.2 c hc).2), h.2.2.1]
  ring

theorem encBase_inj (s : Shp) {p₁ p₂ : BaseP} (h₁ : BaseShape s p₁) (h₂ : BaseShape s p₂)
    (h : encBase p₁ = encBase p₂) : p₁ = p₂ := by
  unfold encBase at h
  simp only [List.append_assoc] at h
  obtain ⟨hr, h1⟩ := List.append_inj h (by rw [p₁.maskRoot.toList_length, p₂.maskRoot.toList_length])
  obtain ⟨ht, h2⟩ := List.append_inj h1 (by rw [Exec.Block.fp2_toBytes_length, Exec.Block.fp2_toBytes_length])
  obtain ⟨hmp, hcs⟩ := List.append_inj h2 (by
    rw [fp2_flatMap_toBytes_length, fp2_flatMap_toBytes_length, List.length_append, List.length_append,
      h₁.1, h₂.1, h₁.2.1, h₂.2.1])
  have hmpEq : p₁.msg ++ p₁.pads = p₂.msg ++ p₂.pads :=
    encFp2s_inj (by rw [List.length_append, List.length_append, h₁.1, h₂.1, h₁.2.1, h₂.2.1]) hmp
  obtain ⟨hmEq, hpEq⟩ := List.append_inj hmpEq (h₁.1.trans h₂.1.symm)
  have hcolsEq : ∀ {cs₁ cs₂ : List BaseCol}, cs₁.length = cs₂.length →
      (∀ c ∈ cs₁, c.pos < 2 ^ 64 ∧ c.data.words.length = s.lanes ∧ c.data.path.length = s.codeLog ∧
        c.mask.words.length = s.lanes ∧ c.mask.path.length = s.codeLog) →
      (∀ c ∈ cs₂, c.pos < 2 ^ 64 ∧ c.data.words.length = s.lanes ∧ c.data.path.length = s.codeLog ∧
        c.mask.words.length = s.lanes ∧ c.mask.path.length = s.codeLog) →
      cs₁.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask) =
        cs₂.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask) →
      cs₁ = cs₂ := by
    intro cs₁; induction cs₁ with
    | nil => intro cs₂ hl _ _ _; cases cs₂ with | nil => rfl | cons _ _ => cases hl
    | cons c₁ r₁ ih =>
      intro cs₂ hl hc₁ hc₂ hfm
      cases cs₂ with
      | nil => cases hl
      | cons c₂ r₂ =>
        simp only [List.flatMap_cons, List.append_assoc] at hfm
        have h1' := hc₁ c₁ List.mem_cons_self
        have h2' := hc₂ c₂ List.mem_cons_self
        obtain ⟨hpEq, hdRest⟩ := List.append_inj hfm (by rw [le64_length, le64_length])
        obtain ⟨hdEq, hmRest⟩ := List.append_inj hdRest
          (by rw [encBody_length s.lanes s.codeLog c₁.data h1'.2.1 h1'.2.2.1,
                  encBody_length s.lanes s.codeLog c₂.data h2'.2.1 h2'.2.2.1])
        obtain ⟨hmEq, hrRest⟩ := List.append_inj hmRest
          (by rw [encBody_length s.lanes s.codeLog c₁.mask h1'.2.2.2.1 h1'.2.2.2.2,
                  encBody_length s.lanes s.codeLog c₂.mask h2'.2.2.2.1 h2'.2.2.2.2])
        have hposEq : c₁.pos = c₂.pos := by
          have hu := congrArg UInt64.toNat (le64_inj hpEq)
          rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1'.1, Nat.mod_eq_of_lt h2'.1] at hu
          exact hu
        have hcEq : c₁ = c₂ := by
          cases c₁; cases c₂
          congr 1
          · exact encBody_inj s.lanes s.codeLog h1'.2.1 h2'.2.1 h1'.2.2.1 h2'.2.2.1 hdEq
          · exact encBody_inj s.lanes s.codeLog h1'.2.2.2.1 h2'.2.2.2.1 h1'.2.2.2.2 h2'.2.2.2.2 hmEq
        exact congrArg₂ List.cons hcEq (ih (Nat.succ.inj hl)
          (fun z hz => hc₁ z (List.mem_cons_of_mem _ hz)) (fun z hz => hc₂ z (List.mem_cons_of_mem _ hz)) hrRest)
  cases p₁; cases p₂
  congr 1
  · exact dig_toList_inj hr
  · exact fp2_toBytes_inj ht
  · exact hcolsEq (h₁.2.2.1.trans h₂.2.2.1.symm) h₁.2.2.2 h₂.2.2.2 hcs

def TailShape (G : LaterGeo) (t : LaterTail) : Prop :=
  LaterShape G.w2 t.second ∧ LaterShape G.w3 t.third ∧ BaseShape G.w4 t.base

theorem encodeSuffix_length (t : LaterTail) :
    (encodeSuffix t).length = (encLater t.second).length + (encLater t.third).length + (encBase t.base).length := by
  unfold encodeSuffix; simp [List.length_append, Nat.add_assoc]

theorem encodeSuffix_inj (G : LaterGeo) {t₁ t₂ : LaterTail} (h₁ : TailShape G t₁) (h₂ : TailShape G t₂)
    (h : encodeSuffix t₁ = encodeSuffix t₂) : t₁ = t₂ := by
  unfold encodeSuffix at h
  simp only [List.append_assoc] at h
  obtain ⟨hs, hrest⟩ := List.append_inj h ((encLater_length G.w2 t₁.second h₁.1).trans (encLater_length G.w2 t₂.second h₂.1).symm)
  obtain ⟨ht, hb⟩ := List.append_inj hrest ((encLater_length G.w3 t₁.third h₁.2.1).trans (encLater_length G.w3 t₂.third h₂.2.1).symm)
  cases t₁; cases t₂
  congr 1
  · exact encLater_inj G.w2 h₁.1 h₂.1 hs
  · exact encLater_inj G.w3 h₁.2.1 h₂.2.1 ht
  · exact encBase_inj G.w4 h₁.2.2 h₂.2.2 hb

theorem encodeJointTower_inj (J : JointGeo) {f₁ f₂ : LaterP} {t₁ t₂ : LaterTail}
    (hf₁ : LaterShape J.src f₁) (hf₂ : LaterShape J.src f₂)
    (ht₁ : TailShape J.later t₁) (ht₂ : TailShape J.later t₂)
    (h : encodeJointTower f₁ t₁ = encodeJointTower f₂ t₂) : f₁ = f₂ ∧ t₁ = t₂ := by
  unfold encodeJointTower at h
  simp only [List.append_assoc] at h
  have h0 := List.append_cancel_left h
  obtain ⟨hf, ht⟩ := List.append_inj h0 ((encLater_length J.src f₁ hf₁).trans (encLater_length J.src f₂ hf₂).symm)
  exact ⟨encLater_inj J.src hf₁ hf₂ hf, encodeSuffix_inj J.later ht₁ ht₂ ht⟩

/-- Pure injectivity of `firstEncodePure` (`FirstRungP` at identical opened positions `pos`), recovering
`w2Root`, `fold`, and every opened `A`/`H` `(words, salt)`! -/
theorem firstEncodePure_inj (G : FirstGeo) (sizeA sizeH : ℕ)
    (hlimA : jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog = .ok sizeA)
    (hlimH : jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog = .ok sizeH)
    {p₁ p₂ : FirstRungP} {b : List UInt8}
    (he₁ : firstEncodePure G p₁ = some b) (he₂ : firstEncodePure G p₂ = some b)
    (hpos : p₁.cols.map OldCol.pos = p₂.cols.map OldCol.pos)
    (hconA₁ : ∀ x ∈ p₁.cols, ∀ y ∈ p₁.cols, x.pos = y.pos → x.a.words = y.a.words ∧ x.a.salt = y.a.salt)
    (hconA₂ : ∀ x ∈ p₂.cols, ∀ y ∈ p₂.cols, x.pos = y.pos → x.a.words = y.a.words ∧ x.a.salt = y.a.salt)
    (hconH₁ : ∀ x ∈ p₁.cols, ∀ y ∈ p₁.cols, x.pos = y.pos → x.h.words = y.h.words ∧ x.h.salt = y.h.salt)
    (hconH₂ : ∀ x ∈ p₂.cols, ∀ y ∈ p₂.cols, x.pos = y.pos → x.h.words = y.h.words ∧ x.h.salt = y.h.salt) :
    p₁.w2Root = p₂.w2Root ∧ p₁.fold = p₂.fold ∧
    (∀ x ∈ p₁.cols, ∀ y ∈ p₂.cols, x.pos = y.pos →
      x.a.words = y.a.words ∧ x.a.salt = y.a.salt ∧ x.h.words = y.h.words ∧ x.h.salt = y.h.salt) := by
  unfold firstEncodePure at he₁ he₂
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.some.injEq] at he₁ he₂
  obtain ⟨_, hg1₁, _, _, _, hg3₁, a₁, ha₁, h₁, hh₁, _, hg4₁, hb₁⟩ := he₁
  obtain ⟨_, hg1₂, _, _, _, hg3₂, a₂, ha₂, h₂, hh₂, _, hg4₂, hb₂⟩ := he₂
  split_ifs at hg1₁ with h1₁
  split_ifs at hg1₂ with h1₂
  split_ifs at hg3₁ with h3₁
  split_ifs at hg3₂ with h3₂
  split_ifs at hg4₁ with h4₁
  split_ifs at hg4₂ with h4₂
  have hpkA₁ : packCandidate (geometry G.a) (p₁.cols.flatMap fun o => plainRecord o.pos o.a) = .ok a₁ := by
    cases h : packCandidate (geometry G.a) (p₁.cols.flatMap fun o => plainRecord o.pos o.a) with
    | error _ => simp [h, Except.toOption] at ha₁
    | ok x => simp [h, Except.toOption] at ha₁; subst ha₁; rfl
  have hpkA₂ : packCandidate (geometry G.a) (p₂.cols.flatMap fun o => plainRecord o.pos o.a) = .ok a₂ := by
    cases h : packCandidate (geometry G.a) (p₂.cols.flatMap fun o => plainRecord o.pos o.a) with
    | error _ => simp [h, Except.toOption] at ha₂
    | ok x => simp [h, Except.toOption] at ha₂; subst ha₂; rfl
  have hpkH₁ : packCandidate (geometry G.h) (p₁.cols.flatMap fun o => plainRecord o.pos o.h) = .ok h₁ := by
    cases h : packCandidate (geometry G.h) (p₁.cols.flatMap fun o => plainRecord o.pos o.h) with
    | error _ => simp [h, Except.toOption] at hh₁
    | ok x => simp [h, Except.toOption] at hh₁; subst hh₁; rfl
  have hpkH₂ : packCandidate (geometry G.h) (p₂.cols.flatMap fun o => plainRecord o.pos o.h) = .ok h₂ := by
    cases h : packCandidate (geometry G.h) (p₂.cols.flatMap fun o => plainRecord o.pos o.h) with
    | error _ => simp [h, Except.toOption] at hh₂
    | ok x => simp [h, Except.toOption] at hh₂; subst hh₂; rfl
  have hwell_of : ∀ (s : Shp) (pos : ℕ) (c : Col), wellSized s pos c = true →
      pos < 2 ^ s.codeLog ∧ (c.words.flatMap Fp.toBytes ++ c.salt.toList).length = 8 * s.lanes + 32 ∧ c.path.length = s.codeLog := by
    intro s pos c hw
    unfold wellSized at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1, by rw [List.length_append, flatMap_fp_toBytes_length, hw.1.2.1, c.salt.toList_length], hw.1.2.2⟩
  let itemsA₁ := p₁.cols.map fun o => (o.pos, o.a.words.flatMap Fp.toBytes ++ o.a.salt.toList, o.a.path)
  let itemsA₂ := p₂.cols.map fun o => (o.pos, o.a.words.flatMap Fp.toBytes ++ o.a.salt.toList, o.a.path)
  let itemsH₁ := p₁.cols.map fun o => (o.pos, o.h.words.flatMap Fp.toBytes ++ o.h.salt.toList, o.h.path)
  let itemsH₂ := p₂.cols.map fun o => (o.pos, o.h.words.flatMap Fp.toBytes ++ o.h.salt.toList, o.h.path)
  have hflatA₁ : (p₁.cols.flatMap fun o => plainRecord o.pos o.a) = itemsA₁.flatMap encRec := by
    simp only [itemsA₁, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.a
  have hflatA₂ : (p₂.cols.flatMap fun o => plainRecord o.pos o.a) = itemsA₂.flatMap encRec := by
    simp only [itemsA₂, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.a
  have hflatH₁ : (p₁.cols.flatMap fun o => plainRecord o.pos o.h) = itemsH₁.flatMap encRec := by
    simp only [itemsH₁, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.h
  have hflatH₂ : (p₂.cols.flatMap fun o => plainRecord o.pos o.h) = itemsH₂.flatMap encRec := by
    simp only [itemsH₂, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.h
  have hwsA₁ : ∀ x ∈ itemsA₁, x.1 < 2 ^ G.a.codeLog ∧ x.2.1.length = 8 * G.a.lanes + 32 ∧ x.2.2.length = G.a.codeLog := by
    intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    exact hwell_of G.a o.pos o.a ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₁ o ho)).1
  have hwsA₂ : ∀ x ∈ itemsA₂, x.1 < 2 ^ G.a.codeLog ∧ x.2.1.length = 8 * G.a.lanes + 32 ∧ x.2.2.length = G.a.codeLog := by
    intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    exact hwell_of G.a o.pos o.a ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₂ o ho)).1
  have hwsH₁ : ∀ x ∈ itemsH₁, x.1 < 2 ^ G.h.codeLog ∧ x.2.1.length = 8 * G.h.lanes + 32 ∧ x.2.2.length = G.h.codeLog := by
    intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    exact hwell_of G.h o.pos o.h ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₁ o ho)).2
  have hwsH₂ : ∀ x ∈ itemsH₂, x.1 < 2 ^ G.h.codeLog ∧ x.2.1.length = 8 * G.h.lanes + 32 ∧ x.2.2.length = G.h.codeLog := by
    intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    exact hwell_of G.h o.pos o.h ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₂ o ho)).2
  have hposA : itemsA₁.map Prod.fst = itemsA₂.map Prod.fst := by
    simpa only [itemsA₁, itemsA₂, List.map_map, Function.comp_def] using hpos
  have hposH : itemsH₁.map Prod.fst = itemsH₂.map Prod.fst := by
    simpa only [itemsH₁, itemsH₂, List.map_map, Function.comp_def] using hpos
  obtain ⟨cA₁, fA₁, hclA₁, hcmA₁, _, hflA₁, hokA₁⟩ :=
    packCandidate_ok_of_items (geometry G.a) sizeA hlimA itemsA₁ (by simp [itemsA₁, geometry, h1₁.2.1]) hwsA₁
  obtain ⟨cA₂, fA₂, hclA₂, hcmA₂, _, hflA₂, hokA₂⟩ :=
    packCandidate_ok_of_items (geometry G.a) sizeA hlimA itemsA₂ (by simp [itemsA₂, geometry, h1₂.2.1]) hwsA₂
  have ha₁Eq : a₁ = (itemsA₁.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cA₁.flatten ++ fA₁ :=
    Except.ok.inj (hpkA₁.symm.trans (hflatA₁ ▸ hokA₁))
  have ha₂Eq : a₂ = (itemsA₂.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cA₂.flatten ++ fA₂ :=
    Except.ok.inj (hpkA₂.symm.trans (hflatA₂ ▸ hokA₂))
  have hflLen : ∀ (n : ℕ) (cs : List (List UInt8)), (∀ c ∈ cs, c.length = n) → cs.flatten.length = cs.length * n := by
    intro n cs; induction cs with
    | nil => intro _; simp
    | cons c rs ih =>
      intro hc; rw [List.flatten_cons, List.length_append, hc c List.mem_cons_self,
        ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  have haLenEq : a₁.length = a₂.length := by
    rw [ha₁Eq, ha₂Eq, List.length_append, List.length_append, List.length_append, List.length_append,
      hposA, hflLen _ cA₁ hcmA₁, hflLen _ cA₂ hcmA₂, hclA₁, hclA₂, hposA, hflA₁, hflA₂, hposA]
  have hbytesEq := hb₁.trans hb₂.symm
  simp only [List.append_assoc] at hbytesEq
  have h1 := List.append_cancel_left hbytesEq
  obtain ⟨hw2, h2⟩ := List.append_inj h1 (by rw [p₁.w2Root.toList_length, p₂.w2Root.toList_length])
  obtain ⟨hfld, h3⟩ := List.append_inj h2 (by
    rw [← encFold_eq_foldBytes, ← encFold_eq_foldBytes, encFold_length G.k p₁.fold h1₁.2.2, encFold_length G.k p₂.fold h1₂.2.2])
  obtain ⟨haEq, hhDrop⟩ := List.append_inj h3 haLenEq
  have hhEq : h₁ = h₂ := by
    rw [← List.take_append_drop (G.a.checks * 8) h₁, ← List.take_append_drop (G.a.checks * 8) h₂,
      ← h4₁, ← h4₂, haEq, hhDrop]
  have hAinj := packCandidate_inj_payloads (geometry G.a) sizeA hlimA itemsA₁ itemsA₂
    (by simp [itemsA₁, geometry, h1₁.2.1]) (by simp [itemsA₂, geometry, h1₂.2.1]) hwsA₁ hwsA₂ hposA
    (fun x hx y hy hxy => by
      obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hw, hs⟩ := hconA₁ o₁ ho₁ o₂ ho₂ hxy
      rw [hw, hs])
    (fun x hx y hy hxy => by
      obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hw, hs⟩ := hconA₂ o₁ ho₁ o₂ ho₂ hxy
      rw [hw, hs])
    a₁ (hflatA₁ ▸ hpkA₁) (haEq ▸ hflatA₂ ▸ hpkA₂)
  have hHinj := packCandidate_inj_payloads (geometry G.h) sizeH hlimH itemsH₁ itemsH₂
    (by simp [itemsH₁, geometry, h1₁.1 ▸ h1₁.2.1]) (by simp [itemsH₂, geometry, h1₂.1 ▸ h1₂.2.1]) hwsH₁ hwsH₂ hposH
    (fun x hx y hy hxy => by
      obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hw, hs⟩ := hconH₁ o₁ ho₁ o₂ ho₂ hxy
      rw [hw, hs])
    (fun x hx y hy hxy => by
      obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hw, hs⟩ := hconH₂ o₁ ho₁ o₂ ho₂ hxy
      rw [hw, hs])
    h₁ (hflatH₁ ▸ hpkH₁) (hhEq ▸ hflatH₂ ▸ hpkH₂)
  refine ⟨dig_toList_inj hw2, encFold_inj G.k h1₁.2.2 h1₂.2.2 hfld, fun x hx y hy hxy => ?_⟩
  have hA := hAinj _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr ⟨y, hy, rfl⟩) hxy
  have hH := hHinj _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr ⟨y, hy, rfl⟩) hxy
  have hwa₁ : x.a.words.length = G.a.lanes := by
    have := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₁ x hx)).1
    unfold wellSized at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2.1
  have hwa₂ : y.a.words.length = G.a.lanes := by
    have := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₂ y hy)).1
    unfold wellSized at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2.1
  have hwh₁ : x.h.words.length = G.h.lanes := by
    have := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₁ x hx)).2
    unfold wellSized at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2.1
  have hwh₂ : y.h.words.length = G.h.lanes := by
    have := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h3₂ y hy)).2
    unfold wellSized at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2.1
  obtain ⟨hAw, hAs⟩ := List.append_inj hA (by rw [flatMap_fp_toBytes_length, flatMap_fp_toBytes_length, hwa₁, hwa₂])
  obtain ⟨hHw, hHs⟩ := List.append_inj hH (by rw [flatMap_fp_toBytes_length, flatMap_fp_toBytes_length, hwh₁, hwh₂])
  exact ⟨flatMap_fp_toBytes_inj (hwa₁.trans hwa₂.symm) hAw, dig_toList_inj hAs,
    flatMap_fp_toBytes_inj (hwh₁.trans hwh₂.symm) hHw, dig_toList_inj hHs⟩

/-- Helper extracting `q`, `prox`, and opened `(col, salt)` from equal `packMaskPure` bytes at identical positions. -/
theorem packMaskPure_inj (g : Geom) (size : ℕ)
    (hlim : jOutColumnsLimit g.maskChecks g.mRows g.maskPath = .ok size)
    {m₁ m₂ : Block.MaskOpening} {bs : List UInt8}
    (hq₁ : m₁.q.length = g.maskVec) (hq₂ : m₂.q.length = g.maskVec)
    (hp₁ : m₁.prox.length = g.maskVec) (hp₂ : m₂.prox.length = g.maskVec)
    (hc₁ : m₁.columns.length = g.maskChecks) (hc₂ : m₂.columns.length = g.maskChecks)
    (hw₁ : ∀ c ∈ m₁.columns, c.j < 2 ^ g.maskPath ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath)
    (hw₂ : ∀ c ∈ m₂.columns, c.j < 2 ^ g.maskPath ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath)
    (hpos : m₁.columns.map Block.Column.j = m₂.columns.map Block.Column.j)
    (hcon₁ : ∀ a ∈ m₁.columns, ∀ b ∈ m₁.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hcon₂ : ∀ a ∈ m₂.columns, ∀ b ∈ m₂.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (h1 : packMaskPure g m₁ = .ok bs) (h2 : packMaskPure g m₂ = .ok bs) :
    m₁.q = m₂.q ∧ m₁.prox = m₂.prox ∧
    (∀ a ∈ m₁.columns, ∀ b ∈ m₂.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) := by
  unfold packMaskPure at h1 h2
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h1 h2
  cases he : retainedMaskExtent g with
  | error e => rw [he] at h1; cases h1
  | ok ext =>
    rw [he] at h1 h2
    dsimp only at h1 h2
    split_ifs at h1 with hn1
    split_ifs at h2 with hn2
    cases hp1 : packCandidate (maskColumns g) (m₁.columns.flatMap encColumn) with
    | error e => rw [hp1] at h1; cases h1
    | ok c1 =>
      rw [hp1] at h1
      cases hp2 : packCandidate (maskColumns g) (m₂.columns.flatMap encColumn) with
      | error e => rw [hp2] at h2; cases h2
      | ok c2 =>
        rw [hp2] at h2
        dsimp only at h1 h2
        split_ifs at h1 with hl1
        split_ifs at h2 with hl2
        have hbs := (Except.ok.inj h1).trans (Except.ok.inj h2).symm
        simp only [List.append_assoc] at hbs
        obtain ⟨hqEq, hr1⟩ := List.append_inj hbs (by rw [encFp2s_length, encFp2s_length, hq₁, hq₂])
        obtain ⟨hpEq, hr2⟩ := List.append_inj hr1 (by rw [encFp2s_length, encFp2s_length, hp₁, hp₂])
        obtain ⟨_, hcEq⟩ := List.append_inj hr2 (by rw [leBytes_length, leBytes_length])
        let items₁ := m₁.columns.map fun c => (c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path)
        let items₂ := m₂.columns.map fun c => (c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path)
        have hfl₁ : m₁.columns.flatMap encColumn = items₁.flatMap encRec := by
          simp only [items₁, List.flatMap_map]; exact List.flatMap_congr fun c _ => encColumn_eq_encRec c
        have hfl₂ : m₂.columns.flatMap encColumn = items₂.flatMap encRec := by
          simp only [items₂, List.flatMap_map]; exact List.flatMap_congr fun c _ => encColumn_eq_encRec c
        have hinj := packCandidate_inj_payloads (maskColumns g) size hlim items₁ items₂
          (by simp [items₁, maskColumns, hc₁]) (by simp [items₂, maskColumns, hc₂])
          (fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have h := hw₁ c hc
            exact ⟨h.1, by rw [List.length_append, flatMap_fp_toBytes_length, h.2.1, c.salt.toList_length]; rfl, h.2.2⟩)
          (fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have h := hw₂ c hc
            exact ⟨h.1, by rw [List.length_append, flatMap_fp_toBytes_length, h.2.1, c.salt.toList_length]; rfl, h.2.2⟩)
          (by simpa [items₁, items₂, List.map_map, Function.comp_def] using hpos)
          (fun x hx y hy hxy => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            obtain ⟨hcol, hsal⟩ := hcon₁ a ha b hb hxy; rw [hcol, hsal])
          (fun x hx y hy hxy => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            obtain ⟨hcol, hsal⟩ := hcon₂ a ha b hb hxy; rw [hcol, hsal])
          c1 (hfl₁ ▸ hp1) (hcEq ▸ hfl₂ ▸ hp2)
        refine ⟨encFp2s_inj (hq₁.trans hq₂.symm) hqEq, encFp2s_inj (hp₁.trans hp₂.symm) hpEq, fun a ha b hb hab => ?_⟩
        have hpay := hinj _ (List.mem_map.mpr ⟨a, ha, rfl⟩) _ (List.mem_map.mpr ⟨b, hb, rfl⟩) hab
        have hca := (hw₁ a ha).2.1
        have hcb := (hw₂ b hb).2.1
        obtain ⟨hcol, hsal⟩ := List.append_inj hpay (by rw [flatMap_fp_toBytes_length, flatMap_fp_toBytes_length, hca, hcb])
        exact ⟨flatMap_fp_toBytes_inj (hca.trans hcb.symm) hcol, dig_toList_inj hsal⟩

/-- Pure injectivity of `encodeBlockJPure`: equal frame bytes recover roots, all 23 slots, `packMaskPure` bytes,
and exact `tower` bytes! -/
theorem encodeBlockJPure_inj (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start endTag : Dig)
    {f₁ f₂ : ZK60.J.Blk.JFrame} {bs : List UInt8}
    (h1 : encodeBlockJPure g rev2 k f₁ binding start endTag = .ok bs)
    (h2 : encodeBlockJPure g rev2 k f₂ binding start endTag = .ok bs) :
    f₁.aRoot = f₂.aRoot ∧ f₁.hRoot = f₂.hRoot ∧ f₁.maskRoot = f₂.maskRoot ∧
    f₁.slots = f₂.slots ∧ f₁.tower = f₂.tower ∧
    ∃ maskBs, packMaskPure g f₁.maskOpen = .ok maskBs ∧ packMaskPure g f₂.maskOpen = .ok maskBs := by
  unfold encodeBlockJPure ebPost at h1 h2
  simp only [Bind.bind, Except.bind] at h1 h2
  cases hl : ZK60.J.Blk.jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rw [hl] at h1; cases h1
  | ok lim =>
    rw [hl] at h1 h2; dsimp only at h1 h2
    split_ifs at h1 with hv1
    split_ifs at h2 with hv2
    cases hm1 : packMaskPure g f₁.maskOpen with
    | error e => rw [hm1] at h1; cases h1
    | ok m1 =>
      rw [hm1] at h1
      cases hm2 : packMaskPure g f₂.maskOpen with
      | error e => rw [hm2] at h2; cases h2
      | ok m2 =>
        rw [hm2] at h2; dsimp only at h1 h2
        split_ifs at h1 with hl1
        split_ifs at h2 with hl2
        have hv1' : g.slots.length = g.terms.length ∧ ZK60.J.Blk.jValidates g blockTowerCap f₁ = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_ne_iff] at hv1
          exact ⟨hv1.1, Bool.eq_true_of_not_eq_false hv1.2⟩
        have hv2' : g.slots.length = g.terms.length ∧ ZK60.J.Blk.jValidates g blockTowerCap f₂ = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_ne_iff] at hv2
          exact ⟨hv2.1, Bool.eq_true_of_not_eq_false hv2.2⟩
        have hvalSlots : ∀ f : ZK60.J.Blk.JFrame, ZK60.J.Blk.jValidates g blockTowerCap f = true →
            f.slots.length = (g.slots.zip g.terms).length ∧
            (∀ x ∈ (g.slots.zip g.terms).zip f.slots,
              x.2.rounds.length = x.1.1.1 + x.1.1.2.1 ∧
              (∀ r ∈ x.2.rounds, r.length = x.1.1.2.2 + 1) ∧
              x.2.terms.length = x.1.2) ∧
            f.tower.length < 2 ^ 32 := by
          intro f hv
          unfold ZK60.J.Blk.jValidates at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          have hzl : (g.slots.zip g.terms).length = g.slots.length := by simp [hv1'.1]
          refine ⟨by rw [hzl]; exact hv.1.1.1.1.1.1.1, ?_, ?_⟩
          · intro ⟨spec, sp⟩ hmem
            have hsw : (sp, spec) ∈ f.slots.zip (g.slots.zip g.terms) := by
              obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
              have hi1 : i < (g.slots.zip g.terms).length := by simp at hi; omega
              have hi2 : i < f.slots.length := by simp at hi; omega
              have hget' : (g.slots.zip g.terms)[i]'hi1 = spec ∧ f.slots[i]'hi2 = sp := by
                simpa [List.getElem_zip] using hget
              refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
              simp [List.getElem_zip, hget'.1, hget'.2]
            have h1 := hv.1.1.1.1.1.1.2 (sp, spec) hsw
            exact ⟨h1.1.1, fun r hr => h1.1.2 r hr, h1.2⟩
          · have hcap : blockTowerCap < 2 ^ 32 := by unfold blockTowerCap; decide
            omega
        have hs1 := hvalSlots f₁ hv1'.2
        have hs2 := hvalSlots f₂ hv2'.2
        have hslotsLen : (f₁.slots.flatMap encSlot).length = (f₂.slots.flatMap encSlot).length := by
          have haux : ∀ (specs : List ((ℕ × ℕ × ℕ) × ℕ)) (s₁ s₂ : List SlotProof),
              s₁.length = specs.length → s₂.length = specs.length →
              (∀ x ∈ specs.zip s₁, x.2.rounds.length = x.1.1.1 + x.1.1.2.1 ∧
                (∀ r ∈ x.2.rounds, r.length = x.1.1.2.2 + 1) ∧ x.2.terms.length = x.1.2) →
              (∀ x ∈ specs.zip s₂, x.2.rounds.length = x.1.1.1 + x.1.1.2.1 ∧
                (∀ r ∈ x.2.rounds, r.length = x.1.1.2.2 + 1) ∧ x.2.terms.length = x.1.2) →
              (s₁.flatMap encSlot).length = (s₂.flatMap encSlot).length := by
            intro specs; induction specs with
            | nil => intro s₁ s₂ h1 h2 _ _; cases s₁ <;> cases s₂ <;> simp at h1 h2 ⊢
            | cons sp rs ih =>
              intro s₁ s₂ h1 h2 ha hb
              cases s₁ with | nil => cases h1 | cons p₁ t₁ =>
              cases s₂ with | nil => cases h2 | cons p₂ t₂ =>
              have hp₁ := ha (sp, p₁) List.mem_cons_self
              have hp₂ := hb (sp, p₂) List.mem_cons_self
              simp only [List.flatMap_cons, List.length_append]
              rw [(encSlot_length sp p₁ hp₁.1 hp₁.2.1 hp₁.2.2).trans (encSlot_length sp p₂ hp₂.1 hp₂.2.1 hp₂.2.2).symm,
                ih t₁ t₂ (Nat.succ.inj h1) (Nat.succ.inj h2)
                  (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
          exact haux _ f₁.slots f₂.slots hs1.1 hs2.1 hs1.2.1 hs2.2.1
        have hbs := (Except.ok.inj h1).trans (Except.ok.inj h2).symm
        simp only [List.append_assoc] at hbs
        have h3 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left
          (List.append_cancel_left (List.append_cancel_left hbs))))
        obtain ⟨haR, h4⟩ := List.append_inj h3 (by rw [f₁.aRoot.toList_length, f₂.aRoot.toList_length])
        obtain ⟨hhR, h5⟩ := List.append_inj h4 (by rw [f₁.hRoot.toList_length, f₂.hRoot.toList_length])
        obtain ⟨hmR, h6⟩ := List.append_inj h5 (by rw [f₁.maskRoot.toList_length, f₂.maskRoot.toList_length])
        obtain ⟨hSl, h7⟩ := List.append_inj h6 hslotsLen
        -- Strip `endTag.toList` from the right, then parse `mask` and `tower` via `leBytes 4`?
        -- Wait: `m1` starts with `encFp2s q ++ encFp2s prox ++ leBytes 4 c1.length ++ c1`, so its length is known from `leBytes 4`!
        have hmLen : ∀ m mo, packMaskPure g mo = .ok m →
            mo.q.length = g.maskVec → mo.prox.length = g.maskVec →
            ∃ c, c.length < 2 ^ 32 ∧ m = encFp2s mo.q ++ encFp2s mo.prox ++ leBytes 4 c.length ++ c := by
          intro m mo hm hq hp
          unfold packMaskPure at hm; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hm
          cases he : retainedMaskExtent g with
          | error e => rw [he] at hm; cases hm
          | ok ext =>
            rw [he] at hm; dsimp only at hm
            split_ifs at hm with hn
            cases hpk : packCandidate (maskColumns g) (mo.columns.flatMap encColumn) with
            | error e => rw [hpk] at hm; cases hm
            | ok c =>
              rw [hpk] at hm; dsimp only at hm
              split_ifs at hm with hsz
              exact ⟨c, by omega, (Except.ok.inj hm).symm⟩
        have hmo1 : f₁.maskOpen.q.length = g.maskVec ∧ f₁.maskOpen.prox.length = g.maskVec := by
          have hv := hv1'.2; unfold ZK60.J.Blk.jValidates at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact ⟨hv.1.1.1.1.1.2, hv.1.1.1.1.2⟩
        have hmo2 : f₂.maskOpen.q.length = g.maskVec ∧ f₂.maskOpen.prox.length = g.maskVec := by
          have hv := hv2'.2; unfold ZK60.J.Blk.jValidates at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact ⟨hv.1.1.1.1.1.2, hv.1.1.1.1.2⟩
        obtain ⟨c1, hc1Lt, hm1Eq⟩ := hmLen m1 f₁.maskOpen hm1 hmo1.1 hmo1.2
        obtain ⟨c2, hc2Lt, hm2Eq⟩ := hmLen m2 f₂.maskOpen hm2 hmo2.1 hmo2.2
        rw [hm1Eq, hm2Eq] at h7
        simp only [List.append_assoc] at h7
        obtain ⟨hqEq, h8⟩ := List.append_inj h7 (by rw [encFp2s_length, encFp2s_length, hmo1.1, hmo2.1])
        obtain ⟨hpEq, h9⟩ := List.append_inj h8 (by rw [encFp2s_length, encFp2s_length, hmo1.2, hmo2.2])
        obtain ⟨hlcEq, h10⟩ := List.append_inj h9 (by rw [leBytes_length, leBytes_length])
        have hcLenEq : c1.length = c2.length := leBytes_inj 4 hc1Lt hc2Lt hlcEq
        obtain ⟨hcEq, h11⟩ := List.append_inj h10 hcLenEq
        obtain ⟨hltEq, h12⟩ := List.append_inj h11 (by rw [leBytes_length, leBytes_length])
        have htLenEq : f₁.tower.length = f₂.tower.length := leBytes_inj 4 hs1.2.2 hs2.2.2 hltEq
        obtain ⟨htowEq, _⟩ := List.append_inj h12 htLenEq
        have hmEq : m1 = m2 := by rw [hm1Eq, hm2Eq, hqEq, hpEq, hlcEq, hcEq]
        exact ⟨dig_toList_inj haR, dig_toList_inj hhR, dig_toList_inj hmR,
          encSlots_inj _ hs1.1 hs2.1 hs1.2.1 hs2.2.1 hSl, htowEq, m1, rfl, by rw [hmEq]⟩

/-- Length-prefixed packed group equality helper: if `clear₁ ++ leBytes 4 c₁.length ++ c₁ ++ rest₁ = clear₂ ++ leBytes 4 c₂.length ++ c₂ ++ rest₂`
with `clear₁.length = clear₂.length` and `c₁.length, c₂.length < 2^32`, then `clear₁ = clear₂ ∧ c₁ = c₂ ∧ rest₁ = rest₂`. -/
theorem packedGroup_append_inj {cl₁ cl₂ c₁ c₂ r₁ r₂ : List UInt8}
    (hcl : cl₁.length = cl₂.length) (hc₁ : c₁.length < 2 ^ 32) (hc₂ : c₂.length < 2 ^ 32)
    (h : cl₁ ++ leBytes 4 c₁.length ++ c₁ ++ r₁ = cl₂ ++ leBytes 4 c₂.length ++ c₂ ++ r₂) :
    cl₁ = cl₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hcl
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [leBytes_length, leBytes_length])
  have hclen : c₁.length = c₂.length := leBytes_inj 4 hc₁ hc₂ h3
  obtain ⟨h5, h6⟩ := List.append_inj h4 hclen
  exact ⟨h1, h5, h6⟩

end WireInj

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxD : Columns := ⟨2, 1, 2⟩
private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxItem (pos : ℕ) (w s p0 p1 : UInt8) : ℕ × List UInt8 × List Dig :=
  (pos, (Fp.new (UInt64.ofNat w.toNat)).toBytes ++ (fxDig s).toList, [fxDig p0, fxDig p1])

theorem b1PackRes_fixture :
    (packCandidate fxD ([fxItem 0 1 10 20 30, fxItem 2 2 11 21 31].flatMap encRec)).isOk = true ∧
    frontierCount 2 [0, 2] = 2 ∧
    (packCandidate fxD ([fxItem 0 1 10 20 30, fxItem 2 2 11 21 31].flatMap encRec) ≠
     packCandidate fxD ([fxItem 0 9 10 20 30, fxItem 2 2 11 21 31].flatMap encRec)) := by
  have hlim : jOutColumnsLimit fxD.count fxD.rows fxD.depth = .ok 224 := by decide
  have hwell : ∀ w : UInt8, ∀ x ∈ [fxItem 0 w 10 20 30, fxItem 2 2 11 21 31],
      x.1 < 2 ^ fxD.depth ∧ x.2.1.length = 8 * fxD.rows + 32 ∧ x.2.2.length = fxD.depth := by
    intro w x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      exact ⟨by simp [fxItem, fxD], by simp [fxItem, fxD, fp_toBytes_length, fxDig], rfl⟩
  obtain ⟨cols, fr, _, _, _, _, hpk⟩ := packCandidate_ok_of_items fxD 224 hlim
    [fxItem 0 1 10 20 30, fxItem 2 2 11 21 31] rfl (hwell 1)
  refine ⟨by rw [hpk]; rfl, by decide, fun heq => ?_⟩
  have hpk2 : packCandidate fxD ([fxItem 0 9 10 20 30, fxItem 2 2 11 21 31].flatMap encRec) =
      .ok (([fxItem 0 1 10 20 30, fxItem 2 2 11 21 31].map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cols.flatten ++ fr) :=
    heq.symm.trans hpk
  have hinj := packCandidate_inj_payloads fxD 224 hlim
    [fxItem 0 1 10 20 30, fxItem 2 2 11 21 31] [fxItem 0 9 10 20 30, fxItem 2 2 11 21 31]
    rfl rfl (hwell 1) (hwell 9) rfl
    (fun a ha b hb hab => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [fxItem])
    (fun a ha b hb hab => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [fxItem])
    _ hpk hpk2 (fxItem 0 1 10 20 30) List.mem_cons_self (fxItem 0 9 10 20 30) List.mem_cons_self rfl
  have h19 : (1 : UInt8) = 9 := by
    have hfp := fp_toBytes_inj ((List.append_inj hinj (by simp [fp_toBytes_length])).1)
    have hval := congrArg (fun f : Fp => f.v.toNat) hfp
    simp [Fp.new, P64] at hval
  cases h19

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := UInt8
  premises w := w = 1
  honestAccepts w :=
    (packCandidate fxD ([fxItem 0 w 10 20 30, fxItem 2 2 11 21 31].flatMap encRec)).isOk = true ∧
    frontierCount 2 [0, 2] = 2 ∧
    (packCandidate fxD ([fxItem 0 w 10 20 30, fxItem 2 2 11 21 31].flatMap encRec) ≠
     packCandidate fxD ([fxItem 0 9 10 20 30, fxItem 2 2 11 21 31].flatMap encRec))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : UInt8), rfl, b1PackRes_fixture⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1PackRes
