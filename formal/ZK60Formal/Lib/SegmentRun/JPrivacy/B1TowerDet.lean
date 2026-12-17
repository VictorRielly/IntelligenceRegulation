/-
Route (b1), D110: tower-level `ptAt` determinism and opened-column provenance for
`foldRoundsFixedProg`, `laterRungFixedProg`, `baseLineFixedProg`, `suffixFixedProg`,
`blockTowerFixedProgGen`, and `jointTowerFixedProgGen`, with opaque tree IDs (`tid2..tidM`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1WireDet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerDet

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding trChallengeFp2Keyed_res trChallengeFp2VecKeyed_res trSqueezeVecKeyed_res
  trAbsorbVecsFixed_res scProveFixedProg_ptLen slotProveFixedProg_ptLen trAbsorbVecsFixed_ptLen
  zkBMaskFixedProg_ptLen openingAuditFixedProg_ptLen
open ZK60.B6b.TowerExec (Shp Trans LaterGeo JointGeo FirstGeo Col Opened LaterP BaseCol BaseP LaterTail FoldP
  OldCol FirstRungP BlockSrc SiteJ Batch canon padded towerMagic dbl shrink genTarget eqW dot srcCol)
open ZK60.J (blocks sites)
open ZK60.J.Blk (laterV2)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins physicalRows
  sourceRowsOk sourceRowsOkWith encodeCoeffRow switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo jOutColumnsLimit)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (AllCanon SwitchCoinsOk BaseCoinsOk TowerCoinsOk)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity encFp2s_length
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1WireDet hiding nonVacuitySpec nonVacuity

open private vget wantMask from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private stepCoefficients transmitted from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
open private blkG_geom_ok jntG_geom_ok trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ## 1. Opening Provenance Helpers & `foldRoundsFixedProg_ptAt_det` -/

section FoldAndOpen

/-- `openAt` on an `OracleWell` oracle yields exact `(words, salt)` provenance at every opened position. -/
theorem openAt_levelsOfV_col {s : Shp} {src : SourceRows} {od : OracleData} {v : ℕ → Dig} {base : ℕ}
    (hod : OracleWell s od v base) (pos : List ℕ) (hpos : ∀ p ∈ pos, p < 2 ^ s.codeLog) :
    ∃ cols : List Opened,
      openAt ⟨src, od⟩ pos = some cols ∧
      cols.length = pos.length ∧
      cols.map Opened.pos = pos ∧
      ∀ o ∈ cols,
        o.pos < 2 ^ s.codeLog ∧
        o.col.words = od.rows.map (fun row => vget row o.pos) ∧
        o.col.salt = od.salts o.pos ∧
        o.col.words.length = s.lanes ∧
        o.col.path.length = s.codeLog ∧
        ∀ w ∈ o.col.words, w.v < P64 := by
  induction pos with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    have hp : p < 2 ^ s.codeLog := hpos p List.mem_cons_self
    cases od with | mk shp root rows salts tree =>
    have hshp : shp = s := hod.shape
    have hrl : rows.length = s.lanes := hod.rowsLen
    have htr : tree = merkleLevelsToArrays (levelsOfV v s.codeLog base) := hod.tree
    have hwlt : ∀ row ∈ rows, ∀ j, (vget row j).v < P64 := hod.wordsLt
    subst hshp; subst htr
    obtain ⟨path, hplen, hopen⟩ := proverCommit_opening_levelsOfV shp root rows salts v base p hp
    obtain ⟨colsR, hrest, hrlen, hrmap, hrall⟩ := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p, ⟨rows.map (fun row => vget row p), salts p, path⟩⟩ :: colsR, ?_, by simp [hrlen], by simp [hrmap], ?_⟩
    · unfold openAt at hrest ⊢
      simp only [List.mapM_cons, hopen, Option.map_some, Bind.bind, Option.bind_some, hrest, Pure.pure]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hm
      · refine ⟨hp, rfl, rfl, by rw [List.length_map, hrl], hplen, fun w hw => ?_⟩
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
        exact hwlt row hrow p
      · exact hrall o hm

/-- Pairwise opening (`BaseCol` / `OldCol`) on two `OracleWell` oracles yields exact `(words, salt)` provenance. -/
theorem pairOpen_levelsOfV_col {α : Type} (mk : ℕ → Col → Col → α) (getPos : α → ℕ)
    (getC1 getC2 : α → Col)
    (hget : ∀ p c1 c2, getPos (mk p c1 c2) = p ∧ getC1 (mk p c1 c2) = c1 ∧ getC2 (mk p c1 c2) = c2)
    {s₁ s₂ : Shp} {od₁ od₂ : OracleData} {v : ℕ → Dig} {b₁ b₂ : ℕ}
    (hod₁ : OracleWell s₁ od₁ v b₁) (hod₂ : OracleWell s₂ od₂ v b₂)
    (pos : List ℕ) (hpos₁ : ∀ p ∈ pos, p < 2 ^ s₁.codeLog) (hpos₂ : ∀ p ∈ pos, p < 2 ^ s₂.codeLog) :
    ∃ cols : List α,
      (pos.mapM fun p => do
        let c₁ ← ProverCommit.opening od₁ p
        let c₂ ← ProverCommit.opening od₂ p
        some (mk p c₁ c₂)) = some cols ∧
      cols.length = pos.length ∧
      cols.map getPos = pos ∧
      ∀ o ∈ cols,
        getPos o < 2 ^ s₁.codeLog ∧ getPos o < 2 ^ s₂.codeLog ∧
        (getC1 o).words = od₁.rows.map (fun r => vget r (getPos o)) ∧
        (getC1 o).salt = od₁.salts (getPos o) ∧
        (getC1 o).words.length = s₁.lanes ∧ (getC1 o).path.length = s₁.codeLog ∧
        (∀ w ∈ (getC1 o).words, w.v < P64) ∧
        (getC2 o).words = od₂.rows.map (fun r => vget r (getPos o)) ∧
        (getC2 o).salt = od₂.salts (getPos o) ∧
        (getC2 o).words.length = s₂.lanes ∧ (getC2 o).path.length = s₂.codeLog ∧
        (∀ w ∈ (getC2 o).words, w.v < P64) := by
  induction pos with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    have hp₁ := hpos₁ p List.mem_cons_self
    have hp₂ := hpos₂ p List.mem_cons_self
    cases od₁ with | mk shp₁ rt₁ rs₁ sa₁ tr₁ =>
    cases od₂ with | mk shp₂ rt₂ rs₂ sa₂ tr₂ =>
    have hshp₁ : shp₁ = s₁ := hod₁.shape; have hrl₁ : rs₁.length = s₁.lanes := hod₁.rowsLen
    have htr₁ : tr₁ = merkleLevelsToArrays (levelsOfV v s₁.codeLog b₁) := hod₁.tree
    have hw₁ : ∀ row ∈ rs₁, ∀ j, (vget row j).v < P64 := hod₁.wordsLt
    have hshp₂ : shp₂ = s₂ := hod₂.shape; have hrl₂ : rs₂.length = s₂.lanes := hod₂.rowsLen
    have htr₂ : tr₂ = merkleLevelsToArrays (levelsOfV v s₂.codeLog b₂) := hod₂.tree
    have hw₂ : ∀ row ∈ rs₂, ∀ j, (vget row j).v < P64 := hod₂.wordsLt
    subst hshp₁; subst htr₁; subst hshp₂; subst htr₂
    obtain ⟨pa₁, hpl₁, hop₁⟩ := proverCommit_opening_levelsOfV shp₁ rt₁ rs₁ sa₁ v b₁ p hp₁
    obtain ⟨pa₂, hpl₂, hop₂⟩ := proverCommit_opening_levelsOfV shp₂ rt₂ rs₂ sa₂ v b₂ p hp₂
    obtain ⟨colsR, hrest, hrlen, hrmap, hrall⟩ := ih
      (fun q hq => hpos₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpos₂ q (List.mem_cons_of_mem _ hq))
    refine ⟨mk p ⟨rs₁.map (fun r => vget r p), sa₁ p, pa₁⟩ ⟨rs₂.map (fun r => vget r p), sa₂ p, pa₂⟩ :: colsR,
      ?_, by simp [hrlen], by simp [(hget _ _ _).1, hrmap], ?_⟩
    · rw [List.mapM_cons, hrest]
      simp only [Bind.bind, hop₁, hop₂, Option.bind_some, Pure.pure]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hm
      · obtain ⟨hg0, hg1, hg2⟩ := hget p ⟨rs₁.map (fun r => vget r p), sa₁ p, pa₁⟩ ⟨rs₂.map (fun r => vget r p), sa₂ p, pa₂⟩
        rw [hg0, hg1, hg2]
        refine ⟨hp₁, hp₂, rfl, rfl, by rw [List.length_map, hrl₁], hpl₁, ?_, rfl, rfl, by rw [List.length_map, hrl₂], hpl₂, ?_⟩
        · intro w hw; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw; exact hw₁ r hr p
        · intro w hw; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw; exact hw₂ r hr p
      · exact hrall o hm

private theorem mapM_zip_congr {α β γ : Type} (f : α × β → Option γ) :
    ∀ {xs : List α} {ys₁ ys₂ : List β} (h1 : ys₁.length = xs.length) (h2 : ys₂.length = xs.length),
      (∀ (i : ℕ) (h : i < xs.length), f (xs[i], ys₁[i]'(h1 ▸ h)) = f (xs[i], ys₂[i]'(h2 ▸ h))) →
      (List.zip xs ys₁).mapM f = (List.zip xs ys₂).mapM f
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | x :: xs, y₁ :: ys₁, y₂ :: ys₂, h1, h2, hcon => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    have hhead : f (x, y₁) = f (x, y₂) := hcon 0 (Nat.zero_lt_succ _)
    have htail : (List.zip xs ys₁).mapM f = (List.zip xs ys₂).mapM f :=
      mapM_zip_congr f (Nat.succ.inj h1) (Nat.succ.inj h2) fun i hi => hcon (i + 1) (Nat.succ_lt_succ hi)
    rw [hhead, htail]

/-- `foldRoundsFixedProg` `ptAt` + output `(point, sum, tr)` determinism from equal emitted round words! -/
theorem foldRoundsFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (k : ℕ)
    (u₁ u₂ : List Fp2) (eps : Fp2) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (s₁ s₂ : RoundState) (base : ℕ),
      s₁.point = s₂.point → s₁.sum = s₂.sum → s₁.tr = s₂.tr →
      ((foldRoundsFixedProg Lq hL20 tk k u₁ eps n s₁).res H v base).1 =
        ((foldRoundsFixedProg Lq hL20 tk k u₂ eps n s₂).res H v base).1 →
      ((foldRoundsFixedProg Lq hL20 tk k u₁ eps n s₁).res H v base).2.point =
        ((foldRoundsFixedProg Lq hL20 tk k u₂ eps n s₂).res H v base).2.point ∧
      ((foldRoundsFixedProg Lq hL20 tk k u₁ eps n s₁).res H v base).2.sum =
        ((foldRoundsFixedProg Lq hL20 tk k u₂ eps n s₂).res H v base).2.sum ∧
      ((foldRoundsFixedProg Lq hL20 tk k u₁ eps n s₁).res H v base).2.tr =
        ((foldRoundsFixedProg Lq hL20 tk k u₂ eps n s₂).res H v base).2.tr ∧
      ∀ j, (foldRoundsFixedProg Lq hL20 tk k u₁ eps n s₁).ptAt H v base j =
        (foldRoundsFixedProg Lq hL20 tk k u₂ eps n s₂).ptAt H v base j
  | 0, s₁, s₂, _, hpt, hsum, htr, _ => ⟨hpt, hsum, htr, fun _ => rfl⟩
  | n + 1, s₁, s₂, base, hpt, hsum, htr, hrds => by
    have hstep : ∀ (u : List Fp2) (s : RoundState),
        (foldRoundsFixedProg Lq hL20 tk k u eps (n + 1) s).res H v base =
          let w := transmitted (stepCoefficients k u eps s)
          let r1 := challengeFp2Of (v (base + 1))
          let t2 : Tr := ⟨v (base + 1), s.tr.counter + 1, tk.key⟩
          let nxt : RoundState := ⟨s.point ++ [r1],
            w.1.add (r1.mul (((s.sum.sub (dbl w.1)).sub w.2).add (r1.mul w.2))),
            t2, shrink s.coeff r1, shrink s.data r1, shrink s.pads r1⟩
          (w :: ((foldRoundsFixedProg Lq hL20 tk k u eps n nxt).res H v (base + 1 + 1)).1,
            ((foldRoundsFixedProg Lq hL20 tk k u eps n nxt).res H v (base + 1 + 1)).2) := fun u s => by
      conv_lhs => unfold foldRoundsFixedProg
      rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key s.tr _ _ _),
          trAbsorbKeyed_res Lq hL20 tk.key s.tr _ _ _ H v base,
          PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _),
          trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 1),
          PProg.res_andThen H v _ _ (2 * n) (base + 1 + 1) (foldRoundsFixedProg_ptLen Lq hL20 tk k u eps n _)]
      rfl
    rw [hstep u₁ s₁, hstep u₂ s₂] at hrds ⊢
    dsimp only at hrds ⊢
    obtain ⟨hwEq, htail⟩ := List.cons.inj hrds
    let w₁ := transmitted (stepCoefficients k u₁ eps s₁)
    let w₂ := transmitted (stepCoefficients k u₂ eps s₂)
    let r1 := challengeFp2Of (v (base + 1))
    let t2₁ : Tr := ⟨v (base + 1), s₁.tr.counter + 1, tk.key⟩
    let t2₂ : Tr := ⟨v (base + 1), s₂.tr.counter + 1, tk.key⟩
    let nxt₁ : RoundState := ⟨s₁.point ++ [r1],
      w₁.1.add (r1.mul (((s₁.sum.sub (dbl w₁.1)).sub w₁.2).add (r1.mul w₁.2))),
      t2₁, shrink s₁.coeff r1, shrink s₁.data r1, shrink s₁.pads r1⟩
    let nxt₂ : RoundState := ⟨s₂.point ++ [r1],
      w₂.1.add (r1.mul (((s₂.sum.sub (dbl w₂.1)).sub w₂.2).add (r1.mul w₂.2))),
      t2₂, shrink s₂.coeff r1, shrink s₂.data r1, shrink s₂.pads r1⟩
    have hnPt : nxt₁.point = nxt₂.point := by dsimp only [nxt₁, nxt₂]; rw [hpt]
    have hnSum : nxt₁.sum = nxt₂.sum := by dsimp only [nxt₁, nxt₂, w₁, w₂]; rw [hsum, hwEq]
    have hnTr : nxt₁.tr = nxt₂.tr := by dsimp only [nxt₁, nxt₂, t2₁, t2₂]; rw [htr]
    obtain ⟨hfp, hfs, hft, hfPt⟩ :=
      foldRoundsFixedProg_ptAt_det Lq hL20 tk k u₁ u₂ eps H v n nxt₁ nxt₂ (base + 1 + 1) hnPt hnSum hnTr htail
    refine ⟨hfp, hfs, hft, fun j => ?_⟩
    conv_lhs => unfold foldRoundsFixedProg
    conv_rhs => unfold foldRoundsFixedProg
    refine ptAt_andThen_congr H v rfl
      (trAbsorbKeyed_ptLen Lq hL20 tk.key s₁.tr _ _ _)
      (trAbsorbKeyed_ptLen Lq hL20 tk.key s₂.tr _ _ _)
      (trAbsorbKeyed_res Lq hL20 tk.key s₁.tr _ _ _ H v base).symm
      (trAbsorbKeyed_res Lq hL20 tk.key s₂.tr _ _ _ H v base).symm
      (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 tk.key (congrArg Tr.state htr) _ _ (by rw [hwEq]) H v base j)
      (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _)
      (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _)
      (trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 1)).symm
      (trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 1)).symm
      (fun _ => by rw [htr]) (fun _ => ?_)
    cases hrr₁ : (foldRoundsFixedProg Lq hL20 tk k u₁ eps n nxt₁).res H v (base + 1 + 1) with
    | mk rs1 st1 =>
      cases hrr₂ : (foldRoundsFixedProg Lq hL20 tk k u₂ eps n nxt₂).res H v (base + 1 + 1) with
      | mk rs2 st2 =>
        exact ptAt_andThen_congr H v rfl
          (foldRoundsFixedProg_ptLen Lq hL20 tk k u₁ eps n nxt₁)
          (foldRoundsFixedProg_ptLen Lq hL20 tk k u₂ eps n nxt₂)
          hrr₁.symm hrr₂.symm
          (fun _ => hfPt j)
          (fun _ => ptAt_ret_congr H v _ _ _ _)

end FoldAndOpen

/-! ## 2. `laterRungFixedProg`, `baseLineFixedProg`, and `suffixFixedProg` `ptAt` Determinism -/

section SuffixDet

/-- Flat zero-`let` unpacking of `(laterRungFixedProg ...).res H v base = (lp, next, outB)`. -/
private theorem laterRungFixedProg_unpack (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {lp : LaterP} {next : Committed} {outB : Batch}
    (hr : (laterRungFixedProg Lq hL20 cs tk nttLog T tidNxt data batch coins).res H v base = (lp, next, outB)) :
    ∃ (t0 : Tr) (rFold : List (Fp2 × Fp2) × RoundState) (odNxt : OracleData)
      (rIdx : List ℕ × Tr) (t3 : Tr) (rDr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr),
      (trAbsOpsFixedProg Lq hL20 tk batch.tr
        (laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)))
        (laterT0Ops_lab64 T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)))).res H v base = t0 ∧
      (foldRoundsFixedProg Lq hL20 tk T.src.rowVars (data.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) T.src.rowVars
        ⟨[], (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch.target),
          ⟨v (base + 5), t0.counter + 1, tk.key⟩,
          padded T.src batch.weights, padded T.src data.source.data,
          data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res H v (base + 5 + 1) = rFold ∧
      (commitTowerTreeFixedProg Lq hL20 cs tidNxt T.nxt T.nxt.maskWords
        ((switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩) coins.salts).res H v
        (base + 5 + 1 + 2 * T.src.rowVars) = odNxt ∧
      (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain
        ⟨v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt), rFold.2.tr.counter, tk.key⟩).res H v
        (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1) = rIdx ∧
      (trAbsOpsFixedProg Lq hL20 tk rIdx.2
        (padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum
          (((List.zip rIdx.1 ((openAt data rIdx.1).getD [])).mapM fun x =>
            (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu => (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum _))).res H v
        (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4) = t3 ∧
      (drawsFixedProg Lq hL20 tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel) rFold.2.sum
        (((List.zip rIdx.1 ((openAt data rIdx.1).getD [])).mapM fun x =>
          (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu => (x.1, fu.1, fu.2)).getD [])).res H v
        (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks)) = rDr ∧
      odNxt = ⟨T.nxt, (levelsOfV v (jTreeDepth tidNxt) (base + 5 + 1 + 2 * T.src.rowVars)).getRoot,
        (physicalRows T.nxt T.nxt.maskWords ((switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩)).map (fun r => encodeCoeffRow T.nxt r.1 r.2),
        coins.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidNxt) (base + 5 + 1 + 2 * T.src.rowVars))⟩ ∧
      lp = ⟨odNxt.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), rFold.1⟩, (openAt data rIdx.1).getD []⟩ ∧
      next = ⟨(switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩, odNxt⟩ ∧
      outB.target = rDr.2.1 ∧
      outB.tr = rDr.2.2.2 := by
  unfold laterRungFixedProg at hr
  rw [PProg.res_andThen H v _ _ 5 base (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _)] at hr
  cases ht0 : (trAbsOpsFixedProg Lq hL20 tk batch.tr _ _).res H v base with | mk st0 c0 k0 =>
  rw [ht0] at hr; dsimp only at hr
  rw [PProg.res_andThen H v _ _ 1 (base + 5) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _),
      trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 5)] at hr
  rw [PProg.res_andThen H v _ _ (2 * T.src.rowVars) (base + 5 + 1) (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _)] at hr
  cases hrf : (foldRoundsFixedProg Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _).res H v (base + 5 + 1) with | mk rds stf =>
  rw [hrf] at hr; dsimp only at hr
  rw [PProg.res_andThen H v _ _ (treePtLen tidNxt) (base + 5 + 1 + 2 * T.src.rowVars) (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidNxt T.nxt T.nxt.maskWords _ _)] at hr
  cases hod : (commitTowerTreeFixedProg Lq hL20 cs tidNxt T.nxt T.nxt.maskWords _ _).res H v (base + 5 + 1 + 2 * T.src.rowVars) with | mk sh rt rw0 sa tr0 =>
  have hodVal : OracleData.mk sh rt rw0 sa tr0 = ⟨T.nxt, (levelsOfV v (jTreeDepth tidNxt) (base + 5 + 1 + 2 * T.src.rowVars)).getRoot,
      (physicalRows T.nxt T.nxt.maskWords ((switchPack T.src T.nxt stf data.source.u coins).getD ⟨[], [], []⟩)).map (fun r => encodeCoeffRow T.nxt r.1 r.2),
      coins.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidNxt) (base + 5 + 1 + 2 * T.src.rowVars))⟩ := by
    rw [← hod]; exact commitTowerTreeFixedProg_res Lq hL20 cs tidNxt T.nxt T.nxt.maskWords _ _ H v _
  rw [hod] at hr; dsimp only at hr
  rw [PProg.res_andThen H v _ _ 1 (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt) (trAbsorbKeyed_ptLen Lq hL20 tk.key _ _ _ _),
      trAbsorbKeyed_res Lq hL20 tk.key _ _ _ _ H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt)] at hr
  rw [PProg.res_andThen H v _ _ ((T.src.checks + 3) / 4) (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1) (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain _)] at hr
  cases hidx : (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain _).res H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1) with | mk pos tIdx =>
  rw [hidx] at hr; dsimp only at hr
  rw [PProg.res_andThen H v _ _ (1 + 2 * T.src.checks) (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4) (trAbsOpsFixedProg_pad_ptLen hL20 tk (1 + 2 * T.src.checks) _ _ _)] at hr
  cases ht3 : (trAbsOpsFixedProg Lq hL20 tk tIdx _ _).res H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4) with | mk st3 c3 k3 =>
  rw [ht3] at hr
  rw [PProg.res_andThen H v _ _ (2 + 2 * T.src.checks) (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks)) (drawsFixedProg_ptLen Lq hL20 tk T.src.checks _ _ _ _ _)] at hr
  cases hdr : (drawsFixedProg Lq hL20 tk T.src.checks _ _ _ _ _).res H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks)) with | mk sc rest =>
  rw [hdr] at hr; dsimp only [PProg.res] at hr
  have ⟨hlp, hr'⟩ := Prod.mk.inj hr
  have ⟨hnxt, hout⟩ := Prod.mk.inj hr'
  exact ⟨⟨st0, c0, k0⟩, (rds, stf), ⟨sh, rt, rw0, sa, tr0⟩, (pos, tIdx), ⟨st3, c3, k3⟩, (sc, rest),
    rfl, hrf, hod, hidx, ht3, hdr, hodVal, hlp.symm, hnxt.symm, congrArg Batch.target hout.symm, congrArg Batch.tr hout.symm⟩

/-- Output determinism and opened-column provenance for `laterRungFixedProg` (independent of `j` and `tidNxt` leaves). -/
theorem laterRungFixedProg_det_out (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (hNxtD : T.nxt.codeLog = jTreeDepth tidNxt) (hSrc64 : T.src.codeLog ≤ 64)
    (hWM : wantMask T.src = true) (hG : SwitchGeomOk T.src T.nxt)
    (data₁ data₂ : Committed) (hSrcW₁ : SourceWell T.src T.src.maskWords data₁.source)
    (hSrcW₂ : SourceWell T.src T.src.maskWords data₂.source)
    (bSrc₁ bSrc₂ : ℕ) (batch₁ batch₂ : Batch) (coins₁ coins₂ : SwitchCoins)
    (hCo₁ : SwitchCoinsOk T.src T.nxt (if wantMask T.nxt then T.nxt.maskWords + T.nxt.pads else 0) coins₁)
    (hCo₂ : SwitchCoinsOk T.src T.nxt (if wantMask T.nxt then T.nxt.maskWords + T.nxt.pads else 0) coins₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hDataOd₁ : OracleWell T.src data₁.oracle v bSrc₁) (hDataOd₂ : OracleWell T.src data₂.oracle v bSrc₂)
    (hRoot : data₁.oracle.root = data₂.oracle.root)
    (hTgt : batch₁.target = batch₂.target) (hTr : batch₁.tr = batch₂.tr)
    {lp₁ lp₂ : LaterP} {next₁ next₂ : Committed} {outB₁ outB₂ : Batch}
    (hr₁ : (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt data₁ batch₁ coins₁).res H v base = (lp₁, next₁, outB₁))
    (hr₂ : (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt data₂ batch₂ coins₂).res H v base = (lp₂, next₂, outB₂))
    (hLp : lp₁ = lp₂) :
    next₁.oracle.root = next₂.oracle.root ∧
    outB₁.target = outB₂.target ∧
    outB₁.tr = outB₂.tr ∧
    SourceWell T.nxt T.nxt.maskWords next₁.source ∧
    SourceWell T.nxt T.nxt.maskWords next₂.source ∧
    OracleWell T.nxt next₁.oracle v (base + laterRungTreeOff T) ∧
    OracleWell T.nxt next₂.oracle v (base + laterRungTreeOff T) ∧
    next₁.oracle.salts = coins₁.salts ∧
    next₂.oracle.salts = coins₂.salts ∧
    next₁.oracle.rows = (physicalRows T.nxt T.nxt.maskWords next₁.source).map (fun r => encodeCoeffRow T.nxt r.1 r.2) ∧
    next₂.oracle.rows = (physicalRows T.nxt T.nxt.maskWords next₂.source).map (fun r => encodeCoeffRow T.nxt r.1 r.2) ∧
    (∀ p ∈ decodeChIdx T.src.domain T.src.checks
        ((List.range ((T.src.checks + 3) / 4)).map fun k => v (base + laterRungIdxOff T tidNxt + k)),
      data₁.oracle.rows.map (fun r => vget r p) = data₂.oracle.rows.map (fun r => vget r p) ∧
      data₁.oracle.salts p = data₂.oracle.salts p) := by
  have hsh₁ := laterRungFixedProg_res_shape hL20 cs₁ tk nttLog T tidNxt hNxtD hSrc64 hWM hG data₁ hSrcW₁ bSrc₁ batch₁ coins₁ hCo₁ H v base hDataOd₁
  have hsh₂ := laterRungFixedProg_res_shape hL20 cs₂ tk nttLog T tidNxt hNxtD hSrc64 hWM hG data₂ hSrcW₂ bSrc₂ batch₂ coins₂ hCo₂ H v base hDataOd₂
  rw [hr₁] at hsh₁; rw [hr₂] at hsh₂; dsimp only at hsh₁ hsh₂
  obtain ⟨t0₁, rFold₁, odNxt₁, rIdx₁, t3₁, rDr₁, ht0₁, hrf₁, hod₁, hidx₁, ht3₁, hdr₁, hodV₁, hlp₁, hnxt₁, hot₁, hotr₁⟩ :=
    laterRungFixedProg_unpack Lq hL20 cs₁ tk nttLog T tidNxt data₁ batch₁ coins₁ H v base hr₁
  obtain ⟨t0₂, rFold₂, odNxt₂, rIdx₂, t3₂, rDr₂, ht0₂, hrf₂, hod₂, hidx₂, ht3₂, hdr₂, hodV₂, hlp₂, hnxt₂, hot₂, hotr₂⟩ :=
    laterRungFixedProg_unpack Lq hL20 cs₂ tk nttLog T tidNxt data₂ batch₂ coins₂ H v base hr₂
  have hlp12 := hlp₁.symm.trans (hLp.trans hlp₂)
  obtain ⟨_, hfoldEq, hcolsEq⟩ := LaterP.mk.inj hlp12
  obtain ⟨hsumEq, hrdsEq⟩ := FoldP.mk.inj hfoldEq
  have ht0Eq : t0₁ = t0₂ := by rw [← ht0₁, ← ht0₂, hTr, hRoot, hTgt, hsumEq]
  subst ht0Eq
  obtain ⟨hfPt, hfSum, hfTr, _⟩ :=
    foldRoundsFixedProg_ptAt_det Lq hL20 tk T.src.rowVars (data₁.source.u.take T.src.maskWords)
      (data₂.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) H v T.src.rowVars
      ⟨[], (maskCubeSum T.src.rowVars (data₁.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch₁.target),
        ⟨v (base + 5), t0₁.counter + 1, tk.key⟩, padded T.src batch₁.weights, padded T.src data₁.source.data,
        data₁.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩
      ⟨[], (maskCubeSum T.src.rowVars (data₂.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch₂.target),
        ⟨v (base + 5), t0₁.counter + 1, tk.key⟩, padded T.src batch₂.weights, padded T.src data₂.source.data,
        data₂.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩
      (base + 5 + 1) rfl (by dsimp only; rw [hsumEq, hTgt]) rfl (by rw [hrf₁, hrf₂]; exact hrdsEq)
  rw [hrf₁, hrf₂] at hfPt hfSum hfTr
  have hrIdxEq : rIdx₁ = rIdx₂ := by rw [← hidx₁, ← hidx₂, hfTr]
  subst hrIdxEq
  have ht3Eq : t3₁ = t3₂ := by rw [← ht3₁, ← ht3₂, hfPt, hfSum, hcolsEq]
  subst ht3Eq
  have hrDrEq : rDr₁ = rDr₂ := by rw [← hdr₁, ← hdr₂, hfPt, hfSum, hcolsEq]
  subst hrDrEq
  have hbIdxEq : base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 = base + laterRungIdxOff T tidNxt := by
    unfold laterRungIdxOff laterRungTreeOff; omega
  let pos := decodeChIdx T.src.domain T.src.checks ((List.range ((T.src.checks + 3) / 4)).map fun k => v (base + laterRungIdxOff T tidNxt + k))
  have hrIdx1Eq : rIdx₁.1 = pos := by rw [← hidx₁, chIdxFixedProg_res, hbIdxEq]
  have hposLt : ∀ p ∈ pos, p < 2 ^ T.src.codeLog := decodeChIdx_lt T.src.codeLog T.src.checks _
  obtain ⟨c₁, hc₁, _, hm₁, ha₁⟩ := openAt_levelsOfV_col (src := data₁.source) hDataOd₁ pos hposLt
  obtain ⟨c₂, hc₂, _, hm₂, ha₂⟩ := openAt_levelsOfV_col (src := data₂.source) hDataOd₂ pos hposLt
  have hcEq : c₁ = c₂ := by rw [hrIdx1Eq, hc₁, hc₂] at hcolsEq; exact hcolsEq
  refine ⟨by rw [hnxt₁, hnxt₂, hodV₁, hodV₂], by rw [hot₁, hot₂], by rw [hotr₁, hotr₂],
    hsh₁.2.1, hsh₂.2.1, hsh₁.2.2.1, hsh₂.2.2.1,
    by rw [hnxt₁, hodV₁], by rw [hnxt₂, hodV₂], by rw [hnxt₁, hodV₁], by rw [hnxt₂, hodV₂], fun p hp => ?_⟩
  change p ∈ pos at hp
  rw [← hm₁] at hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
  have h1 := ha₁ o ho
  have h2 := ha₂ o (hcEq ▸ ho)
  exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.1.symm.trans h2.2.2.1⟩

/-- Pointwise `ptAt` determinism for `laterRungFixedProg` given leaf match on `tidNxt` at `j`. -/
theorem laterRungFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (data₁ data₂ : Committed) (batch₁ batch₂ : Batch) (coins₁ coins₂ : SwitchCoins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hRoot : data₁.oracle.root = data₂.oracle.root)
    (hTgt : batch₁.target = batch₂.target) (hTr : batch₁.tr = batch₂.tr)
    {lp₁ lp₂ : LaterP} {next₁ next₂ : Committed} {outB₁ outB₂ : Batch}
    (hr₁ : (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt data₁ batch₁ coins₁).res H v base = (lp₁, next₁, outB₁))
    (hr₂ : (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt data₂ batch₂ coins₂).res H v base = (lp₂, next₂, outB₂))
    (hLp : lp₁ = lp₂)
    (hNxtLeaf : ∀ (p : Fin (2 ^ jTreeDepth tidNxt)), j = base + laterRungTreeOff T + p.val →
      next₁.oracle.rows.map (fun r => vget r p.val) = next₂.oracle.rows.map (fun r => vget r p.val) ∧
      jLeafSalt cs₁ ⟨tidNxt, p⟩ = jLeafSalt cs₂ ⟨tidNxt, p⟩) :
    (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt data₁ batch₁ coins₁).ptAt H v base j =
      (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt data₂ batch₂ coins₂).ptAt H v base j := by
  obtain ⟨t0₁, rFold₁, odNxt₁, rIdx₁, t3₁, rDr₁, ht0₁, hrf₁, hod₁, hidx₁, ht3₁, hdr₁, hodV₁, hlp₁, hnxt₁, _, _⟩ :=
    laterRungFixedProg_unpack Lq hL20 cs₁ tk nttLog T tidNxt data₁ batch₁ coins₁ H v base hr₁
  obtain ⟨t0₂, rFold₂, odNxt₂, rIdx₂, t3₂, rDr₂, ht0₂, hrf₂, hod₂, hidx₂, ht3₂, hdr₂, hodV₂, hlp₂, hnxt₂, _, _⟩ :=
    laterRungFixedProg_unpack Lq hL20 cs₂ tk nttLog T tidNxt data₂ batch₂ coins₂ H v base hr₂
  have hlp12 := hlp₁.symm.trans (hLp.trans hlp₂)
  obtain ⟨_, hfoldEq, hcolsEq⟩ := LaterP.mk.inj hlp12
  obtain ⟨hsumEq, hrdsEq⟩ := FoldP.mk.inj hfoldEq
  have ht0Eq : t0₁ = t0₂ := by rw [← ht0₁, ← ht0₂, hTr, hRoot, hTgt, hsumEq]
  subst ht0Eq
  obtain ⟨hfPt, hfSum, hfTr, hfPtAt⟩ :=
    foldRoundsFixedProg_ptAt_det Lq hL20 tk T.src.rowVars (data₁.source.u.take T.src.maskWords)
      (data₂.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) H v T.src.rowVars
      ⟨[], (maskCubeSum T.src.rowVars (data₁.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch₁.target),
        ⟨v (base + 5), t0₁.counter + 1, tk.key⟩, padded T.src batch₁.weights, padded T.src data₁.source.data,
        data₁.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩
      ⟨[], (maskCubeSum T.src.rowVars (data₂.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch₂.target),
        ⟨v (base + 5), t0₁.counter + 1, tk.key⟩, padded T.src batch₂.weights, padded T.src data₂.source.data,
        data₂.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩
      (base + 5 + 1) rfl (by dsimp only; rw [hsumEq, hTgt]) rfl (by rw [hrf₁, hrf₂]; exact hrdsEq)
  rw [hrf₁, hrf₂] at hfPt hfSum hfTr
  have hrIdxEq : rIdx₁ = rIdx₂ := by rw [← hidx₁, ← hidx₂, hfTr]
  subst hrIdxEq
  have ht3Eq : t3₁ = t3₂ := by rw [← ht3₁, ← ht3₂, hfPt, hfSum, hcolsEq]
  subst ht3Eq
  have hrDrEq : rDr₁ = rDr₂ := by rw [← hdr₁, ← hdr₂, hfPt, hfSum, hcolsEq]
  subst hrDrEq
  have hodRootEq : odNxt₁.root = odNxt₂.root := by rw [hodV₁, hodV₂]
  unfold laterRungFixedProg
  refine ptAt_andThen_congr H v (n := 5) rfl
    (trAbsOpsFixedProg_ptLen Lq hL20 tk batch₁.tr (laterT0Ops T data₁.oracle.root batch₁.target (maskCubeSum T.src.rowVars (data₁.source.u.take T.src.maskWords))) _)
    (trAbsOpsFixedProg_ptLen Lq hL20 tk batch₂.tr (laterT0Ops T data₂.oracle.root batch₂.target (maskCubeSum T.src.rowVars (data₂.source.u.take T.src.maskWords))) _)
    ht0₁.symm ht0₂.symm
    (fun _ => by simp only [hTr, hRoot, hTgt, hsumEq]) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0₁)
    (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0₁)
    (trChallengeFp2Keyed_res Lq (by omega) tk.key t0₁ H v (base + 5)).symm
    (trChallengeFp2Keyed_res Lq (by omega) tk.key t0₁ H v (base + 5)).symm
    (fun _ => rfl) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _)
    (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _) hrf₁.symm hrf₂.symm
    (fun _ => hfPtAt j) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidNxt T.nxt T.nxt.maskWords _ _)
    (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidNxt T.nxt T.nxt.maskWords _ _) hod₁.symm hod₂.symm
    (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidNxt T.nxt T.nxt.maskWords _ _ _ _ H v
      (base + 5 + 1 + 2 * T.src.rowVars) j fun p hp => by
        have hp' : j = base + laterRungTreeOff T + p.val := by unfold laterRungTreeOff; omega
        obtain ⟨hw, hs⟩ := hNxtLeaf p hp'
        rw [hnxt₁, hnxt₂, hodV₁, hodV₂] at hw
        exact ⟨hw, hs⟩)
    (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trAbsorbKeyed_ptLen Lq hL20 tk.key rFold₁.2.tr _ _ _)
    (trAbsorbKeyed_ptLen Lq hL20 tk.key rFold₂.2.tr _ _ _)
    (trAbsorbKeyed_res Lq hL20 tk.key rFold₁.2.tr _ _ _ H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt)).symm
    (trAbsorbKeyed_res Lq hL20 tk.key rFold₂.2.tr _ _ _ H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt)).symm
    (fun _ => by rw [hfTr, hodRootEq]) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain _)
    (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain _) hidx₁.symm hidx₂.symm
    (fun _ => by rw [hfTr]) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trAbsOpsFixedProg_pad_ptLen hL20 tk (1 + 2 * T.src.checks) _ _ _)
    (trAbsOpsFixedProg_pad_ptLen hL20 tk (1 + 2 * T.src.checks) _ _ _) ht3₁.symm ht3₂.symm
    (fun _ => by simp only [hfPt, hfSum, hcolsEq]) (fun _ => ?_)
  exact ptAt_andThen_congr H v rfl
    (drawsFixedProg_ptLen Lq hL20 tk T.src.checks t3₁ _ _ _ _)
    (drawsFixedProg_ptLen Lq hL20 tk T.src.checks t3₁ _ _ _ _) hdr₁.symm hdr₂.symm
    (fun _ => by simp only [hfPt, hfSum, hcolsEq])
    (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- Flat zero-`let` unpacking of `(baseLineFixedProg ...).res H v base = (bp, endTr)`. -/
private theorem baseLineFixedProg_unpack (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (data : Committed) (batch : Batch) (coins : BaseCoins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {bp : BaseP} {endTr : Tr}
    (hr : (baseLineFixedProg Lq hL20 cs tk s tidMask data batch coins).res H v base = (bp, endTr)) :
    ∃ (odMask : OracleData) (t0 t1 : Tr) (rIdx : List ℕ × Tr),
      (commitTowerTreeFixedProg Lq hL20 cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
        ⟨coins.message, coins.pads, []⟩ coins.salts).res H v base = odMask ∧
      (trAbsOpsFixedProg Lq hL20 tk batch.tr
        (baseHeadOps s data.oracle.root odMask.root batch.target (dot batch.weights coins.message))
        (baseHeadOps_lab64 s data.oracle.root odMask.root batch.target (dot batch.weights coins.message))).res H v
        (base + treePtLen tidMask) = t0 ∧
      (trAbsOpsFixedProg Lq hL20 tk ⟨v (base + treePtLen tidMask + 4), t0.counter + 1, tk.key⟩
        (baseRespOps
          (List.zipWith (fun a b : Fp2 => b.add (a.mul (challengeFp2Of (v (base + treePtLen tidMask + 4))))) data.source.data coins.message)
          (List.zipWith (fun a b : Fp2 => b.add (a.mul (challengeFp2Of (v (base + treePtLen tidMask + 4))))) data.source.pads coins.pads))
        (baseRespOps_lab64 _ _)).res H v (base + treePtLen tidMask + 4 + 1) = t1 ∧
      (chIdxFixedProg Lq (by omega) tk s.checks s.domain t1).res H v (base + treePtLen tidMask + 4 + 1 + 2) = rIdx ∧
      odMask = ⟨s.withRole .baseMask, (levelsOfV v (jTreeDepth tidMask) base).getRoot,
        (physicalRows (s.withRole .baseMask) (s.withRole .baseMask).maskWords ⟨coins.message, coins.pads, []⟩).map
          (fun r => encodeCoeffRow (s.withRole .baseMask) r.1 r.2),
        coins.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidMask) base)⟩ ∧
      bp = ⟨odMask.root, dot batch.weights coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul (challengeFp2Of (v (base + treePtLen tidMask + 4))))) data.source.data coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul (challengeFp2Of (v (base + treePtLen tidMask + 4))))) data.source.pads coins.pads,
        (rIdx.1.mapM fun p => do let d ← ProverCommit.opening data.oracle p; let m ← ProverCommit.opening odMask p; some (⟨p, d, m⟩ : BaseCol)).getD []⟩ ∧
      endTr = rIdx.2 := by
  unfold baseLineFixedProg at hr
  rw [PProg.res_andThen H v _ _ (treePtLen tidMask) base (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidMask _ _ _ _)] at hr
  cases hod : (commitTowerTreeFixedProg Lq hL20 cs tidMask _ _ _ _).res H v base with | mk sh rt rw0 sa tr0 =>
  have hodV : OracleData.mk sh rt rw0 sa tr0 = ⟨s.withRole .baseMask, (levelsOfV v (jTreeDepth tidMask) base).getRoot,
      (physicalRows (s.withRole .baseMask) (s.withRole .baseMask).maskWords ⟨coins.message, coins.pads, []⟩).map
        (fun r => encodeCoeffRow (s.withRole .baseMask) r.1 r.2),
      coins.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidMask) base)⟩ := by
    rw [← hod]; exact commitTowerTreeFixedProg_res Lq hL20 cs tidMask _ _ _ _ H v base
  rw [hod] at hr; dsimp only at hr
  rw [PProg.res_andThen H v _ _ 4 (base + treePtLen tidMask) (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _)] at hr
  cases ht0 : (trAbsOpsFixedProg Lq hL20 tk batch.tr _ _).res H v (base + treePtLen tidMask) with | mk st0 c0 k0 =>
  rw [ht0] at hr
  rw [PProg.res_andThen H v _ _ 1 (base + treePtLen tidMask + 4) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _),
      trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + treePtLen tidMask + 4)] at hr
  rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidMask + 4 + 1) (trAbsOpsFixedProg_ptLen Lq hL20 tk _ _ _)] at hr
  cases ht1 : (trAbsOpsFixedProg Lq hL20 tk _ _ _).res H v (base + treePtLen tidMask + 4 + 1) with | mk st1 c1 k1 =>
  rw [ht1] at hr
  rw [PProg.res_andThen H v _ _ ((s.checks + 3) / 4) (base + treePtLen tidMask + 4 + 1 + 2) (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain _)] at hr
  cases hidx : (chIdxFixedProg Lq (by omega) tk s.checks s.domain _).res H v (base + treePtLen tidMask + 4 + 1 + 2) with | mk pos tIdx =>
  rw [hidx] at hr; dsimp only [PProg.res] at hr
  have ⟨h1, h2⟩ := Prod.mk.inj hr
  exact ⟨⟨sh, rt, rw0, sa, tr0⟩, ⟨st0, c0, k0⟩, ⟨st1, c1, k1⟩, (pos, tIdx),
    rfl, ht0, ht1, hidx, hodV, h1.symm, h2.symm⟩

/-- `baseLineFixedProg` `ptAt` determinism + `endTr` equality + opened-column provenance on `data` (`W4`). -/
theorem baseLineFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (hMaskD : s.codeLog = jTreeDepth tidMask)
    (data₁ data₂ : Committed) (bSrc₁ bSrc₂ : ℕ) (batch₁ batch₂ : Batch) (coins₁ coins₂ : BaseCoins)
    (hsalt₁ : ∀ p : Fin (2 ^ jTreeDepth tidMask), coins₁.salts p.val = jLeafSalt cs₁ ⟨tidMask, p⟩)
    (hsalt₂ : ∀ p : Fin (2 ^ jTreeDepth tidMask), coins₂.salts p.val = jLeafSalt cs₂ ⟨tidMask, p⟩)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hDataOd₁ : OracleWell s data₁.oracle v bSrc₁) (hDataOd₂ : OracleWell s data₂.oracle v bSrc₂)
    (hRoot : data₁.oracle.root = data₂.oracle.root)
    (hTgt : batch₁.target = batch₂.target) (hTr : batch₁.tr = batch₂.tr)
    {bp₁ bp₂ : BaseP} {endTr₁ endTr₂ : Tr}
    (hr₁ : (baseLineFixedProg Lq hL20 cs₁ tk s tidMask data₁ batch₁ coins₁).res H v base = (bp₁, endTr₁))
    (hr₂ : (baseLineFixedProg Lq hL20 cs₂ tk s tidMask data₂ batch₂ coins₂).res H v base = (bp₂, endTr₂))
    (hBp : bp₁ = bp₂)
    (hMaskVis : ∀ (p : Fin (2 ^ jTreeDepth tidMask)), j = base + p.val →
      p.val ∈ decodeChIdx s.domain s.checks
        ((List.range ((s.checks + 3) / 4)).map fun k => v (base + baseLineIdxOff tidMask + k))) :
    endTr₁ = endTr₂ ∧
    (∀ p ∈ decodeChIdx s.domain s.checks
        ((List.range ((s.checks + 3) / 4)).map fun k => v (base + baseLineIdxOff tidMask + k)),
      data₁.oracle.rows.map (fun r => vget r p) = data₂.oracle.rows.map (fun r => vget r p) ∧
      data₁.oracle.salts p = data₂.oracle.salts p) ∧
    (baseLineFixedProg Lq hL20 cs₁ tk s tidMask data₁ batch₁ coins₁).ptAt H v base j =
      (baseLineFixedProg Lq hL20 cs₂ tk s tidMask data₂ batch₂ coins₂).ptAt H v base j := by
  have hMaskCodeLog : (s.withRole .baseMask).codeLog = s.codeLog := rfl
  obtain ⟨odM₁, t0₁, t1₁, rIdx₁, hod₁, ht0₁, ht1₁, hidx₁, hodV₁, hbp₁, hend₁⟩ :=
    baseLineFixedProg_unpack Lq hL20 cs₁ tk s tidMask data₁ batch₁ coins₁ H v base hr₁
  obtain ⟨odM₂, t0₂, t1₂, rIdx₂, hod₂, ht0₂, ht1₂, hidx₂, hodV₂, hbp₂, hend₂⟩ :=
    baseLineFixedProg_unpack Lq hL20 cs₂ tk s tidMask data₂ batch₂ coins₂ H v base hr₂
  have hbp12 := hbp₁.symm.trans (hBp.trans hbp₂)
  obtain ⟨_, hmtEq, hmsgEq, hpadsEq, hcolsEq⟩ := BaseP.mk.inj hbp12
  have hodRootEq : odM₁.root = odM₂.root := by rw [hodV₁, hodV₂]
  have ht0Eq : t0₁ = t0₂ := by rw [← ht0₁, ← ht0₂, hTr, hRoot, hodRootEq, hTgt, hmtEq]
  subst ht0Eq
  have ht1Eq : t1₁ = t1₂ := by rw [← ht1₁, ← ht1₂, hmsgEq, hpadsEq]
  subst ht1Eq
  have hrIdxEq : rIdx₁ = rIdx₂ := by rw [← hidx₁, ← hidx₂]
  subst hrIdxEq
  have hbIdxEq : base + treePtLen tidMask + 4 + 1 + 2 = base + baseLineIdxOff tidMask := by
    unfold baseLineIdxOff; omega
  let pos := decodeChIdx s.domain s.checks ((List.range ((s.checks + 3) / 4)).map fun k => v (base + baseLineIdxOff tidMask + k))
  have hrIdx1Eq : rIdx₁.1 = pos := by rw [← hidx₁, chIdxFixedProg_res, hbIdxEq]
  have hposLt : ∀ p ∈ pos, p < 2 ^ s.codeLog := decodeChIdx_lt s.codeLog s.checks _
  have hOdM₁ : OracleWell (s.withRole .baseMask) odM₁ v base := by
    rw [← hod₁]; exact commitTowerTreeFixedProg_res_well Lq hL20 cs₁ tidMask (s.withRole .baseMask) (hMaskCodeLog.trans hMaskD) _ _ _ H v base
  have hOdM₂ : OracleWell (s.withRole .baseMask) odM₂ v base := by
    rw [← hod₂]; exact commitTowerTreeFixedProg_res_well Lq hL20 cs₂ tidMask (s.withRole .baseMask) (hMaskCodeLog.trans hMaskD) _ _ _ H v base
  obtain ⟨c₁, hc₁, _, hm₁, ha₁⟩ := pairOpen_levelsOfV_col BaseCol.mk BaseCol.pos BaseCol.data BaseCol.mask
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) hDataOd₁ hOdM₁ pos hposLt hposLt
  obtain ⟨c₂, hc₂, _, hm₂, ha₂⟩ := pairOpen_levelsOfV_col BaseCol.mk BaseCol.pos BaseCol.data BaseCol.mask
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) hDataOd₂ hOdM₂ pos hposLt hposLt
  have hcEq : c₁ = c₂ := by rw [hrIdx1Eq, hc₁, hc₂] at hcolsEq; exact hcolsEq
  have hOpenMatch : ∀ p ∈ pos,
      (data₁.oracle.rows.map (fun r => vget r p) = data₂.oracle.rows.map (fun r => vget r p) ∧ data₁.oracle.salts p = data₂.oracle.salts p) ∧
      (odM₁.rows.map (fun r => vget r p) = odM₂.rows.map (fun r => vget r p) ∧ odM₁.salts p = odM₂.salts p) := fun p hp => by
    rw [← hm₁] at hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
    have h1 := ha₁ o ho
    have h2 := ha₂ o (hcEq ▸ ho)
    exact ⟨⟨h1.2.2.1.symm.trans h2.2.2.1, h1.2.2.2.1.symm.trans h2.2.2.2.1⟩,
      ⟨h1.2.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.2.2.1⟩⟩
  refine ⟨by rw [hend₁, hend₂], fun p hp => (hOpenMatch p hp).1, ?_⟩
  unfold baseLineFixedProg
  refine ptAt_andThen_congr H v rfl
    (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidMask _ _ _ _)
    (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidMask _ _ _ _) hod₁.symm hod₂.symm
    (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidMask _ _ _ _ _ _ H v base j fun p hp => by
      have hm := (hOpenMatch p.val (hMaskVis p hp)).2
      rw [hodV₁, hodV₂] at hm
      exact ⟨hm.1, by rw [← hsalt₁ p, ← hsalt₂ p]; exact hm.2⟩)
    (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trAbsOpsFixedProg_ptLen Lq hL20 tk batch₁.tr _ _)
    (trAbsOpsFixedProg_ptLen Lq hL20 tk batch₂.tr _ _) ht0₁.symm ht0₂.symm
    (fun _ => by simp only [hTr, hRoot, hodRootEq, hTgt, hmtEq]) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0₁)
    (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0₁)
    (trChallengeFp2Keyed_res Lq (by omega) tk.key t0₁ H v (base + treePtLen tidMask + 4)).symm
    (trChallengeFp2Keyed_res Lq (by omega) tk.key t0₁ H v (base + treePtLen tidMask + 4)).symm
    (fun _ => rfl) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trAbsOpsFixedProg_ptLen Lq hL20 tk _ _ _)
    (trAbsOpsFixedProg_ptLen Lq hL20 tk _ _ _) ht1₁.symm ht1₂.symm
    (fun _ => by simp only [hmsgEq, hpadsEq]) (fun _ => ?_)
  exact ptAt_andThen_congr H v rfl
    (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain t1₁)
    (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain t1₁) hidx₁.symm hidx₂.symm
    (fun _ => rfl)
    (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- `suffixFixedProg` (`W2 → W3 → W4 → baseMask`) `ptAt` determinism + `endTr` equality + opened `W2` columns! -/
theorem suffixFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo)
    (tidW3 tidW4 tidMask : JTreeId)
    (hD3 : G.w3.codeLog = jTreeDepth tidW3) (hD4 : G.w4.codeLog = jTreeDepth tidW4)
    (hDM : G.w4.codeLog = jTreeDepth tidMask)
    (hC2 : G.w2.codeLog ≤ 64) (hC3 : G.w3.codeLog ≤ 64)
    (hWM2 : wantMask G.w2 = true) (hWM3 : wantMask G.w3 = true) (hWM4 : wantMask G.w4 = false)
    (hG23 : SwitchGeomOk G.w2 G.w3) (hG34 : SwitchGeomOk G.w3 G.w4)
    (w2₁ w2₂ : Committed) (hW2Src₁ : SourceWell G.w2 G.w2.maskWords w2₁.source)
    (hW2Src₂ : SourceWell G.w2 G.w2.maskWords w2₂.source)
    (bW2₁ bW2₂ : ℕ) (b2₁ b2₂ : Batch) (coins₁ coins₂ : TowerCoins)
    (hCo2₁ : SwitchCoinsOk G.w2 G.w3 (G.w3.maskWords + G.w3.pads) coins₁.secondSwitch)
    (hCo2₂ : SwitchCoinsOk G.w2 G.w3 (G.w3.maskWords + G.w3.pads) coins₂.secondSwitch)
    (hCo3₁ : SwitchCoinsOk G.w3 G.w4 0 coins₁.thirdSwitch)
    (hCo3₂ : SwitchCoinsOk G.w3 G.w4 0 coins₂.thirdSwitch)
    (hsalt3₁ : ∀ p : Fin (2 ^ jTreeDepth tidW3), coins₁.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨tidW3, p⟩)
    (hsalt3₂ : ∀ p : Fin (2 ^ jTreeDepth tidW3), coins₂.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨tidW3, p⟩)
    (hsalt4₁ : ∀ p : Fin (2 ^ jTreeDepth tidW4), coins₁.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨tidW4, p⟩)
    (hsalt4₂ : ∀ p : Fin (2 ^ jTreeDepth tidW4), coins₂.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨tidW4, p⟩)
    (hsaltM₁ : ∀ p : Fin (2 ^ jTreeDepth tidMask), coins₁.base.salts p.val = jLeafSalt cs₁ ⟨tidMask, p⟩)
    (hsaltM₂ : ∀ p : Fin (2 ^ jTreeDepth tidMask), coins₂.base.salts p.val = jLeafSalt cs₂ ⟨tidMask, p⟩)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hW2Od₁ : OracleWell G.w2 w2₁.oracle v bW2₁) (hW2Od₂ : OracleWell G.w2 w2₂.oracle v bW2₂)
    (hRoot : w2₁.oracle.root = w2₂.oracle.root)
    (hTgt : b2₁.target = b2₂.target) (hTr : b2₁.tr = b2₂.tr)
    {t₁ t₂ : LaterTail} {endTr₁ endTr₂ : Tr}
    (hr₁ : (suffixFixedProg Lq hL20 cs₁ tk nttLog G tidW3 tidW4 tidMask w2₁ b2₁ coins₁).res H v base = (t₁, endTr₁))
    (hr₂ : (suffixFixedProg Lq hL20 cs₂ tk nttLog G tidW3 tidW4 tidMask w2₂ b2₂ coins₂).res H v base = (t₂, endTr₂))
    (hTail : t₁ = t₂)
    (hVis3 : ∀ (p : Fin (2 ^ jTreeDepth tidW3)), j = base + laterRungTreeOff ⟨G.w2, G.w3⟩ + p.val →
      p.val ∈ decodeChIdx G.w3.domain G.w3.checks
        ((List.range ((G.w3.checks + 3) / 4)).map fun k => v (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungIdxOff ⟨G.w3, G.w4⟩ tidW4 + k)))
    (hVis4 : ∀ (p : Fin (2 ^ jTreeDepth tidW4)), j = base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungTreeOff ⟨G.w3, G.w4⟩ + p.val →
      p.val ∈ decodeChIdx G.w4.domain G.w4.checks
        ((List.range ((G.w4.checks + 3) / 4)).map fun k => v (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4 + baseLineIdxOff tidMask + k)))
    (hVisM : ∀ (p : Fin (2 ^ jTreeDepth tidMask)), j = base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4 + p.val →
      p.val ∈ decodeChIdx G.w4.domain G.w4.checks
        ((List.range ((G.w4.checks + 3) / 4)).map fun k => v (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4 + baseLineIdxOff tidMask + k))) :
    endTr₁ = endTr₂ ∧
    (∀ p ∈ decodeChIdx G.w2.domain G.w2.checks
        ((List.range ((G.w2.checks + 3) / 4)).map fun k => v (base + laterRungIdxOff ⟨G.w2, G.w3⟩ tidW3 + k)),
      w2₁.oracle.rows.map (fun r => vget r p) = w2₂.oracle.rows.map (fun r => vget r p) ∧
      w2₁.oracle.salts p = w2₂.oracle.salts p) ∧
    (suffixFixedProg Lq hL20 cs₁ tk nttLog G tidW3 tidW4 tidMask w2₁ b2₁ coins₁).ptAt H v base j =
      (suffixFixedProg Lq hL20 cs₂ tk nttLog G tidW3 tidW4 tidMask w2₂ b2₂ coins₂).ptAt H v base j := by
  let b3 := base + laterRungLen ⟨G.w2, G.w3⟩ tidW3
  let b4 := b3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4
  unfold suffixFixedProg at hr₁ hr₂
  rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w2, G.w3⟩ tidW3) base
      (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₁ b2₁ coins₁.secondSwitch)] at hr₁
  rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w2, G.w3⟩ tidW3) base
      (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₂ b2₂ coins₂.secondSwitch)] at hr₂
  cases h2₁ : (laterRungFixedProg Lq hL20 cs₁ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₁ b2₁ coins₁.secondSwitch).res H v base with
  | mk lp2₁ p2₁ =>
    obtain ⟨w3₁, b3₁⟩ := p2₁
    cases h2₂ : (laterRungFixedProg Lq hL20 cs₂ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₂ b2₂ coins₂.secondSwitch).res H v base with
    | mk lp2₂ p2₂ =>
      obtain ⟨w3₂, b3₂⟩ := p2₂
      rw [h2₁] at hr₁; rw [h2₂] at hr₂; dsimp only at hr₁ hr₂
      rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w3, G.w4⟩ tidW4) b3
          (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₁ b3₁ coins₁.thirdSwitch)] at hr₁
      rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w3, G.w4⟩ tidW4) b3
          (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₂ b3₂ coins₂.thirdSwitch)] at hr₂
      cases h3₁ : (laterRungFixedProg Lq hL20 cs₁ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₁ b3₁ coins₁.thirdSwitch).res H v b3 with
      | mk lp3₁ p3₁ =>
        obtain ⟨w4₁, b4₁⟩ := p3₁
        cases h3₂ : (laterRungFixedProg Lq hL20 cs₂ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₂ b3₂ coins₂.thirdSwitch).res H v b3 with
        | mk lp3₂ p3₂ =>
          obtain ⟨w4₂, b4₂⟩ := p3₂
          rw [h3₁] at hr₁; rw [h3₂] at hr₂; dsimp only at hr₁ hr₂
          rw [PProg.res_andThen H v _ _ (baseLineLen G.w4 tidMask) b4
              (baseLineFixedProg_ptLen Lq hL20 cs₁ tk G.w4 tidMask w4₁ b4₁ coins₁.base)] at hr₁
          rw [PProg.res_andThen H v _ _ (baseLineLen G.w4 tidMask) b4
              (baseLineFixedProg_ptLen Lq hL20 cs₂ tk G.w4 tidMask w4₂ b4₂ coins₂.base)] at hr₂
          cases h4₁ : (baseLineFixedProg Lq hL20 cs₁ tk G.w4 tidMask w4₁ b4₁ coins₁.base).res H v b4 with
          | mk bp₁ e1 =>
            cases h4₂ : (baseLineFixedProg Lq hL20 cs₂ tk G.w4 tidMask w4₂ b4₂ coins₂.base).res H v b4 with
            | mk bp₂ e2 =>
              rw [h4₁] at hr₁; rw [h4₂] at hr₂; dsimp only [PProg.res] at hr₁ hr₂
              obtain ⟨ht₁, rfl⟩ := Prod.mk.inj hr₁
              obtain ⟨ht₂, rfl⟩ := Prod.mk.inj hr₂
              have ht12 := ht₁.trans (hTail.trans ht₂.symm)
              have hlp2Eq : lp2₁ = lp2₂ := congrArg LaterTail.second ht12
              have hlp3Eq : lp3₁ = lp3₂ := congrArg LaterTail.third ht12
              have hbpEq : bp₁ = bp₂ := congrArg LaterTail.base ht12
              obtain ⟨hw3R, hb3T, hb3Tr, hw3S₁, hw3S₂, hw3O₁, hw3O₂, hw3Sa₁, hw3Sa₂, _, _, hw2Open⟩ :=
                laterRungFixedProg_det_out Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w2, G.w3⟩ tidW3 hD3 hC2 hWM2 hG23
                  w2₁ w2₂ hW2Src₁ hW2Src₂ bW2₁ bW2₂ b2₁ b2₂ coins₁.secondSwitch coins₂.secondSwitch
                  (by simpa [hWM3] using hCo2₁) (by simpa [hWM3] using hCo2₂) H v base hW2Od₁ hW2Od₂
                  hRoot hTgt hTr h2₁ h2₂ hlp2Eq
              obtain ⟨hw4R, hb4T, hb4Tr, _, _, hw4O₁, hw4O₂, hw4Sa₁, hw4Sa₂, _, _, hw3Open⟩ :=
                laterRungFixedProg_det_out Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w3, G.w4⟩ tidW4 hD4 hC3 hWM3 hG34
                  w3₁ w3₂ hw3S₁ hw3S₂ (base + laterRungTreeOff ⟨G.w2, G.w3⟩) (base + laterRungTreeOff ⟨G.w2, G.w3⟩)
                  b3₁ b3₂ coins₁.thirdSwitch coins₂.thirdSwitch
                  (by simpa [hWM4] using hCo3₁) (by simpa [hWM4] using hCo3₂) H v b3 hw3O₁ hw3O₂
                  hw3R hb3T hb3Tr h3₁ h3₂ hlp3Eq
              obtain ⟨heEnd, hw4Open, hBasePt⟩ :=
                baseLineFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tk G.w4 tidMask hDM w4₁ w4₂
                  (b3 + laterRungTreeOff ⟨G.w3, G.w4⟩) (b3 + laterRungTreeOff ⟨G.w3, G.w4⟩)
                  b4₁ b4₂ coins₁.base coins₂.base hsaltM₁ hsaltM₂ H v b4 j hw4O₁ hw4O₂ hw4R hb4T hb4Tr h4₁ h4₂ hbpEq hVisM
              have hR3Pt := laterRungFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w3, G.w4⟩ tidW4
                w3₁ w3₂ b3₁ b3₂ coins₁.thirdSwitch coins₂.thirdSwitch H v b3 j hw3R hb3T hb3Tr h3₁ h3₂ hlp3Eq
                fun p hp => by
                  obtain ⟨hw, hs⟩ := hw4Open p.val (hVis4 p hp)
                  rw [hw4Sa₁, hw4Sa₂, hsalt4₁ p, hsalt4₂ p] at hs
                  exact ⟨hw, hs⟩
              have hR2Pt := laterRungFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w2, G.w3⟩ tidW3
                w2₁ w2₂ b2₁ b2₂ coins₁.secondSwitch coins₂.secondSwitch H v base j hRoot hTgt hTr h2₁ h2₂ hlp2Eq
                fun p hp => by
                  obtain ⟨hw, hs⟩ := hw3Open p.val (hVis3 p hp)
                  rw [hw3Sa₁, hw3Sa₂, hsalt3₁ p, hsalt3₂ p] at hs
                  exact ⟨hw, hs⟩
              refine ⟨heEnd, hw2Open, ?_⟩
              unfold suffixFixedProg
              refine ptAt_andThen_congr H v rfl
                (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₁ b2₁ coins₁.secondSwitch)
                (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2₂ b2₂ coins₂.secondSwitch)
                h2₁.symm h2₂.symm (fun _ => hR2Pt) (fun _ => ?_)
              refine ptAt_andThen_congr H v rfl
                (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₁ b3₁ coins₁.thirdSwitch)
                (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog ⟨G.w3, G.w4⟩ tidW4 w3₂ b3₂ coins₂.thirdSwitch)
                h3₁.symm h3₂.symm (fun _ => hR3Pt) (fun _ => ?_)
              exact ptAt_andThen_congr H v rfl
                (baseLineFixedProg_ptLen Lq hL20 cs₁ tk G.w4 tidMask w4₁ b4₁ coins₁.base)
                (baseLineFixedProg_ptLen Lq hL20 cs₂ tk G.w4 tidMask w4₂ b4₂ coins₂.base)
                h4₁.symm h4₂.symm (fun _ => hBasePt) (fun _ => ptAt_ret_congr H v _ _ _ _)

end SuffixDet

/-! ## 3. Full Block Tower (`blockTowerFixedProgGen_ptAt_det`) & Joint Tower (`jointTowerFixedProgGen_ptAt_det`) -/

section FullTowersDet

/-- Flat zero-`let` unpacking of `(blockTowerIdxDrawProg ...).res H v b3 = (cols, rDr)`. -/
private theorem blockTowerIdxDrawProg_unpack (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo)
    (a h : Committed) (st : RoundState) (od2 : OracleData)
    (H : QB Lq → Dig) (v : ℕ → Dig) (b3 : ℕ)
    {cols : List OldCol} {rDr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr}
    (hid : (blockTowerIdxDrawProg Lq hL20 G a h st od2).res H v b3 = (cols, rDr)) :
    ∃ (rIdx : List ℕ × Tr) (t3 : Tr),
      (chIdxFixedProg Lq (by omega) .blkOpen G.a.checks G.a.domain ⟨v b3, st.tr.counter, JTrTag.blkOpen.key⟩).res H v (b3 + 1) = rIdx ∧
      cols = (rIdx.1.mapM fun p => do let ac ← ProverCommit.opening a.oracle p; let hc ← ProverCommit.opening h.oracle p; some (⟨p, ac, hc⟩ : OldCol)).getD [] ∧
      (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2
        (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops st.sum
          (((List.zip rIdx.1 cols).mapM fun x =>
            (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW st.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (blockT3Ops_lab64 st.sum _))).res H v (b3 + 1 + (G.a.checks + 3) / 4) = t3 ∧
      (drawsFixedProg Lq hL20 .blkOpen G.a.checks t3 (ascii "b6b-w2-bat-weights") (by decide +kernel) st.sum
        (((List.zip rIdx.1 cols).mapM fun x =>
          (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW st.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [])).res H v
        (b3 + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks)) = rDr := by
  unfold blockTowerIdxDrawProg at hid
  rw [PProg.res_andThen H v _ _ 1 b3 (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key st.tr _ _ _),
      trAbsorbKeyed_res Lq hL20 JTrTag.blkOpen.key st.tr _ _ _ H v b3,
      PProg.res_andThen H v _ _ ((G.a.checks + 3) / 4) (b3 + 1) (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain _)] at hid
  cases hidx : (chIdxFixedProg Lq (by omega) .blkOpen G.a.checks G.a.domain _).res H v (b3 + 1) with | mk pos tIdx =>
  rw [hidx] at hid; dsimp only at hid
  rw [PProg.res_andThen H v _ _ (1 + 2 * G.a.checks) (b3 + 1 + (G.a.checks + 3) / 4) (trAbsOpsFixedProg_pad_ptLen hL20 .blkOpen (1 + 2 * G.a.checks) _ _ _)] at hid
  cases ht3 : (trAbsOpsFixedProg Lq hL20 .blkOpen tIdx _ _).res H v (b3 + 1 + (G.a.checks + 3) / 4) with | mk st3 c3 k3 =>
  rw [ht3] at hid
  rw [PProg.res_andThen H v _ _ (2 + 2 * G.a.checks) (b3 + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks)) (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks _ _ _ _ _)] at hid
  cases hdr : (drawsFixedProg Lq hL20 .blkOpen G.a.checks _ _ _ _ _).res H v (b3 + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks)) with | mk sc rest =>
  rw [hdr] at hid; dsimp only [PProg.res] at hid
  have ⟨h1, h2⟩ := Prod.mk.inj hid
  subst h1; subst h2
  exact ⟨(pos, tIdx), ⟨st3, c3, k3⟩, rfl, rfl, ht3, hdr⟩

/-- Flat zero-`let` unpacking of `(jointTowerIdxDrawProg ...).res H v b3 = (cols, rDr)`. -/
private theorem jointTowerIdxDrawProg_unpack (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo)
    (src : Committed) (st : RoundState) (od2 : OracleData)
    (H : QB Lq → Dig) (v : ℕ → Dig) (b3 : ℕ)
    {cols : List Opened} {rDr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr}
    (hid : (jointTowerIdxDrawProg Lq hL20 g src st od2).res H v b3 = (cols, rDr)) :
    ∃ (rIdx : List ℕ × Tr) (t3 : Tr),
      (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain ⟨v b3, st.tr.counter, JTrTag.jointOpen.key⟩).res H v (b3 + 1) = rIdx ∧
      cols = (openAt src rIdx.1).getD [] ∧
      (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2
        (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops st.sum
          (((List.zip rIdx.1 cols).mapM fun x =>
            (srcCol ((List.range g.src.rows).map (eqW st.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (jointT3Ops_lab64 st.sum _))).res H v (b3 + 1 + (g.src.checks + 3) / 4) = t3 ∧
      (drawsFixedProg Lq hL20 .jointOpen g.src.checks t3 (ascii "joint-classifier-w2-bat-weights") (by decide +kernel) st.sum
        (((List.zip rIdx.1 cols).mapM fun x =>
          (srcCol ((List.range g.src.rows).map (eqW st.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD [])).res H v
        (b3 + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks)) = rDr := by
  unfold jointTowerIdxDrawProg at hid
  rw [PProg.res_andThen H v _ _ 1 b3 (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key st.tr _ _ _),
      trAbsorbKeyed_res Lq hL20 JTrTag.jointOpen.key st.tr _ _ _ H v b3,
      PProg.res_andThen H v _ _ ((g.src.checks + 3) / 4) (b3 + 1) (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain _)] at hid
  cases hidx : (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain _).res H v (b3 + 1) with | mk pos tIdx =>
  rw [hidx] at hid; dsimp only at hid
  rw [PProg.res_andThen H v _ _ (1 + 2 * g.src.checks) (b3 + 1 + (g.src.checks + 3) / 4) (trAbsOpsFixedProg_pad_ptLen hL20 .jointOpen (1 + 2 * g.src.checks) _ _ _)] at hid
  cases ht3 : (trAbsOpsFixedProg Lq hL20 .jointOpen tIdx _ _).res H v (b3 + 1 + (g.src.checks + 3) / 4) with | mk st3 c3 k3 =>
  rw [ht3] at hid
  rw [PProg.res_andThen H v _ _ (2 + 2 * g.src.checks) (b3 + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks)) (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks _ _ _ _ _)] at hid
  cases hdr : (drawsFixedProg Lq hL20 .jointOpen g.src.checks _ _ _ _ _).res H v (b3 + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks)) with | mk sc rest =>
  rw [hdr] at hid; dsimp only [PProg.res] at hid
  have ⟨h1, h2⟩ := Prod.mk.inj hid
  subst h1; subst h2
  exact ⟨(pos, tIdx), ⟨st3, c3, k3⟩, rfl, rfl, ht3, hdr⟩

private theorem blkPrepTuple_cb (G : FirstGeo) (logical : Shp) (a h : Committed)
    (claims : BlockSrc) (ws : List Fp2) :
    (blkPrepTuple G logical a h claims ws).2.1 =
      (ZK60.B6b.TowerExec.claimBatch G.k G.a.width true [(0, claims.a), (G.a.rows, claims.h)] ws).getD (Fp2.zero, []) := rfl

private theorem trAbsOpsFixedProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (t : Tr)
    {ops₁ ops₂ : List (List UInt8 × List UInt8)} (h : ops₁ = ops₂)
    (h1 : ∀ p ∈ ops₁, p.1.length ≤ 64) (h2 : ∀ p ∈ ops₂, p.1.length ≤ 64)
    (H : QB Lq → Dig) (v : ℕ → Dig) (b : ℕ) :
    (trAbsOpsFixedProg Lq hL20 tk t ops₁ h1).res H v b =
      (trAbsOpsFixedProg Lq hL20 tk t ops₂ h2).res H v b := by
  subst h; rfl

private theorem trAbsOpsFixedProg_ptAt_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (t : Tr)
    {ops₁ ops₂ : List (List UInt8 × List UInt8)} (h : ops₁ = ops₂)
    (h1 : ∀ p ∈ ops₁, p.1.length ≤ 64) (h2 : ∀ p ∈ ops₂, p.1.length ≤ 64)
    (H : QB Lq → Dig) (v : ℕ → Dig) (b j : ℕ) :
    (trAbsOpsFixedProg Lq hL20 tk t ops₁ h1).ptAt H v b j =
      (trAbsOpsFixedProg Lq hL20 tk t ops₂ h2).ptAt H v b j := by
  subst h; rfl

/-- Full 5-stage `blockTowerFixedProgGen` `ptAt` determinism + `endTr` equality + opened `(a, h)` column provenance! -/
theorem blockTowerFixedProgGen_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tid2 tid3 tid4 tidM : JTreeId)
    (hD2 : laterV2.w2.codeLog = jTreeDepth tid2) (hD3 : laterV2.w3.codeLog = jTreeDepth tid3)
    (hD4 : laterV2.w4.codeLog = jTreeDepth tid4) (hDM : laterV2.w4.codeLog = jTreeDepth tidM)
    (a₁ a₂ h₁ h₂ : Committed) (bA₁ bA₂ bH₁ bH₂ : ℕ)
    (hSrcA₁ : sourceRowsOk (blockFirstGeometry jV1OpeningTranscript 21).a a₁.source = true)
    (hSrcA₂ : sourceRowsOk (blockFirstGeometry jV1OpeningTranscript 21).a a₂.source = true)
    (hSrcH₁ : sourceRowsOkWith (blockFirstGeometry jV1OpeningTranscript 21).h (blockFirstGeometry jV1OpeningTranscript 21).uWords h₁.source = true)
    (hSrcH₂ : sourceRowsOkWith (blockFirstGeometry jV1OpeningTranscript 21).h (blockFirstGeometry jV1OpeningTranscript 21).uWords h₂.source = true)
    (claims : BlockSrc) (outer : Tr) (coins₁ coins₂ : TowerCoins)
    (hCo₁ : TowerCoinsOk (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) laterV2 coins₁)
    (hCo₂ : TowerCoinsOk (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) laterV2 coins₂)
    (hsalt2₁ : ∀ p : Fin (2 ^ jTreeDepth tid2), coins₁.firstSwitch.salts p.val = jLeafSalt cs₁ ⟨tid2, p⟩)
    (hsalt2₂ : ∀ p : Fin (2 ^ jTreeDepth tid2), coins₂.firstSwitch.salts p.val = jLeafSalt cs₂ ⟨tid2, p⟩)
    (hsalt3₁ : ∀ p : Fin (2 ^ jTreeDepth tid3), coins₁.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨tid3, p⟩)
    (hsalt3₂ : ∀ p : Fin (2 ^ jTreeDepth tid3), coins₂.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨tid3, p⟩)
    (hsalt4₁ : ∀ p : Fin (2 ^ jTreeDepth tid4), coins₁.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨tid4, p⟩)
    (hsalt4₂ : ∀ p : Fin (2 ^ jTreeDepth tid4), coins₂.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨tid4, p⟩)
    (hsaltM₁ : ∀ p : Fin (2 ^ jTreeDepth tidM), coins₁.base.salts p.val = jLeafSalt cs₁ ⟨tidM, p⟩)
    (hsaltM₂ : ∀ p : Fin (2 ^ jTreeDepth tidM), coins₂.base.salts p.val = jLeafSalt cs₂ ⟨tidM, p⟩)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hOdA₁ : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).a a₁.oracle v bA₁)
    (hOdA₂ : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).a a₂.oracle v bA₂)
    (hOdH₁ : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).h h₁.oracle v bH₁)
    (hOdH₂ : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).h h₂.oracle v bH₂)
    (hRootA : a₁.oracle.root = a₂.oracle.root) (hRootH : h₁.oracle.root = h₂.oracle.root)
    {bytes₁ bytes₂ : List UInt8} {endTr₁ endTr₂ : Tr}
    (hr₁ : (blockTowerFixedProgGen Lq hL20 cs₁ tid2 tid3 tid4 tidM a₁ h₁ claims outer coins₁).res H v base = (bytes₁, endTr₁))
    (hr₂ : (blockTowerFixedProgGen Lq hL20 cs₂ tid2 tid3 tid4 tidM a₂ h₂ claims outer coins₂).res H v base = (bytes₂, endTr₂))
    (hBytes : bytes₁ = bytes₂)
    (hVis2 : ∀ (p : Fin (2 ^ jTreeDepth tid2)), j = base + blkTowerW2Off + p.val →
      p.val ∈ decodeChIdx laterV2.w2.domain laterV2.w2.checks
        ((List.range ((laterV2.w2.checks + 3) / 4)).map fun k =>
          v (base + blkTowerFirstTrLen + treePtLen tid2 + laterRungIdxOff ⟨laterV2.w2, laterV2.w3⟩ tid3 + k)))
    (hVis3 : ∀ (p : Fin (2 ^ jTreeDepth tid3)),
      j = base + blkTowerFirstTrLen + treePtLen tid2 + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + p.val →
      p.val ∈ decodeChIdx laterV2.w3.domain laterV2.w3.checks
        ((List.range ((laterV2.w3.checks + 3) / 4)).map fun k =>
          v (base + blkTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ tid3 + laterRungIdxOff ⟨laterV2.w3, laterV2.w4⟩ tid4 + k)))
    (hVis4 : ∀ (p : Fin (2 ^ jTreeDepth tid4)),
      j = base + blkTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ tid3 + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + p.val →
      p.val ∈ decodeChIdx laterV2.w4.domain laterV2.w4.checks
        ((List.range ((laterV2.w4.checks + 3) / 4)).map fun k =>
          v (base + blkTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ tid3 + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ tid4 + baseLineIdxOff tidM + k)))
    (hVisM : ∀ (p : Fin (2 ^ jTreeDepth tidM)),
      j = base + blkTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ tid3 + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ tid4 + p.val →
      p.val ∈ decodeChIdx laterV2.w4.domain laterV2.w4.checks
        ((List.range ((laterV2.w4.checks + 3) / 4)).map fun k =>
          v (base + blkTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ tid3 + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ tid4 + baseLineIdxOff tidM + k))) :
    endTr₁ = endTr₂ ∧
    (∀ p ∈ decodeChIdx (blockFirstGeometry jV1OpeningTranscript 21).a.domain (blockFirstGeometry jV1OpeningTranscript 21).a.checks
        ((List.range (((blockFirstGeometry jV1OpeningTranscript 21).a.checks + 3) / 4)).map fun k =>
          v (base + blkTowerW2Off + treePtLen tid2 + 1 + k)),
      a₁.oracle.rows.map (fun r => vget r p) = a₂.oracle.rows.map (fun r => vget r p) ∧
      a₁.oracle.salts p = a₂.oracle.salts p ∧
      h₁.oracle.rows.map (fun r => vget r p) = h₂.oracle.rows.map (fun r => vget r p) ∧
      h₁.oracle.salts p = h₂.oracle.salts p) ∧
    (blockTowerFixedProgGen Lq hL20 cs₁ tid2 tid3 tid4 tidM a₁ h₁ claims outer coins₁).ptAt H v base j =
      (blockTowerFixedProgGen Lq hL20 cs₂ tid2 tid3 tid4 tidM a₂ h₂ claims outer coins₂).ptAt H v base j := by
  let G := blockFirstGeometry jV1OpeningTranscript 21
  have hbg := blkG_geom_ok
  dsimp only at hbg
  change G.a.role = .a ∧ G.h.role = .h ∧ G.a.width = G.h.width ∧ G.a.pads = G.h.pads ∧
    G.a.checks = G.h.checks ∧ G.a.codeLog = G.h.codeLog ∧
    G.w2 = laterV2.w2 ∧ (unionShape G).maskWords = G.uWords ∧ (unionShape G).rowVars = G.k ∧
    SwitchGeomOk (unionShape G) laterV2.w2 ∧ SwitchGeomOk laterV2.w2 laterV2.w3 ∧
    SwitchGeomOk laterV2.w3 laterV2.w4 ∧
    wantMask laterV2.w2 = true ∧ wantMask laterV2.w3 = true ∧ wantMask laterV2.w4 = false ∧
    laterV2.w2.codeLog ≤ 64 ∧ laterV2.w3.codeLog ≤ 64 ∧ laterV2.w4.codeLog ≤ 64 ∧
    laterV2.w4.rows = 1 ∧ laterV2.w4.role = .w4 ∧
    (jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog).isOk = true ∧
    (jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog).isOk = true at hbg
  let b1 := base + (4 + blkTowerClaims)
  let b2 := b1 + (2 + 3 + 11 + 1)
  let bW2 := b2 + 2 * (unionShape G).rowVars
  let b3 := b2 + (2 * (unionShape G).rowVars + treePtLen tid2)
  let b4 := b3 + (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks))
  have hru : (unionShape G).rowVars = G.k := hbg.2.2.2.2.2.2.2.2.1
  have hac : G.a.checks = J.Blk.shpAV2.checks := rfl
  have hbW2Eq : bW2 = base + blkTowerW2Off := by unfold blkTowerW2Off; dsimp only [bW2, b2, b1]; rw [hru]; dsimp only [G]; omega
  have hbIdxEq : b3 + 1 = base + blkTowerW2Off + treePtLen tid2 + 1 := by
    unfold blkTowerW2Off; dsimp only [b3, b2, b1]; rw [hru]; dsimp only [G]; omega
  have hb4Eq : b4 = base + blkTowerFirstTrLen + treePtLen tid2 := by
    unfold blkTowerFirstTrLen; dsimp only [b4, b3, b2, b1]; rw [hru, hac]; dsimp only [G]; omega
  unfold blockTowerFixedProgGen at hr₁ hr₂
  rw [PProg.res_andThen H v _ _ (4 + blkTowerClaims) base (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ outer)] at hr₁ hr₂
  cases hWs : (blockTowerBindProg Lq hL20 a₁.oracle.root h₁.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H v base with
  | mk ws trial =>
    have hWs₂ : (blockTowerBindProg Lq hL20 a₂.oracle.root h₂.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H v base = (ws, trial) := by
      rw [← hRootA, ← hRootH]; exact hWs
    rw [hWs] at hr₁; rw [hWs₂] at hr₂; dsimp only at hr₁ hr₂
    let p₁ := blkPrepTuple G (unionShape G) a₁ h₁ claims ws
    let p₂ := blkPrepTuple G (unionShape G) a₂ h₂ claims ws
    have hcbEq : p₁.2.1 = p₂.2.1 :=
      (blkPrepTuple_cb G (unionShape G) a₁ h₁ claims ws).trans (blkPrepTuple_cb G (unionShape G) a₂ h₂ claims ws).symm
    rw [PProg.res_andThen H v _ _ (2 + 3 + 11 + 1) b1 (blockTowerPrepProg_ptLen Lq hL20 _ _ _ _ _ _)] at hr₁ hr₂
    cases hEps₁ : (blockTowerPrepProg Lq hL20 G a₁.oracle.root h₁.oracle.root trial p₁.2.1.1 p₁.2.2.2).res H v b1 with
    | mk eps₁ trEps₁ =>
      cases hEps₂ : (blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root trial p₂.2.1.1 p₂.2.2.2).res H v b1 with
      | mk eps₂ trEps₂ =>
        rw [hEps₁] at hr₁; rw [hEps₂] at hr₂; dsimp only at hr₁ hr₂
        rw [PProg.res_andThen H v _ _ (2 * (unionShape G).rowVars + treePtLen tid2) b2
            (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ tid2 _ _ _ _ _ _ _ _ _)] at hr₁
        rw [PProg.res_andThen H v _ _ (2 * (unionShape G).rowVars + treePtLen tid2) b2
            (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ tid2 _ _ _ _ _ _ _ _ _)] at hr₂
        cases hFW₁ : (blockTowerFoldW2Prog Lq hL20 cs₁ tid2 G (unionShape G) p₁.1 p₁.2.2.1 p₁.2.1.1 p₁.2.2.2 eps₁ trEps₁ coins₁).res H v b2 with
        | mk rf₁ qw₁ =>
          obtain ⟨w2Src₁, odW2₁⟩ := qw₁
          cases hFW₂ : (blockTowerFoldW2Prog Lq hL20 cs₂ tid2 G (unionShape G) p₂.1 p₂.2.2.1 p₂.2.1.1 p₂.2.2.2 eps₂ trEps₂ coins₂).res H v b2 with
          | mk rf₂ qw₂ =>
            obtain ⟨w2Src₂, odW2₂⟩ := qw₂
            rw [hFW₁] at hr₁; rw [hFW₂] at hr₂; dsimp only at hr₁ hr₂
            rw [PProg.res_andThen H v _ _ (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) b3
                (blockTowerIdxDrawProg_ptLen Lq hL20 _ a₁ h₁ _ _)] at hr₁
            rw [PProg.res_andThen H v _ _ (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) b3
                (blockTowerIdxDrawProg_ptLen Lq hL20 _ a₂ h₂ _ _)] at hr₂
            cases hID₁ : (blockTowerIdxDrawProg Lq hL20 G a₁ h₁ rf₁.2 odW2₁).res H v b3 with
            | mk cols₁ rDr₁ =>
              cases hID₂ : (blockTowerIdxDrawProg Lq hL20 G a₂ h₂ rf₂.2 odW2₂).res H v b3 with
              | mk cols₂ rDr₂ =>
                rw [hID₁] at hr₁; rw [hID₂] at hr₂; dsimp only at hr₁ hr₂
                unfold blockTowerEndProg at hr₁ hr₂
                rw [PProg.res_andThen H v _ _ (suffixLen laterV2 tid3 tid4 tidM) b4
                    (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 tid3 tid4 tidM _ _ coins₁)] at hr₁
                rw [PProg.res_andThen H v _ _ (suffixLen laterV2 tid3 tid4 tidM) b4
                    (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 tid3 tid4 tidM _ _ coins₂)] at hr₂
                cases hSuf₁ : (suffixFixedProg Lq hL20 cs₁ .blkOpen 21 laterV2 tid3 tid4 tidM ⟨w2Src₁, odW2₁⟩
                    (blkMakeB2 G p₁.2.1.2 rf₁.2.point eps₁ rDr₁) coins₁).res H v b4 with
                | mk suf₁ sTr₁ =>
                  cases hSuf₂ : (suffixFixedProg Lq hL20 cs₂ .blkOpen 21 laterV2 tid3 tid4 tidM ⟨w2Src₂, odW2₂⟩
                      (blkMakeB2 G p₂.2.1.2 rf₂.2.point eps₂ rDr₂) coins₂).res H v b4 with
                  | mk suf₂ sTr₂ =>
                    rw [hSuf₁] at hr₁; rw [hSuf₂] at hr₂; dsimp only at hr₁ hr₂
                    rw [PProg.res_andThen H v _ _ 2 (b4 + suffixLen laterV2 tid3 tid4 tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)] at hr₁ hr₂
                    cases hat₁ : (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps sTr₁) _).res H v (b4 + suffixLen laterV2 tid3 tid4 tidM) with | mk stA1 cA1 kA1 =>
                    cases hat₂ : (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps sTr₂) _).res H v (b4 + suffixLen laterV2 tid3 tid4 tidM) with | mk stA2 cA2 kA2 =>
                    rw [hat₁] at hr₁; rw [hat₂] at hr₂; dsimp only [PProg.res] at hr₁ hr₂
                    obtain ⟨hb₁, he₁⟩ := Prod.mk.inj hr₁
                    obtain ⟨hb₂, he₂⟩ := Prod.mk.inj hr₂
                    have hFWShape : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (a h : Committed)
                        (hSA : sourceRowsOk G.a a.source = true) (hSH : sourceRowsOkWith G.h G.uWords h.source = true)
                        (co : TowerCoins) (hCo : TowerCoinsOk (unionShape G) laterV2 co)
                        (ep : Fp2) (trE : Tr) (rf : List (Fp2 × Fp2) × RoundState) (w2S : SourceRows) (od2 : OracleData),
                        (blockTowerFoldW2Prog Lq hL20 cs tid2 G (unionShape G)
                          (blkPrepTuple G (unionShape G) a h claims ws).1
                          (blkPrepTuple G (unionShape G) a h claims ws).2.2.1
                          (blkPrepTuple G (unionShape G) a h claims ws).2.1.1
                          (blkPrepTuple G (unionShape G) a h claims ws).2.2.2 ep trE co).res H v b2 = (rf, w2S, od2) →
                        rf.1.length = G.k ∧
                        (∀ r ∈ rf.1, canon r.1 = true ∧ canon r.2 = true) ∧
                        canon (blkPrepTuple G (unionShape G) a h claims ws).2.2.2 = true ∧
                        SourceWell laterV2.w2 laterV2.w2.maskWords w2S ∧
                        OracleWell laterV2.w2 od2 v bW2 ∧
                        od2.root = (levelsOfV v (jTreeDepth tid2) bW2).getRoot ∧
                        od2.salts = co.firstSwitch.salts ∧
                        od2.rows = (physicalRows G.w2 G.w2.maskWords w2S).map (fun r => encodeCoeffRow G.w2 r.1 r.2) ∧
                        (switchPack (unionShape G) G.w2 rf.2 (blkPrepTuple G (unionShape G) a h claims ws).1.u co.firstSwitch).getD ⟨[], [], []⟩ = w2S ∧
                        rf = (foldRoundsFixedProg Lq hL20 .blkOpen (unionShape G).rowVars
                          ((blkPrepTuple G (unionShape G) a h claims ws).1.u.take G.uWords) ep (unionShape G).rowVars
                          ⟨[], (blkPrepTuple G (unionShape G) a h claims ws).2.2.2.add (ep.mul (blkPrepTuple G (unionShape G) a h claims ws).2.1.1),
                            trE, padded (unionShape G) (blkPrepTuple G (unionShape G) a h claims ws).2.2.1,
                            padded (unionShape G) (blkPrepTuple G (unionShape G) a h claims ws).1.data,
                            (blkPrepTuple G (unionShape G) a h claims ws).1.pads ++
                              List.replicate ((2 ^ (unionShape G).rowVars - (unionShape G).rows) * (unionShape G).pads) Fp2.zero⟩).res H v b2 := by
                      intro cs a h hSA hSH co hCo ep trE rf w2S od2 hfw
                      have hUnion : unionWitness G a.source h.source = some ⟨a.source.data ++ h.source.data, a.source.pads ++ h.source.pads, h.source.u⟩ := by
                        unfold unionWitness
                        simp only [Bind.bind, guard, hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, hbg.2.2.2.2.1, hbg.2.2.2.2.2.1,
                          hSA, hSH, and_self, ↓reduceIte, Option.pure_def, Option.bind_some]
                      have hAW := sourceWell_of_ok hSA; have hHW := sourceWell_of_ok hSH
                      have hwmH : wantMask G.h = true := rfl
                      have hUData : (a.source.data ++ h.source.data).length = (unionShape G).rows * (unionShape G).width := by
                        simp only [unionShape, List.length_append, hAW.dataLen, hHW.dataLen, hbg.2.2.1]; ring
                      have hUPads : (a.source.pads ++ h.source.pads).length = (unionShape G).rows * (unionShape G).pads := by
                        simp only [unionShape, List.length_append, hAW.padsLen, hHW.padsLen, hbg.2.2.2.1]; ring
                      have hUU : h.source.u.length = (unionShape G).maskWords + (unionShape G).pads := by
                        have h1' : h.source.u.length = G.uWords + G.h.pads := by simpa [hwmH] using hHW.uLen
                        rw [h1', hbg.2.2.2.2.2.2.2.1, ← hbg.2.2.2.1]; rfl
                      unfold blockTowerFoldW2Prog at hfw
                      rw [PProg.res_andThen H v _ _ (2 * (unionShape G).rowVars) b2 (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen (unionShape G).rowVars _ ep (unionShape G).rowVars _),
                          PProg.res_andThen H v _ _ (treePtLen tid2) bW2 (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid2 G.w2 G.w2.maskWords _ _),
                          commitTowerTreeFixedProg_res Lq hL20 cs tid2 G.w2 G.w2.maskWords _ _ H v bW2] at hfw
                      dsimp only [PProg.res] at hfw
                      obtain ⟨hrfEq, hqEq⟩ := Prod.mk.inj hfw
                      obtain ⟨hw2SEq, hod2Eq⟩ := Prod.mk.inj hqEq
                      have hFold := foldRoundsFixedProg_res_shape Lq hL20 .blkOpen (unionShape G).rowVars
                        ((blkPrepTuple G (unionShape G) a h claims ws).1.u.take G.uWords) ep H v (unionShape G).rowVars
                        ⟨[], (blkPrepTuple G (unionShape G) a h claims ws).2.2.2.add (ep.mul (blkPrepTuple G (unionShape G) a h claims ws).2.1.1),
                          trE, padded (unionShape G) (blkPrepTuple G (unionShape G) a h claims ws).2.2.1,
                          padded (unionShape G) (blkPrepTuple G (unionShape G) a h claims ws).1.data,
                          (blkPrepTuple G (unionShape G) a h claims ws).1.pads ++
                            List.replicate ((2 ^ (unionShape G).rowVars - (unionShape G).rows) * (unionShape G).pads) Fp2.zero⟩ b2
                      have hSrc1 : (blkPrepTuple G (unionShape G) a h claims ws).1 =
                          ⟨a.source.data ++ h.source.data, a.source.pads ++ h.source.pads, h.source.u⟩ := by
                        unfold blkPrepTuple; dsimp only; rw [hUnion]; rfl
                      have hpadL := fold_padded_lens (s := unionShape G)
                        (src := (blkPrepTuple G (unionShape G) a h claims ws).1)
                        (by rw [hSrc1]; exact hUData)
                        (by rw [hSrc1]; exact hUPads) hbg.2.2.2.2.2.2.2.2.2.1.2.1
                      have hfdLen : rf.2.data.length = (unionShape G).width := by rw [← hrfEq, hFold.2.2.2.2.1]; exact hpadL.1
                      have hfpLen : rf.2.pads.length = (unionShape G).pads := by rw [← hrfEq, hFold.2.2.2.2.2.1]; exact hpadL.2
                      have hCanF := hFold.2.2.2.2.2.2.2 hbg.2.2.2.2.2.2.2.2.2.1.1
                      rw [hrfEq] at hCanF
                      have hSW := switchPack_ok_of_fold (oldU := (blkPrepTuple G (unionShape G) a h claims ws).1.u)
                        hbg.2.2.2.2.2.2.2.2.2.1 hfdLen hfpLen hCanF.1 hCanF.2.1
                        (by rw [hSrc1]; exact hUU) (by rw [hSrc1]; exact hHW.uCan)
                        (by simpa [hbg.2.2.2.2.2.2.2.2.2.2.2.2.1] using hCo.1)
                      obtain ⟨nxtS, hswEq, hNxtW⟩ := hSW
                      have hw2SVal : w2S = nxtS := by rw [← hw2SEq, hrfEq, hbg.2.2.2.2.2.2.1, hswEq]; rfl
                      have hOdW := commitTowerTreeFixedProg_res_well Lq hL20 cs tid2 laterV2.w2 hD2 laterV2.w2.maskWords w2S co.firstSwitch.salts H v bW2
                      rw [commitTowerTreeFixedProg_res] at hOdW
                      have hod2Val : od2 = ⟨G.w2, (levelsOfV v (jTreeDepth tid2) bW2).getRoot,
                          (physicalRows G.w2 G.w2.maskWords w2S).map (fun r => encodeCoeffRow G.w2 r.1 r.2),
                          co.firstSwitch.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tid2) bW2)⟩ := by
                        rw [← hod2Eq, hw2SEq]
                      refine ⟨by rw [← hrfEq, hFold.1, hbg.2.2.2.2.2.2.2.2.1],
                        fun r hr => by rw [← hrfEq] at hr; exact hFold.2.1 r hr,
                        by dsimp only [blkPrepTuple]; unfold maskCubeSum; exact fp2_add_canon _ _,
                        hw2SVal ▸ hNxtW,
                        by rw [hod2Val, hbg.2.2.2.2.2.2.1]; exact hOdW,
                        by rw [hod2Val], by rw [hod2Val], by rw [hod2Val],
                        by rw [← hrfEq]; exact hw2SEq, hrfEq.symm⟩
                    obtain ⟨hfl₁, hrc₁, hmc₁, hw2S₁, hw2O₁, hw2R₁, hw2Sa₁, hw2Rows₁, hw2Sw₁, hrf₁Eq⟩ :=
                      hFWShape cs₁ a₁ h₁ hSrcA₁ hSrcH₁ coins₁ hCo₁ eps₁ trEps₁ rf₁ w2Src₁ odW2₁ hFW₁
                    obtain ⟨hfl₂, hrc₂, hmc₂, hw2S₂, hw2O₂, hw2R₂, hw2Sa₂, hw2Rows₂, hw2Sw₂, hrf₂Eq⟩ :=
                      hFWShape cs₂ a₂ h₂ hSrcA₂ hSrcH₂ coins₂ hCo₂ eps₂ trEps₂ rf₂ w2Src₂ odW2₂ hFW₂
                    obtain ⟨rIdx₁, t3₁, hidx₁, hcols₁Val, ht3₁, hdr₁⟩ :=
                      blockTowerIdxDrawProg_unpack Lq hL20 G a₁ h₁ rf₁.2 odW2₁ H v b3 hID₁
                    obtain ⟨rIdx₂, t3₂, hidx₂, hcols₂Val, ht3₂, hdr₂⟩ :=
                      blockTowerIdxDrawProg_unpack Lq hL20 G a₂ h₂ rf₂.2 odW2₂ H v b3 hID₂
                    let posFirst := decodeChIdx G.a.domain G.a.checks ((List.range ((G.a.checks + 3) / 4)).map fun k => v (base + blkTowerW2Off + treePtLen tid2 + 1 + k))
                    have hrIdx1Eq : rIdx₁.1 = posFirst := by rw [← hidx₁, chIdxFixedProg_res, hbIdxEq]
                    have hrIdx2Eq : rIdx₂.1 = posFirst := by rw [← hidx₂, chIdxFixedProg_res, hbIdxEq]
                    have hposFLen : posFirst.length = G.a.checks := decodeChIdx_length G.a.domain G.a.checks _ (by simp)
                    have hposFLtA : ∀ p ∈ posFirst, p < 2 ^ G.a.codeLog := decodeChIdx_lt G.a.codeLog G.a.checks _
                    have hposFLtH : ∀ p ∈ posFirst, p < 2 ^ G.h.codeLog := hbg.2.2.2.2.2.1 ▸ hposFLtA
                    obtain ⟨oc₁, hoc₁, hocL₁, hocM₁, hocA₁⟩ := pairOpen_levelsOfV_col OldCol.mk OldCol.pos OldCol.a OldCol.h
                      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) hOdA₁ hOdH₁ posFirst hposFLtA hposFLtH
                    obtain ⟨oc₂, hoc₂, hocL₂, hocM₂, hocA₂⟩ := pairOpen_levelsOfV_col OldCol.mk OldCol.pos OldCol.a OldCol.h
                      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) hOdA₂ hOdH₂ posFirst hposFLtA hposFLtH
                    have hc₁Eq : cols₁ = oc₁ := by rw [hcols₁Val, hrIdx1Eq, hoc₁]; rfl
                    have hc₂Eq : cols₂ = oc₂ := by rw [hcols₂Val, hrIdx2Eq, hoc₂]; rfl
                    have hlimAOk := hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have hlimHOk := hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    cases hlimA : jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog with
                    | error _ => rw [hlimA] at hlimAOk; cases hlimAOk
                    | ok sizeA =>
                      cases hlimH : jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog with
                      | error _ => rw [hlimH] at hlimHOk; cases hlimHOk
                      | ok sizeH =>
                        have hwellOf : ∀ (oc : List OldCol),
                            (∀ o ∈ oc, o.pos < 2 ^ G.a.codeLog ∧ o.pos < 2 ^ G.h.codeLog ∧
                              o.a.words.length = G.a.lanes ∧ o.a.path.length = G.a.codeLog ∧ (∀ w ∈ o.a.words, w.v < P64) ∧
                              o.h.words.length = G.h.lanes ∧ o.h.path.length = G.h.codeLog ∧ (∀ w ∈ o.h.words, w.v < P64)) →
                            ∀ o ∈ oc, wellSized G.a o.pos o.a = true ∧ wellSized G.h o.pos o.h = true := fun oc hall o ho => by
                          obtain ⟨hpA, hpH, hwa, hpa, hca, hwh, hph, hch⟩ := hall o ho
                          have h1' : wellSized G.a o.pos o.a = true := by
                            unfold wellSized; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
                            exact ⟨hpA, hwa, hpa, fun w hw => hca w hw⟩
                          have h2' : wellSized G.h o.pos o.h = true := by
                            unfold wellSized; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
                            exact ⟨hpH, hwh, hph, fun w hw => hch w hw⟩
                          exact ⟨h1', h2'⟩
                        let fp₁ : FirstRungP := ⟨odW2₁.root, ⟨p₁.2.2.2, rf₁.1⟩, cols₁⟩
                        let fp₂ : FirstRungP := ⟨odW2₂.root, ⟨p₂.2.2.2, rf₂.1⟩, cols₂⟩
                        obtain ⟨bEnc₁, hfe₁, hfeLen₁⟩ := firstEncodePure_ok_len G sizeA sizeH hbg.2.2.2.2.1 hlimA hlimH fp₁
                          (by dsimp only [fp₁]; rw [hc₁Eq, hocL₁, hposFLen]) hfl₁ hmc₁ hrc₁
                          (by dsimp only [fp₁]; rw [hc₁Eq]; exact hwellOf oc₁ fun o ho => by have h := hocA₁ o ho; exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩)
                        obtain ⟨bEnc₂, hfe₂, hfeLen₂⟩ := firstEncodePure_ok_len G sizeA sizeH hbg.2.2.2.2.1 hlimA hlimH fp₂
                          (by dsimp only [fp₂]; rw [hc₂Eq, hocL₂, hposFLen]) hfl₂ hmc₂ hrc₂
                          (by dsimp only [fp₂]; rw [hc₂Eq]; exact hwellOf oc₂ fun o ho => by have h := hocA₂ o ho; exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩)
                        have hTs₁ : TailShape laterV2 suf₁ := by
                          have h := suffixFixedProg_res_shape hL20 cs₁ .blkOpen 21 laterV2 tid3 tid4 tidM
                            hD3 hD4 hDM hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            ⟨w2Src₁, odW2₁⟩ hw2S₁ bW2 (blkMakeB2 G p₁.2.1.2 rf₁.2.point eps₁ rDr₁) coins₁ hCo₁.2.1 hCo₁.2.2.1 hCo₁.2.2.2 H v b4 hw2O₁
                          rw [hSuf₁] at h; exact h
                        have hTs₂ : TailShape laterV2 suf₂ := by
                          have h := suffixFixedProg_res_shape hL20 cs₂ .blkOpen 21 laterV2 tid3 tid4 tidM
                            hD3 hD4 hDM hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            ⟨w2Src₂, odW2₂⟩ hw2S₂ bW2 (blkMakeB2 G p₂.2.1.2 rf₂.2.point eps₂ rDr₂) coins₂ hCo₂.2.1 hCo₂.2.2.1 hCo₂.2.2.2 H v b4 hw2O₂
                          rw [hSuf₂] at h; exact h
                        have hBytesEq := hb₁.trans (hBytes.trans hb₂.symm)
                        rw [hfe₁, hfe₂] at hBytesEq; dsimp only [Option.getD_some] at hBytesEq
                        simp only [List.append_assoc] at hBytesEq
                        have hB1 := List.append_cancel_left hBytesEq
                        have hEncLenEq : bEnc₁.length = bEnc₂.length := by
                          rw [hfeLen₁, hfeLen₂]; dsimp only [fp₁, fp₂]; rw [hc₁Eq, hc₂Eq, hocM₁, hocM₂]
                        obtain ⟨_, hB2⟩ := List.append_inj hB1 (by rw [leBytes_length, leBytes_length])
                        obtain ⟨hbEncEq, hsufBytesEq⟩ := List.append_inj hB2 hEncLenEq
                        have hsufEq : suf₁ = suf₂ := encodeSuffix_inj laterV2 hTs₁ hTs₂ hsufBytesEq
                        obtain ⟨_, hFoldEq, hOldColsEq⟩ := firstEncodePure_inj G sizeA sizeH hlimA hlimH
                          hfe₁ (hbEncEq ▸ hfe₂) (by dsimp only [fp₁, fp₂]; rw [hc₁Eq, hc₂Eq, hocM₁, hocM₂])
                          (fun x hx y hy hxy => by
                            dsimp only [fp₁] at hx hy
                            rw [hc₁Eq] at hx hy; have h1 := hocA₁ x hx; have h2 := hocA₁ y hy
                            rw [h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, hxy]; exact ⟨rfl, rfl⟩)
                          (fun x hx y hy hxy => by
                            dsimp only [fp₂] at hx hy
                            rw [hc₂Eq] at hx hy; have h1 := hocA₂ x hx; have h2 := hocA₂ y hy
                            rw [h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, hxy]; exact ⟨rfl, rfl⟩)
                          (fun x hx y hy hxy => by
                            dsimp only [fp₁] at hx hy
                            rw [hc₁Eq] at hx hy; have h1 := hocA₁ x hx; have h2 := hocA₁ y hy
                            rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hxy]; exact ⟨rfl, rfl⟩)
                          (fun x hx y hy hxy => by
                            dsimp only [fp₂] at hx hy
                            rw [hc₂Eq] at hx hy; have h1 := hocA₂ x hx; have h2 := hocA₂ y hy
                            rw [h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, hxy]; exact ⟨rfl, rfl⟩)
                        obtain ⟨hsumEq, hrdsEq⟩ := FoldP.mk.inj hFoldEq
                        have hEpsEq : (eps₁, trEps₁) = (eps₂, trEps₂) := by
                          rw [← hEps₁, ← hEps₂, hRootA, hRootH, hcbEq, hsumEq]
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEpsEq
                        obtain ⟨hfPt, hfSum, hfTr, hfPtAt⟩ :=
                          foldRoundsFixedProg_ptAt_det Lq hL20 .blkOpen (unionShape G).rowVars
                            (p₁.1.u.take G.uWords) (p₂.1.u.take G.uWords) eps₁ H v (unionShape G).rowVars
                            ⟨[], p₁.2.2.2.add (eps₁.mul p₁.2.1.1), trEps₁, padded (unionShape G) p₁.2.2.1,
                              padded (unionShape G) p₁.1.data,
                              p₁.1.pads ++ List.replicate ((2 ^ (unionShape G).rowVars - (unionShape G).rows) * (unionShape G).pads) Fp2.zero⟩
                            ⟨[], p₂.2.2.2.add (eps₁.mul p₂.2.1.1), trEps₁, padded (unionShape G) p₂.2.2.1,
                              padded (unionShape G) p₂.1.data,
                              p₂.1.pads ++ List.replicate ((2 ^ (unionShape G).rowVars - (unionShape G).rows) * (unionShape G).pads) Fp2.zero⟩
                            b2 rfl (by dsimp only; rw [hsumEq, hcbEq]) rfl (by rw [← hrf₁Eq, ← hrf₂Eq]; exact hrdsEq)
                        rw [← hrf₁Eq, ← hrf₂Eq] at hfPt hfSum hfTr
                        have hrIdxEq : rIdx₁ = rIdx₂ := by rw [← hidx₁, ← hidx₂, hfTr]
                        subst hrIdxEq
                        have hAHOpen : ∀ p ∈ posFirst,
                            a₁.oracle.rows.map (fun r => vget r p) = a₂.oracle.rows.map (fun r => vget r p) ∧
                            a₁.oracle.salts p = a₂.oracle.salts p ∧
                            h₁.oracle.rows.map (fun r => vget r p) = h₂.oracle.rows.map (fun r => vget r p) ∧
                            h₁.oracle.salts p = h₂.oracle.salts p := fun p hp => by
                          have hp1 := hp; rw [← hocM₁] at hp1; obtain ⟨x, hx, hxp⟩ := List.mem_map.mp hp1
                          have hp2 := hp; rw [← hocM₂] at hp2; obtain ⟨y, hy, hyp⟩ := List.mem_map.mp hp2
                          obtain ⟨hwa, hsa, hwh, hsh⟩ := hOldColsEq x (show x ∈ fp₁.cols by dsimp only [fp₁]; rw [hc₁Eq]; exact hx)
                            y (show y ∈ fp₂.cols by dsimp only [fp₂]; rw [hc₂Eq]; exact hy) (hxp.trans hyp.symm)
                          have hxA := hocA₁ x hx; have hyA := hocA₂ y hy
                          rw [hxp] at hxA; rw [hyp] at hyA
                          exact ⟨hxA.2.2.1.symm.trans (hwa.trans hyA.2.2.1), hxA.2.2.2.1.symm.trans (hsa.trans hyA.2.2.2.1),
                            hxA.2.2.2.2.2.2.2.1.symm.trans (hwh.trans hyA.2.2.2.2.2.2.2.1),
                            hxA.2.2.2.2.2.2.2.2.1.symm.trans (hsh.trans hyA.2.2.2.2.2.2.2.2.1)⟩
                        have hgensEq :
                            ((List.zip rIdx₁.1 cols₁).mapM fun x =>
                              (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₁.2.point)) (G.a.rows + G.h.rows)
                                (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] =
                            ((List.zip rIdx₁.1 cols₂).mapM fun x =>
                              (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₂.2.point)) (G.a.rows + G.h.rows)
                                (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] := by
                          rw [hfPt, hrIdx1Eq]
                          apply congrArg (fun o => Option.getD o [])
                          refine mapM_zip_congr _ (hc₁Eq ▸ hocL₁) (hc₂Eq ▸ hocL₂) fun i hi => ?_
                          have hi₁ : i < cols₁.length := by rw [hc₁Eq, hocL₁]; exact hi
                          have hi₂ : i < cols₂.length := by rw [hc₂Eq, hocL₂]; exact hi
                          have hx := List.getElem_mem (l := cols₁) (n := i) hi₁
                          have hy := List.getElem_mem (l := cols₂) (n := i) hi₂
                          have hpx : (cols₁[i]'hi₁).pos = posFirst[i] := by
                            have hmap := congrArg (fun l => l[i]?) (hc₁Eq ▸ hocM₁)
                            rw [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi] at hmap
                            exact Option.some.inj hmap
                          have hpy : (cols₂[i]'hi₂).pos = posFirst[i] := by
                            have hmap := congrArg (fun l => l[i]?) (hc₂Eq ▸ hocM₂)
                            rw [List.getElem?_map, List.getElem?_eq_getElem hi₂, List.getElem?_eq_getElem hi] at hmap
                            exact Option.some.inj hmap
                          obtain ⟨hwa, _, hwh, _⟩ := hOldColsEq _ hx _ hy (hpx.trans hpy.symm)
                          dsimp only; rw [hwa, hwh]
                        have ht3Eq : t3₁ = t3₂ := by rw [← ht3₁, ← ht3₂, hfSum, hgensEq]
                        subst ht3Eq
                        have hrDrEq : rDr₁ = rDr₂ := by rw [← hdr₁, ← hdr₂, hfSum, hgensEq]
                        obtain ⟨hsTrEq, hw2Open, hSufPt⟩ :=
                          suffixFixedProg_ptAt_det Lq hL20 cs₁ cs₂ .blkOpen 21 laterV2 tid3 tid4 tidM
                            hD3 hD4 hDM hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            hbg.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.1
                            ⟨w2Src₁, odW2₁⟩ ⟨w2Src₂, odW2₂⟩ hw2S₁ hw2S₂ bW2 bW2
                            (blkMakeB2 G p₁.2.1.2 rf₁.2.point eps₁ rDr₁) (blkMakeB2 G p₂.2.1.2 rf₂.2.point eps₁ rDr₂)
                            coins₁ coins₂ hCo₁.2.1 hCo₂.2.1 hCo₁.2.2.1 hCo₂.2.2.1
                            hsalt3₁ hsalt3₂ hsalt4₁ hsalt4₂ hsaltM₁ hsaltM₂ H v b4 j hw2O₁ hw2O₂
                            (hw2R₁.trans hw2R₂.symm) (by simp only [blkMakeB2, hrDrEq]) (by simp only [blkMakeB2, hrDrEq])
                            hSuf₁ hSuf₂ hsufEq
                            (fun p hp => by rw [hb4Eq]; exact hVis3 p (by rw [← hb4Eq]; exact hp))
                            (fun p hp => by rw [hb4Eq]; exact hVis4 p (by rw [← hb4Eq]; exact hp))
                            (fun p hp => by rw [hb4Eq]; exact hVisM p (by rw [← hb4Eq]; exact hp))
                        have hatEq : Tr.mk stA1 cA1 kA1 = Tr.mk stA2 cA2 kA2 := by rw [← hat₁, ← hat₂, hsTrEq]
                        refine ⟨by rw [← he₁, ← he₂, hatEq], hAHOpen, ?_⟩
                        unfold blockTowerFixedProgGen
                        refine ptAt_andThen_congr H v rfl
                          (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ outer)
                          (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ outer)
                          hWs.symm hWs₂.symm (fun _ => by rw [hRootA, hRootH]) (fun _ => ?_)
                        refine ptAt_andThen_congr H v rfl
                          (blockTowerPrepProg_ptLen Lq hL20 _ _ _ _ _ _)
                          (blockTowerPrepProg_ptLen Lq hL20 _ _ _ _ _ _)
                          hEps₁.symm hEps₂.symm (fun _ => by rw [hRootA, hRootH, hcbEq, hsumEq]) (fun _ => ?_)
                        refine ptAt_andThen_congr H v rfl
                          (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ tid2 _ _ _ _ _ _ _ _ _)
                          (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ tid2 _ _ _ _ _ _ _ _ _)
                          hFW₁.symm hFW₂.symm (fun _ => ?_) (fun _ => ?_)
                        · unfold blockTowerFoldW2Prog
                          refine ptAt_andThen_congr H v rfl
                            (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen (unionShape G).rowVars _ eps₁ (unionShape G).rowVars _)
                            (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen (unionShape G).rowVars _ eps₁ (unionShape G).rowVars _)
                            hrf₁Eq hrf₂Eq (fun _ => hfPtAt j) (fun _ => ?_)
                          exact ptAt_andThen_congr H v rfl
                            (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tid2 G.w2 G.w2.maskWords _ _)
                            (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tid2 G.w2 G.w2.maskWords _ _)
                            (commitTowerTreeFixedProg_res Lq hL20 cs₁ tid2 G.w2 G.w2.maskWords _ _ H v bW2).symm
                            (commitTowerTreeFixedProg_res Lq hL20 cs₂ tid2 G.w2 G.w2.maskWords _ _ H v bW2).symm
                            (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tid2 G.w2 G.w2.maskWords _ _ _ _ H v bW2 j fun p hp => by
                              have hp' : j = base + blkTowerW2Off + p.val := by rw [← hbW2Eq]; exact hp
                              obtain ⟨hw, hs⟩ := hw2Open p.val (by rw [hb4Eq]; exact hVis2 p hp')
                              rw [hw2Rows₁, hw2Rows₂] at hw
                              rw [hw2Sa₁, hw2Sa₂, hsalt2₁ p, hsalt2₂ p] at hs
                              rw [hw2Sw₁, hw2Sw₂]
                              exact ⟨hw, hs⟩)
                            (fun _ => ptAt_ret_congr H v _ _ _ _)
                        · refine ptAt_andThen_congr H v rfl
                            (blockTowerIdxDrawProg_ptLen Lq hL20 _ a₁ h₁ _ _)
                            (blockTowerIdxDrawProg_ptLen Lq hL20 _ a₂ h₂ _ _)
                            hID₁.symm hID₂.symm (fun _ => ?_) (fun _ => ?_)
                          · unfold blockTowerIdxDrawProg
                            refine ptAt_andThen_congr H v rfl
                              (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key rf₁.2.tr _ _ _)
                              (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key rf₂.2.tr _ _ _)
                              (trAbsorbKeyed_res Lq hL20 JTrTag.blkOpen.key rf₁.2.tr _ _ _ H v b3).symm
                              (trAbsorbKeyed_res Lq hL20 JTrTag.blkOpen.key rf₂.2.tr _ _ _ H v b3).symm
                              (fun _ => by rw [hfTr, hw2R₁, hw2R₂]) (fun _ => ?_)
                            refine ptAt_andThen_congr H v rfl
                              (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain _)
                              (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain _)
                              hidx₁.symm hidx₂.symm (fun _ => by rw [hfTr]) (fun _ => ?_)
                            let c1Raw := (rIdx₁.1.mapM fun position => do
                              let ac ← ProverCommit.opening a₁.oracle position
                              let hc ← ProverCommit.opening h₁.oracle position
                              some (⟨position, ac, hc⟩ : OldCol)).getD []
                            let c2Raw := (rIdx₁.1.mapM fun position => do
                              let ac ← ProverCommit.opening a₂.oracle position
                              let hc ← ProverCommit.opening h₂.oracle position
                              some (⟨position, ac, hc⟩ : OldCol)).getD []
                            have hgensEq' :
                                ((List.zip rIdx₁.1 c1Raw).mapM fun x =>
                                  (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₁.2.point)) (G.a.rows + G.h.rows)
                                    (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] =
                                ((List.zip rIdx₁.1 c2Raw).mapM fun x =>
                                  (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₂.2.point)) (G.a.rows + G.h.rows)
                                    (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] := by
                              dsimp only [c1Raw, c2Raw]; rw [← hcols₁Val, ← hcols₂Val]; exact hgensEq
                            have ht3Eq1 : t3₁ = (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx₁.2
                                (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rf₁.2.sum
                                  (((List.zip rIdx₁.1 c1Raw).mapM fun x =>
                                    (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₁.2.point)) (G.a.rows + G.h.rows)
                                      (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [])))
                                (padAbsOps_lab64 (blockT3Ops_lab64 rf₁.2.sum _))).res H v (b3 + 1 + (G.a.checks + 3) / 4) := by
                              refine ht3₁.symm.trans (trAbsOpsFixedProg_res_eq hL20 .blkOpen rIdx₁.2 ?_ _ _ H v _)
                              dsimp only [c1Raw]; rw [hcols₁Val]
                            have ht3Eq2 : t3₁ = (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx₁.2
                                (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rf₂.2.sum
                                  (((List.zip rIdx₁.1 c2Raw).mapM fun x =>
                                    (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rf₂.2.point)) (G.a.rows + G.h.rows)
                                      (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [])))
                                (padAbsOps_lab64 (blockT3Ops_lab64 rf₂.2.sum _))).res H v (b3 + 1 + (G.a.checks + 3) / 4) := by
                              refine ht3₂.symm.trans (trAbsOpsFixedProg_res_eq hL20 .blkOpen rIdx₁.2 ?_ _ _ H v _)
                              dsimp only [c2Raw]; rw [hcols₂Val]
                            dsimp only
                            refine ptAt_andThen_congr H v rfl
                              (trAbsOpsFixedProg_pad_ptLen hL20 .blkOpen (1 + 2 * G.a.checks) _ _ _)
                              (trAbsOpsFixedProg_pad_ptLen hL20 .blkOpen (1 + 2 * G.a.checks) _ _ _)
                              ht3Eq1 ht3Eq2
                              (fun _ => trAbsOpsFixedProg_ptAt_eq hL20 .blkOpen rIdx₁.2
                                (by rw [hfSum]; exact congrArg (padAbsOps _ ∘ blockT3Ops _) hgensEq') _ _ H v _ j)
                              (fun _ => ?_)
                            exact ptAt_andThen_congr H v rfl
                              (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks t3₁ _ _ _ _)
                              (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks t3₁ _ _ _ _)
                              rfl rfl
                              (fun _ => drawsFixedProg_ptAt_det Lq hL20 .blkOpen G.a.checks rfl rfl _ _ _ _ _ _ H v _ j)
                              (fun _ => ptAt_ret_congr H v _ _ _ _)
                          · unfold blockTowerEndProg
                            refine ptAt_andThen_congr H v rfl
                              (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 tid3 tid4 tidM _ _ coins₁)
                              (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 tid3 tid4 tidM _ _ coins₂)
                              hSuf₁.symm hSuf₂.symm (fun _ => hSufPt) (fun _ => ?_)
                            exact ptAt_andThen_congr H v rfl
                              (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)
                              (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)
                              hat₁.symm hat₂.symm (fun _ => by rw [hsTrEq])
                              (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- Full 5-stage `jointTowerFixedProgGen` `ptAt` determinism + `endTr` equality + opened `jointSrc` column provenance! -/
theorem jointTowerFixedProgGen_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tid2 tid3 tid4 tidM : JTreeId)
    (hD2 : shield3bOutJointGeo.later.w2.codeLog = jTreeDepth tid2)
    (hD3 : shield3bOutJointGeo.later.w3.codeLog = jTreeDepth tid3)
    (hD4 : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tid4)
    (hDM : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tidM)
    (source₁ source₂ : Committed) (bSrc₁ bSrc₂ : ℕ)
    (hSrcW₁ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords source₁.source)
    (hSrcW₂ : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords source₂.source)
    (claims : List SiteJ) (outer : Tr) (coins₁ coins₂ : TowerCoins)
    (hCo₁ : TowerCoinsOk shield3bOutJointGeo.src shield3bOutJointGeo.later coins₁)
    (hCo₂ : TowerCoinsOk shield3bOutJointGeo.src shield3bOutJointGeo.later coins₂)
    (hsalt2₁ : ∀ p : Fin (2 ^ jTreeDepth tid2), coins₁.firstSwitch.salts p.val = jLeafSalt cs₁ ⟨tid2, p⟩)
    (hsalt2₂ : ∀ p : Fin (2 ^ jTreeDepth tid2), coins₂.firstSwitch.salts p.val = jLeafSalt cs₂ ⟨tid2, p⟩)
    (hsalt3₁ : ∀ p : Fin (2 ^ jTreeDepth tid3), coins₁.secondSwitch.salts p.val = jLeafSalt cs₁ ⟨tid3, p⟩)
    (hsalt3₂ : ∀ p : Fin (2 ^ jTreeDepth tid3), coins₂.secondSwitch.salts p.val = jLeafSalt cs₂ ⟨tid3, p⟩)
    (hsalt4₁ : ∀ p : Fin (2 ^ jTreeDepth tid4), coins₁.thirdSwitch.salts p.val = jLeafSalt cs₁ ⟨tid4, p⟩)
    (hsalt4₂ : ∀ p : Fin (2 ^ jTreeDepth tid4), coins₂.thirdSwitch.salts p.val = jLeafSalt cs₂ ⟨tid4, p⟩)
    (hsaltM₁ : ∀ p : Fin (2 ^ jTreeDepth tidM), coins₁.base.salts p.val = jLeafSalt cs₁ ⟨tidM, p⟩)
    (hsaltM₂ : ∀ p : Fin (2 ^ jTreeDepth tidM), coins₂.base.salts p.val = jLeafSalt cs₂ ⟨tidM, p⟩)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hOdSrc₁ : OracleWell shield3bOutJointGeo.src source₁.oracle v bSrc₁)
    (hOdSrc₂ : OracleWell shield3bOutJointGeo.src source₂.oracle v bSrc₂)
    (hRoot : source₁.oracle.root = source₂.oracle.root)
    {bytes₁ bytes₂ : List UInt8} {endTr₁ endTr₂ : Tr}
    (hr₁ : (jointTowerFixedProgGen Lq hL20 cs₁ tid2 tid3 tid4 tidM source₁ claims outer coins₁).res H v base = (bytes₁, endTr₁))
    (hr₂ : (jointTowerFixedProgGen Lq hL20 cs₂ tid2 tid3 tid4 tidM source₂ claims outer coins₂).res H v base = (bytes₂, endTr₂))
    (hBytes : bytes₁ = bytes₂)
    (hVis2 : ∀ (p : Fin (2 ^ jTreeDepth tid2)), j = base + jointTowerW2Off + p.val →
      p.val ∈ decodeChIdx shield3bOutJointGeo.later.w2.domain shield3bOutJointGeo.later.w2.checks
        ((List.range ((shield3bOutJointGeo.later.w2.checks + 3) / 4)).map fun k =>
          v (base + jointTowerFirstTrLen + treePtLen tid2 + laterRungIdxOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + k)))
    (hVis3 : ∀ (p : Fin (2 ^ jTreeDepth tid3)),
      j = base + jointTowerFirstTrLen + treePtLen tid2 + laterRungTreeOff ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ + p.val →
      p.val ∈ decodeChIdx shield3bOutJointGeo.later.w3.domain shield3bOutJointGeo.later.w3.checks
        ((List.range ((shield3bOutJointGeo.later.w3.checks + 3) / 4)).map fun k =>
          v (base + jointTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + laterRungIdxOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tid4 + k)))
    (hVis4 : ∀ (p : Fin (2 ^ jTreeDepth tid4)),
      j = base + jointTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + laterRungTreeOff ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ + p.val →
      p.val ∈ decodeChIdx shield3bOutJointGeo.later.w4.domain shield3bOutJointGeo.later.w4.checks
        ((List.range ((shield3bOutJointGeo.later.w4.checks + 3) / 4)).map fun k =>
          v (base + jointTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tid4 + baseLineIdxOff tidM + k)))
    (hVisM : ∀ (p : Fin (2 ^ jTreeDepth tidM)),
      j = base + jointTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tid4 + p.val →
      p.val ∈ decodeChIdx shield3bOutJointGeo.later.w4.domain shield3bOutJointGeo.later.w4.checks
        ((List.range ((shield3bOutJointGeo.later.w4.checks + 3) / 4)).map fun k =>
          v (base + jointTowerFirstTrLen + treePtLen tid2 + laterRungLen ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ tid3 + laterRungLen ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tid4 + baseLineIdxOff tidM + k))) :
    endTr₁ = endTr₂ ∧
    (∀ p ∈ decodeChIdx shield3bOutJointGeo.src.domain shield3bOutJointGeo.src.checks
        ((List.range ((shield3bOutJointGeo.src.checks + 3) / 4)).map fun k =>
          v (base + jointTowerW2Off + treePtLen tid2 + 1 + k)),
      source₁.oracle.rows.map (fun r => vget r p) = source₂.oracle.rows.map (fun r => vget r p) ∧
      source₁.oracle.salts p = source₂.oracle.salts p) ∧
    (jointTowerFixedProgGen Lq hL20 cs₁ tid2 tid3 tid4 tidM source₁ claims outer coins₁).ptAt H v base j =
      (jointTowerFixedProgGen Lq hL20 cs₂ tid2 tid3 tid4 tidM source₂ claims outer coins₂).ptAt H v base j := by
  let g := shield3bOutJointGeo
  have hjg := jntG_geom_ok
  dsimp only at hjg
  let b1 := base + (jointOuterAbsLen + sites)
  let b2 := b1 + (9 + 1)
  let bW2 := b2 + 2 * g.src.rowVars
  let b3 := b2 + (2 * g.src.rowVars + treePtLen tid2)
  let b4 := b3 + jointTowerIdxDrawLen g.src.checks
  have hbW2Eq : bW2 = base + jointTowerW2Off := by unfold jointTowerW2Off; dsimp only [bW2, b2, b1, g]; omega
  have hbIdxEq : b3 + 1 = base + jointTowerW2Off + treePtLen tid2 + 1 := by
    unfold jointTowerW2Off; dsimp only [b3, b2, b1, g]; omega
  have hb4Eq : b4 = base + jointTowerFirstTrLen + treePtLen tid2 := by
    dsimp only [b4, b3, b2, b1, g]; unfold jointTowerFirstTrLen; omega
  unfold jointTowerFixedProgGen at hr₁ hr₂
  rw [PProg.res_andThen H v _ _ (jointOuterAbsLen + sites) base (jointTowerBindProg_ptLen Lq hL20 _ claims outer)] at hr₁ hr₂
  cases hWs : (jointTowerBindProg Lq hL20 source₁.oracle.root claims outer).res H v base with
  | mk ws trial =>
    have hWs₂ : (jointTowerBindProg Lq hL20 source₂.oracle.root claims outer).res H v base = (ws, trial) := by
      rw [← hRoot]; exact hWs
    rw [hWs] at hr₁; rw [hWs₂] at hr₂; dsimp only at hr₁ hr₂
    let p₁ := jntPrepTuple g source₁ claims ws
    let p₂ := jntPrepTuple g source₂ claims ws
    have hcbEq : p₁.1 = p₂.1 := rfl
    rw [PProg.res_andThen H v _ _ (9 + 1) b1 (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _)] at hr₁ hr₂
    cases hEps₁ : (jointTowerPrepProg Lq hL20 g source₁.oracle.root trial p₁.1.1 p₁.2.2.2).res H v b1 with
    | mk eps₁ trEps₁ =>
      cases hEps₂ : (jointTowerPrepProg Lq hL20 g source₂.oracle.root trial p₂.1.1 p₂.2.2.2).res H v b1 with
      | mk eps₂ trEps₂ =>
        rw [hEps₁] at hr₁; rw [hEps₂] at hr₂; dsimp only at hr₁ hr₂
        rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars + treePtLen tid2) b2
            (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ tid2 g source₁ _ _ _ _ _ _ coins₁)] at hr₁
        rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars + treePtLen tid2) b2
            (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ tid2 g source₂ _ _ _ _ _ _ coins₂)] at hr₂
        cases hFW₁ : (jointTowerFoldW2Prog Lq hL20 cs₁ tid2 g source₁ p₁.2.1 p₁.2.2.1 p₁.1.1 p₁.2.2.2 eps₁ trEps₁ coins₁).res H v b2 with
        | mk rf₁ qw₁ =>
          obtain ⟨w2Src₁, odW2₁⟩ := qw₁
          cases hFW₂ : (jointTowerFoldW2Prog Lq hL20 cs₂ tid2 g source₂ p₂.2.1 p₂.2.2.1 p₂.1.1 p₂.2.2.2 eps₂ trEps₂ coins₂).res H v b2 with
          | mk rf₂ qw₂ =>
            obtain ⟨w2Src₂, odW2₂⟩ := qw₂
            rw [hFW₁] at hr₁; rw [hFW₂] at hr₂; dsimp only at hr₁ hr₂
            rw [PProg.res_andThen H v _ _ (jointTowerIdxDrawLen g.src.checks) b3
                (jointTowerIdxDrawProg_ptLen Lq hL20 g source₁ _ _)] at hr₁
            rw [PProg.res_andThen H v _ _ (jointTowerIdxDrawLen g.src.checks) b3
                (jointTowerIdxDrawProg_ptLen Lq hL20 g source₂ _ _)] at hr₂
            cases hID₁ : (jointTowerIdxDrawProg Lq hL20 g source₁ rf₁.2 odW2₁).res H v b3 with
            | mk cols₁ rDr₁ =>
              cases hID₂ : (jointTowerIdxDrawProg Lq hL20 g source₂ rf₂.2 odW2₂).res H v b3 with
              | mk cols₂ rDr₂ =>
                rw [hID₁] at hr₁; rw [hID₂] at hr₂; dsimp only at hr₁ hr₂
                unfold jointTowerEndProg at hr₁ hr₂
                rw [PProg.res_andThen H v _ _ (suffixLen g.later tid3 tid4 tidM) b4
                    (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later tid3 tid4 tidM _ _ coins₁)] at hr₁
                rw [PProg.res_andThen H v _ _ (suffixLen g.later tid3 tid4 tidM) b4
                    (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later tid3 tid4 tidM _ _ coins₂)] at hr₂
                cases hSuf₁ : (suffixFixedProg Lq hL20 cs₁ .jointOpen 21 g.later tid3 tid4 tidM ⟨w2Src₁, odW2₁⟩
                    (jntMakeB2 g p₁.1.2 rf₁.2.point eps₁ rDr₁) coins₁).res H v b4 with
                | mk suf₁ sTr₁ =>
                  cases hSuf₂ : (suffixFixedProg Lq hL20 cs₂ .jointOpen 21 g.later tid3 tid4 tidM ⟨w2Src₂, odW2₂⟩
                      (jntMakeB2 g p₂.1.2 rf₂.2.point eps₂ rDr₂) coins₂).res H v b4 with
                  | mk suf₂ sTr₂ =>
                    rw [hSuf₁] at hr₁; rw [hSuf₂] at hr₂; dsimp only at hr₁ hr₂
                    rw [PProg.res_andThen H v _ _ 2 (b4 + suffixLen g.later tid3 tid4 tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)] at hr₁ hr₂
                    cases hat₁ : (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps sTr₁) _).res H v (b4 + suffixLen g.later tid3 tid4 tidM) with | mk stA1 cA1 kA1 =>
                    cases hat₂ : (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps sTr₂) _).res H v (b4 + suffixLen g.later tid3 tid4 tidM) with | mk stA2 cA2 kA2 =>
                    rw [hat₁] at hr₁; rw [hat₂] at hr₂; dsimp only [PProg.res] at hr₁ hr₂
                    obtain ⟨hb₁, he₁⟩ := Prod.mk.inj hr₁
                    obtain ⟨hb₂, he₂⟩ := Prod.mk.inj hr₂
                    have hFWShape : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (src : Committed)
                        (hSW : SourceWell g.src g.src.maskWords src.source)
                        (co : TowerCoins) (hCo : TowerCoinsOk g.src g.later co)
                        (ep : Fp2) (trE : Tr) (rf : List (Fp2 × Fp2) × RoundState) (w2S : SourceRows) (od2 : OracleData),
                        (jointTowerFoldW2Prog Lq hL20 cs tid2 g src (jntPrepTuple g src claims ws).2.1
                          (jntPrepTuple g src claims ws).2.2.1 (jntPrepTuple g src claims ws).1.1
                          (jntPrepTuple g src claims ws).2.2.2 ep trE co).res H v b2 = (rf, w2S, od2) →
                        rf.1.length = g.src.rowVars ∧
                        SourceWell g.later.w2 g.later.w2.maskWords w2S ∧
                        OracleWell g.later.w2 od2 v bW2 ∧
                        od2.root = (levelsOfV v (jTreeDepth tid2) bW2).getRoot ∧
                        od2.salts = co.firstSwitch.salts ∧
                        od2.rows = (physicalRows g.later.w2 g.later.w2.maskWords w2S).map (fun r => encodeCoeffRow g.later.w2 r.1 r.2) ∧
                        (switchPack g.src g.later.w2 rf.2 src.source.u co.firstSwitch).getD ⟨[], [], []⟩ = w2S ∧
                        rf = (foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars
                          (jntPrepTuple g src claims ws).2.2.1 ep g.src.rowVars
                          ⟨[], (jntPrepTuple g src claims ws).2.2.2.add (ep.mul (jntPrepTuple g src claims ws).1.1),
                            trE, padded g.src (jntPrepTuple g src claims ws).2.1,
                            padded g.src src.source.data,
                            src.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩).res H v b2 := by
                      intro cs src hSW co hCo ep trE rf w2S od2 hfw
                      unfold jointTowerFoldW2Prog at hfw
                      rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars) b2 (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ ep g.src.rowVars _),
                          PProg.res_andThen H v _ _ (treePtLen tid2) bW2 (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid2 g.later.w2 g.later.w2.maskWords _ _),
                          commitTowerTreeFixedProg_res Lq hL20 cs tid2 g.later.w2 g.later.w2.maskWords _ _ H v bW2] at hfw
                      dsimp only [PProg.res] at hfw
                      obtain ⟨hrfEq, hqEq⟩ := Prod.mk.inj hfw
                      obtain ⟨hw2SEq, hod2Eq⟩ := Prod.mk.inj hqEq
                      have hFold := foldRoundsFixedProg_res_shape Lq hL20 .jointOpen g.src.rowVars (jntPrepTuple g src claims ws).2.2.1 ep H v g.src.rowVars
                        ⟨[], (jntPrepTuple g src claims ws).2.2.2.add (ep.mul (jntPrepTuple g src claims ws).1.1),
                          trE, padded g.src (jntPrepTuple g src claims ws).2.1,
                          padded g.src src.source.data,
                          src.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩ b2
                      have hpadL := fold_padded_lens hSW.dataLen hSW.padsLen hjg.2.2.1.2.1
                      have hfdLen : rf.2.data.length = g.src.width := by rw [← hrfEq, hFold.2.2.2.2.1]; exact hpadL.1
                      have hfpLen : rf.2.pads.length = g.src.pads := by rw [← hrfEq, hFold.2.2.2.2.2.1]; exact hpadL.2
                      have hCanF := hFold.2.2.2.2.2.2.2 hjg.2.2.1.1; rw [hrfEq] at hCanF
                      have huL : src.source.u.length = g.src.maskWords + g.src.pads := by
                        have h1 := hSW.uLen; rw [show wantMask g.src = true from hjg.1] at h1; simpa using h1
                      obtain ⟨nxtS, hswEq, hNxtW⟩ := switchPack_ok_of_fold hjg.2.2.1 hfdLen hfpLen hCanF.1 hCanF.2.1 huL hSW.uCan
                        (by simpa [hjg.2.2.2.2.2.1] using hCo.1)
                      have hw2SVal : w2S = nxtS := by rw [← hw2SEq, hrfEq, hswEq]; rfl
                      have hOdW := commitTowerTreeFixedProg_res_well Lq hL20 cs tid2 g.later.w2 hD2 g.later.w2.maskWords w2S co.firstSwitch.salts H v bW2
                      rw [commitTowerTreeFixedProg_res] at hOdW
                      have hod2Val : od2 = ⟨g.later.w2, (levelsOfV v (jTreeDepth tid2) bW2).getRoot,
                          (physicalRows g.later.w2 g.later.w2.maskWords w2S).map (fun r => encodeCoeffRow g.later.w2 r.1 r.2),
                          co.firstSwitch.salts, merkleLevelsToArrays (levelsOfV v (jTreeDepth tid2) bW2)⟩ := by
                        rw [← hod2Eq, hw2SEq]
                      exact ⟨by rw [← hrfEq, hFold.1], hw2SVal ▸ hNxtW, by rw [hod2Val]; exact hOdW,
                        by rw [hod2Val], by rw [hod2Val], by rw [hod2Val],
                        by rw [← hrfEq]; exact hw2SEq, hrfEq.symm⟩
                    obtain ⟨hfl₁, hw2S₁, hw2O₁, hw2R₁, hw2Sa₁, hw2Rows₁, hw2Sw₁, hrf₁Eq⟩ :=
                      hFWShape cs₁ source₁ hSrcW₁ coins₁ hCo₁ eps₁ trEps₁ rf₁ w2Src₁ odW2₁ hFW₁
                    obtain ⟨hfl₂, hw2S₂, hw2O₂, hw2R₂, hw2Sa₂, hw2Rows₂, hw2Sw₂, hrf₂Eq⟩ :=
                      hFWShape cs₂ source₂ hSrcW₂ coins₂ hCo₂ eps₂ trEps₂ rf₂ w2Src₂ odW2₂ hFW₂
                    obtain ⟨rIdx₁, t3₁, hidx₁, hcols₁Val, ht3₁, hdr₁⟩ :=
                      jointTowerIdxDrawProg_unpack Lq hL20 g source₁ rf₁.2 odW2₁ H v b3 hID₁
                    obtain ⟨rIdx₂, t3₂, hidx₂, hcols₂Val, ht3₂, hdr₂⟩ :=
                      jointTowerIdxDrawProg_unpack Lq hL20 g source₂ rf₂.2 odW2₂ H v b3 hID₂
                    let posFirst := decodeChIdx g.src.domain g.src.checks ((List.range ((g.src.checks + 3) / 4)).map fun k => v (base + jointTowerW2Off + treePtLen tid2 + 1 + k))
                    have hrIdx1Eq : rIdx₁.1 = posFirst := by rw [← hidx₁, chIdxFixedProg_res, hbIdxEq]
                    have hrIdx2Eq : rIdx₂.1 = posFirst := by rw [← hidx₂, chIdxFixedProg_res, hbIdxEq]
                    have hposFLen : posFirst.length = g.src.checks := decodeChIdx_length g.src.domain g.src.checks _ (by simp)
                    have hposFLt : ∀ p ∈ posFirst, p < 2 ^ g.src.codeLog := decodeChIdx_lt g.src.codeLog g.src.checks _
                    obtain ⟨oc₁, hoc₁, hocL₁, hocM₁, hocA₁⟩ := openAt_levelsOfV_col (src := source₁.source) hOdSrc₁ posFirst hposFLt
                    obtain ⟨oc₂, hoc₂, hocL₂, hocM₂, hocA₂⟩ := openAt_levelsOfV_col (src := source₂.source) hOdSrc₂ posFirst hposFLt
                    have hc₁Eq : cols₁ = oc₁ := by rw [hcols₁Val, hrIdx1Eq, hoc₁]; rfl
                    have hc₂Eq : cols₂ = oc₂ := by rw [hcols₂Val, hrIdx2Eq, hoc₂]; rfl
                    have h64 : 2 ^ g.src.codeLog ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hjg.2.1
                    have hLs₁ : LaterShape g.src ⟨odW2₁.root, ⟨p₁.2.2.2, rf₁.1⟩, cols₁⟩ :=
                      ⟨hfl₁, by rw [hc₁Eq, hocL₁, hposFLen], fun o ho => by
                        rw [hc₁Eq] at ho; have h := hocA₁ o ho; exact ⟨lt_of_lt_of_le h.1 h64, h.2.2.2.1, h.2.2.2.2.1⟩⟩
                    have hLs₂ : LaterShape g.src ⟨odW2₂.root, ⟨p₂.2.2.2, rf₂.1⟩, cols₂⟩ :=
                      ⟨hfl₂, by rw [hc₂Eq, hocL₂, hposFLen], fun o ho => by
                        rw [hc₂Eq] at ho; have h := hocA₂ o ho; exact ⟨lt_of_lt_of_le h.1 h64, h.2.2.2.1, h.2.2.2.2.1⟩⟩
                    have hTs₁ : TailShape g.later suf₁ := by
                      have h := suffixFixedProg_res_shape hL20 cs₁ .jointOpen 21 g.later tid3 tid4 tidM
                        hD3 hD4 hDM hjg.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.1
                        hjg.2.2.2.2.2.1 hjg.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.2.2
                        hjg.2.2.2.1 hjg.2.2.2.2.1 hjg.2.2.2.2.2.2.2.1
                        ⟨w2Src₁, odW2₁⟩ hw2S₁ bW2 (jntMakeB2 g p₁.1.2 rf₁.2.point eps₁ rDr₁) coins₁ hCo₁.2.1 hCo₁.2.2.1 hCo₁.2.2.2 H v b4 hw2O₁
                      rw [hSuf₁] at h; exact h
                    have hTs₂ : TailShape g.later suf₂ := by
                      have h := suffixFixedProg_res_shape hL20 cs₂ .jointOpen 21 g.later tid3 tid4 tidM
                        hD3 hD4 hDM hjg.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.1
                        hjg.2.2.2.2.2.1 hjg.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.2.2
                        hjg.2.2.2.1 hjg.2.2.2.2.1 hjg.2.2.2.2.2.2.2.1
                        ⟨w2Src₂, odW2₂⟩ hw2S₂ bW2 (jntMakeB2 g p₂.1.2 rf₂.2.point eps₂ rDr₂) coins₂ hCo₂.2.1 hCo₂.2.2.1 hCo₂.2.2.2 H v b4 hw2O₂
                      rw [hSuf₂] at h; exact h
                    obtain ⟨hFirstEq, hsufEq⟩ := encodeJointTower_inj g hLs₁ hLs₂ hTs₁ hTs₂ (hb₁.trans (hBytes.trans hb₂.symm))
                    obtain ⟨_, hFoldEq, hcolsEq⟩ := LaterP.mk.inj hFirstEq
                    obtain ⟨hsumEq, hrdsEq⟩ := FoldP.mk.inj hFoldEq
                    have hEpsEq : (eps₁, trEps₁) = (eps₂, trEps₂) := by
                      rw [← hEps₁, ← hEps₂, hRoot, hcbEq, hsumEq]
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEpsEq
                    obtain ⟨hfPt, hfSum, hfTr, hfPtAt⟩ :=
                      foldRoundsFixedProg_ptAt_det Lq hL20 .jointOpen g.src.rowVars
                        p₁.2.2.1 p₂.2.2.1 eps₁ H v g.src.rowVars
                        ⟨[], p₁.2.2.2.add (eps₁.mul p₁.1.1), trEps₁, padded g.src p₁.2.1, padded g.src source₁.source.data,
                          source₁.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩
                        ⟨[], p₂.2.2.2.add (eps₁.mul p₂.1.1), trEps₁, padded g.src p₂.2.1, padded g.src source₂.source.data,
                          source₂.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩
                        b2 rfl (by dsimp only; rw [hsumEq, hcbEq]) rfl (by rw [← hrf₁Eq, ← hrf₂Eq]; exact hrdsEq)
                    rw [← hrf₁Eq, ← hrf₂Eq] at hfPt hfSum hfTr
                    have hrIdxEq : rIdx₁ = rIdx₂ := by rw [← hidx₁, ← hidx₂, hfTr]
                    subst hrIdxEq
                    have hSrcOpen : ∀ p ∈ posFirst,
                        source₁.oracle.rows.map (fun r => vget r p) = source₂.oracle.rows.map (fun r => vget r p) ∧
                        source₁.oracle.salts p = source₂.oracle.salts p := fun p hp => by
                      rw [← hocM₁] at hp
                      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
                      have h1 := hocA₁ o ho
                      have h2 := hocA₂ o ((hc₁Eq.symm.trans (hcolsEq.trans hc₂Eq)) ▸ ho)
                      exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.1.symm.trans h2.2.2.1⟩
                    have ht3Eq : t3₁ = t3₂ := by rw [← ht3₁, ← ht3₂, hfPt, hfSum, hcolsEq]
                    subst ht3Eq
                    have hrDrEq : rDr₁ = rDr₂ := by rw [← hdr₁, ← hdr₂, hfPt, hfSum, hcolsEq]
                    obtain ⟨hsTrEq, hw2Open, hSufPt⟩ :=
                      suffixFixedProg_ptAt_det Lq hL20 cs₁ cs₂ .jointOpen 21 g.later tid3 tid4 tidM
                        hD3 hD4 hDM hjg.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.1
                        hjg.2.2.2.2.2.1 hjg.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.1
                        hjg.2.2.2.1 hjg.2.2.2.2.1
                        ⟨w2Src₁, odW2₁⟩ ⟨w2Src₂, odW2₂⟩ hw2S₁ hw2S₂ bW2 bW2
                        (jntMakeB2 g p₁.1.2 rf₁.2.point eps₁ rDr₁) (jntMakeB2 g p₂.1.2 rf₂.2.point eps₁ rDr₂)
                        coins₁ coins₂ hCo₁.2.1 hCo₂.2.1 hCo₁.2.2.1 hCo₂.2.2.1
                        hsalt3₁ hsalt3₂ hsalt4₁ hsalt4₂ hsaltM₁ hsaltM₂ H v b4 j hw2O₁ hw2O₂
                        (hw2R₁.trans hw2R₂.symm) (by simp only [jntMakeB2, hrDrEq]) (by simp only [jntMakeB2, hrDrEq])
                        hSuf₁ hSuf₂ hsufEq
                        (fun p hp => by rw [hb4Eq]; exact hVis3 p (by rw [← hb4Eq]; exact hp))
                        (fun p hp => by rw [hb4Eq]; exact hVis4 p (by rw [← hb4Eq]; exact hp))
                        (fun p hp => by rw [hb4Eq]; exact hVisM p (by rw [← hb4Eq]; exact hp))
                    have hatEq : Tr.mk stA1 cA1 kA1 = Tr.mk stA2 cA2 kA2 := by rw [← hat₁, ← hat₂, hsTrEq]
                    refine ⟨by rw [← he₁, ← he₂, hatEq], hSrcOpen, ?_⟩
                    unfold jointTowerFixedProgGen
                    refine ptAt_andThen_congr H v rfl
                      (jointTowerBindProg_ptLen Lq hL20 _ claims outer)
                      (jointTowerBindProg_ptLen Lq hL20 _ claims outer)
                      hWs.symm hWs₂.symm (fun _ => by rw [hRoot]) (fun _ => ?_)
                    refine ptAt_andThen_congr H v rfl
                      (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _)
                      (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _)
                      hEps₁.symm hEps₂.symm (fun _ => by rw [hRoot, hcbEq, hsumEq]) (fun _ => ?_)
                    refine ptAt_andThen_congr H v rfl
                      (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ tid2 g source₁ _ _ _ _ _ _ coins₁)
                      (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ tid2 g source₂ _ _ _ _ _ _ coins₂)
                      hFW₁.symm hFW₂.symm (fun _ => ?_) (fun _ => ?_)
                    · unfold jointTowerFoldW2Prog
                      refine ptAt_andThen_congr H v rfl
                        (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ eps₁ g.src.rowVars _)
                        (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ eps₁ g.src.rowVars _)
                        hrf₁Eq hrf₂Eq (fun _ => hfPtAt j) (fun _ => ?_)
                      exact ptAt_andThen_congr H v rfl
                        (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tid2 g.later.w2 g.later.w2.maskWords _ _)
                        (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tid2 g.later.w2 g.later.w2.maskWords _ _)
                        (commitTowerTreeFixedProg_res Lq hL20 cs₁ tid2 g.later.w2 g.later.w2.maskWords _ _ H v bW2).symm
                        (commitTowerTreeFixedProg_res Lq hL20 cs₂ tid2 g.later.w2 g.later.w2.maskWords _ _ H v bW2).symm
                        (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tid2 g.later.w2 g.later.w2.maskWords _ _ _ _ H v bW2 j fun p hp => by
                          have hp' : j = base + jointTowerW2Off + p.val := by rw [← hbW2Eq]; exact hp
                          obtain ⟨hw, hs⟩ := hw2Open p.val (by rw [hb4Eq]; exact hVis2 p hp')
                          rw [hw2Rows₁, hw2Rows₂] at hw
                          rw [hw2Sa₁, hw2Sa₂, hsalt2₁ p, hsalt2₂ p] at hs
                          rw [hw2Sw₁, hw2Sw₂]
                          exact ⟨hw, hs⟩)
                        (fun _ => ptAt_ret_congr H v _ _ _ _)
                    · refine ptAt_andThen_congr H v rfl
                        (jointTowerIdxDrawProg_ptLen Lq hL20 g source₁ _ _)
                        (jointTowerIdxDrawProg_ptLen Lq hL20 g source₂ _ _)
                        hID₁.symm hID₂.symm (fun _ => ?_) (fun _ => ?_)
                      · unfold jointTowerIdxDrawProg
                        refine ptAt_andThen_congr H v rfl
                          (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key rf₁.2.tr _ _ _)
                          (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key rf₂.2.tr _ _ _)
                          (trAbsorbKeyed_res Lq hL20 JTrTag.jointOpen.key rf₁.2.tr _ _ _ H v b3).symm
                          (trAbsorbKeyed_res Lq hL20 JTrTag.jointOpen.key rf₂.2.tr _ _ _ H v b3).symm
                          (fun _ => by rw [hfTr, hw2R₁, hw2R₂]) (fun _ => ?_)
                        refine ptAt_andThen_congr H v rfl
                          (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain _)
                          (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain _)
                          hidx₁.symm hidx₂.symm (fun _ => by rw [hfTr]) (fun _ => ?_)
                        have hcolsEq' : (openAt source₁ rIdx₁.1).getD [] = (openAt source₂ rIdx₁.1).getD [] := by
                          rw [← hcols₁Val, ← hcols₂Val]; exact hcolsEq
                        have ht3Eq1 : t3₁ = (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx₁.2
                            (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rf₁.2.sum
                              (((List.zip rIdx₁.1 ((openAt source₁ rIdx₁.1).getD [])).mapM fun x =>
                                (srcCol ((List.range g.src.rows).map (eqW rf₁.2.point)) g.src.rows x.2.col.words).map fun fu =>
                                  (x.1, fu.1, fu.2)).getD [])))
                            (padAbsOps_lab64 (jointT3Ops_lab64 rf₁.2.sum _))).res H v (b3 + 1 + (g.src.checks + 3) / 4) := by
                          refine ht3₁.symm.trans (trAbsOpsFixedProg_res_eq hL20 .jointOpen rIdx₁.2 ?_ _ _ H v _)
                          rw [hcols₁Val]
                        have ht3Eq2 : t3₁ = (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx₁.2
                            (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rf₂.2.sum
                              (((List.zip rIdx₁.1 ((openAt source₂ rIdx₁.1).getD [])).mapM fun x =>
                                (srcCol ((List.range g.src.rows).map (eqW rf₂.2.point)) g.src.rows x.2.col.words).map fun fu =>
                                  (x.1, fu.1, fu.2)).getD [])))
                            (padAbsOps_lab64 (jointT3Ops_lab64 rf₂.2.sum _))).res H v (b3 + 1 + (g.src.checks + 3) / 4) := by
                          refine ht3₂.symm.trans (trAbsOpsFixedProg_res_eq hL20 .jointOpen rIdx₁.2 ?_ _ _ H v _)
                          rw [hcols₂Val]
                        dsimp only
                        refine ptAt_andThen_congr H v rfl
                          (trAbsOpsFixedProg_pad_ptLen hL20 .jointOpen (1 + 2 * g.src.checks) _ _ _)
                          (trAbsOpsFixedProg_pad_ptLen hL20 .jointOpen (1 + 2 * g.src.checks) _ _ _)
                          ht3Eq1 ht3Eq2
                          (fun _ => trAbsOpsFixedProg_ptAt_eq hL20 .jointOpen rIdx₁.2
                            (by rw [hfPt, hfSum, hcolsEq']) _ _ H v _ j)
                          (fun _ => ?_)
                        exact ptAt_andThen_congr H v rfl
                          (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks t3₁ _ _ _ _)
                          (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks t3₁ _ _ _ _)
                          rfl rfl
                          (fun _ => drawsFixedProg_ptAt_det Lq hL20 .jointOpen g.src.checks rfl rfl _ _ _ _ _ _ H v _ j)
                          (fun _ => ptAt_ret_congr H v _ _ _ _)
                      · unfold jointTowerEndProg
                        refine ptAt_andThen_congr H v rfl
                          (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later tid3 tid4 tidM _ _ coins₁)
                          (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later tid3 tid4 tidM _ _ coins₂)
                          hSuf₁.symm hSuf₂.symm (fun _ => hSufPt) (fun _ => ?_)
                        exact ptAt_andThen_congr H v rfl
                          (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)
                          (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)
                          hat₁.symm hat₂.symm (fun _ => by rw [hsTrEq])
                          (fun _ => ptAt_ret_congr H v _ _ _ _)

end FullTowersDet

/-! ## 4. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxRs (b : UInt8) (w : Fp2) : RoundState :=
  ⟨[], Fp2.zero, ⟨⟨List.replicate 32 b, by simp⟩, 0, JTrTag.blkOpen.key⟩, [w], [Fp2.one], []⟩

theorem b1TowerDet_fixture :
    ((foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 1 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 =
      (foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 1 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) ∧
    ((foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 1 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 ≠
      (foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 2 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) := by
  refine ⟨(foldRoundsFixedProg_ptAt_det (2 ^ 20) le_rfl .blkOpen 1 [] [] Fp2.zero _ _ 1
    (fxRs 1 Fp2.zero) (fxRs 1 Fp2.zero) 0 rfl rfl rfl rfl).2.2.2 0, ?_⟩
  intro h
  have h1 := Option.some.inj h
  have h2 := congrArg (fun q : QB (2 ^ 20) => q.2.1) h1
  exact absurd h2 (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := UInt8
  premises b := b = 1
  honestAccepts b :=
    ((foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs b Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 =
      (foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 1 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) ∧
    ((foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs b Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 ≠
      (foldRoundsFixedProg (2 ^ 20) le_rfl .blkOpen 1 [] Fp2.zero 1 (fxRs 2 Fp2.zero)).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : UInt8), rfl, b1TowerDet_fixture⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerDet
