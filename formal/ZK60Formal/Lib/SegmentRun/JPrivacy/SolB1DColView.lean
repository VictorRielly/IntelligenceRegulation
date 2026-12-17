/-
Original tower columns reconstructed solely from retained field evaluations.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCol3
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCol2
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DColView

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol1 (zkdxCols zkdxLane zkdxExt zkdxWantU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseStoredPath)

/-- ORIGINAL physical words from retained row evaluations and U evaluation at ONE sampled column.
No source matrix, pads, native execution or encoder is an argument. -/
noncomputable def colViewWords (s : Shp) (rows : Fin s.rows → shdP_K) (mask : shdP_K) : List Fp :=
  (List.finRange s.rows).flatMap (fun r => zkdxLane (zkdxExt s.role) (rows r)) ++
    (if zkdxWantU s.role then zkdxLane true mask else [])

/-- Ordered original sampled columns (duplicates kept) from ONLY retained opened values and public metadata. -/
noncomputable def colViewCols {q : ℕ} (s : Shp) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (pos : Fin q → ℕ) (rows : Fin s.rows → Fin q → shdP_K) (mask : Fin q → shdP_K) : List Opened :=
  List.ofFn fun t => ⟨pos t,⟨colViewWords s (fun r => rows r t) (mask t),salts (pos t),
    towerBaseStoredPath s.codeLog tree (pos t)⟩⟩

/-- The generic raw restorer is exactly the retained-value restorer at its original evaluations.
This one-sided normalization unfolds identical ordered List.ofFn programs, not different encoders. -/
theorem colView_evals {q : ℕ} (s : Shp) (uWords : ℕ) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (pos : Fin q → ℕ) (D : Fin s.rows → Fin s.width → shdP_K) (P : Fin s.rows → Fin s.pads → shdP_K)
    (U : Fin uWords → shdP_K) (UP : Fin s.pads → shdP_K) :
    zkdxCols s uWords tree salts pos D P U UP =
      colViewCols s tree salts pos
        (fun r t => rungEval (D r) (P r) (TowerColumn.pointK (K:=shdP_K) s.codeLog (pos t)))
        (fun t => rungEval (fun j : Fin s.width => uWord U j.val) UP
          (TowerColumn.pointK (K:=shdP_K) s.codeLog (pos t))) := rfl

/-- A current laterView's opened values reconstruct the ENTIRE original ordered column list.
The only generic input law is its public domain; installed consumers prove that law from the actual draw record. -/
theorem colView_later {q k : ℕ} (s : Shp) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (P : LaterPub shdP_K s.rows s.width q (2^s.codeLog))
    (G : (Fin s.rows → Fin s.width → shdP_K) → ℕ → shdP_K × shdP_K × shdP_K)
    (D : Fin s.rows → Fin s.width → shdP_K) (c : LaterCoins shdP_K s.rows s.pads k)
    (hX : ∀ t : Fin q,P.X (P.s t) = TowerColumn.pointK (K:=shdP_K) s.codeLog (P.s t).val) :
    zkdxCols s (2*k+1) tree salts (fun t => (P.s t).val) D c.1 c.2.1 c.2.2 =
      colViewCols s tree salts (fun t => (P.s t).val) (laterView P G D c).2.2.1 (laterView P G D c).2.2.2 := by
  rw [colView_evals]
  unfold colViewCols
  apply congrArg List.ofFn
  funext t
  dsimp only
  rw [← hX t]
  rfl

open ZK60.Lib.SegmentRun.JPrivacy.AstParams (RungDraws JointTowerDraws BlkTowerDraws rungPub)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead zkdxRead_ideal)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)

/-- The ACTUAL constructed rung domain, proved from the current draw-record constructor. -/
theorem colView_domain (a : Rung) (ha : a.codeLog ≤ 31) (d : RungDraws a)
    (w : Fin a.rows → Fin a.width → shdP_K) (t : Fin a.checks) :
    (rungPub a d w).X ((rungPub a d w).s t) =
      TowerColumn.pointK (K:=shdP_K) a.codeLog ((rungPub a d w).s t).val :=
  AstParams.towerDomain_eq_code a.codeLog ha (d.s t)

/-- SAME original U prefix and following pads read back to their exact retained coin values. -/
theorem colView_u_read {r Q k : ℕ} (c : LaterCoins shdP_K r Q k) :
    zkdxRead (n:=2*k+1) ((towerCoinsU c).take (2*k+1)) = c.2.1 ∧
    zkdxRead (n:=Q) ((towerCoinsU c).drop (2*k+1)) = c.2.2 := by
  constructor
  · unfold towerCoinsU
    rw [SolB1DTowerCoins.towerCoins_u_prefix,zkdxRead_ideal]
  · unfold towerCoinsU
    have hd : (idealExtWords c.2.1 ++ idealExtWords c.2.2).drop (2*k+1) = idealExtWords c.2.2 :=
      (congrArg (fun n => (idealExtWords c.2.1 ++ idealExtWords c.2.2).drop n)
        (SolB1DTowerBase.towerBaseWords_length c.2.1).symm).trans List.drop_left
    rw [hd,zkdxRead_ideal]

/-- Source-reading transport is a conclusion predicate; actual consumers construct every field internally. -/
def colViewSourceFields (s : Shp) (k : ℕ) (source : SourceRows)
    (D : Fin s.rows → Fin s.width → shdP_K) (c : LaterCoins shdP_K s.rows s.pads k) : Prop :=
  towerRowsMatrix s.rows s.width source.data = D ∧
    towerRowsMatrix s.rows s.pads source.pads = c.1 ∧
    zkdxRead (n:=2*k+1) (source.u.take (2*k+1)) = c.2.1 ∧
    zkdxRead (n:=s.pads) (source.u.drop (2*k+1)) = c.2.2

/-- Native source readings become only the current opened-value fields, using constructed transport facts. -/
theorem colView_source {q k : ℕ} (s : Shp) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (P : LaterPub shdP_K s.rows s.width q (2^s.codeLog))
    (G : (Fin s.rows → Fin s.width → shdP_K) → ℕ → shdP_K × shdP_K × shdP_K)
    (source : SourceRows) (D : Fin s.rows → Fin s.width → shdP_K) (c : LaterCoins shdP_K s.rows s.pads k)
    (hX : ∀ t : Fin q,P.X (P.s t) = TowerColumn.pointK (K:=shdP_K) s.codeLog (P.s t).val)
    (hf : colViewSourceFields s k source D c) :
    zkdxCols s (2*k+1) tree salts (fun t => (P.s t).val)
      (towerRowsMatrix s.rows s.width source.data) (towerRowsMatrix s.rows s.pads source.pads)
      (zkdxRead (n:=2*k+1) (source.u.take (2*k+1))) (zkdxRead (n:=s.pads) (source.u.drop (2*k+1))) =
      colViewCols s tree salts (fun t => (P.s t).val) (laterView P G D c).2.2.1 (laterView P G D c).2.2.2 := by
  rw [hf.1,hf.2.1,hf.2.2.1,hf.2.2.2]
  exact colView_later s tree salts P G D c hX

open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JEndpointPcsSpec JEndpointPcsOpenK JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB liftB)

/-- The original first joint opened-value view, normalized before any deployed data or config is present. -/
theorem colView_joint_projection {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB) :
    (D.view y z).2.1.2.2.2.1 = laterView rJ.P rJ.G
      (liftB (D.buildJ y z.2.1.2.1 z.2.1.1))
      (B1BasePad.padsVia B1Shear.basePad z.2.1.2.2.1.1) := by
  dsimp only [B1L1Base.JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  exact SolB1DFirstFold.firstFold_chain_head _ _ _ _

/-- Every first compact view is normalized with its OWN first-only base pads and SAME U/pad coins. -/
theorem colView_block_projection {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    ((D.view y z).2.2 k).2.2.2.1 = laterView (rB k).P (rB k).G
      (liftB (D.buildB k y (z.2.2 k).2.1 (z.2.2 k).1))
      (B1BasePad.padsVia B1Shear.basePad (z.2.2 k).2.2.1.1) := by
  dsimp only [B1L1Base.JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  exact SolB1DFirstFold.firstFold_chain_head _ _ _ _

/-- Read the original A prefix of an A-then-H row-major word list, without changing row order. -/
theorem colView_matrix_left (ra rh w : ℕ) (a h : List Fp2) (ha : a.length = ra*w) (i : Fin ra) :
    towerRowsMatrix (ra+rh) w (a++h) (Fin.castAdd rh i) = towerRowsMatrix ra w a i := by
  funext j
  unfold towerRowsMatrix
  change ((a++h).getD (i.val*w+j.val) Fp2.zero).toK shdP_U = (a.getD (i.val*w+j.val) Fp2.zero).toK shdP_U
  have hj : i.val*w+j.val < a.length := by
    rw [ha]
    calc
      i.val*w+j.val < i.val*w+w := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1)*w := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ ra*w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)
  rw [List.getD_append a h Fp2.zero _ hj]

/-- Read the original H suffix, with the exact A-row offset in the logical union. -/
theorem colView_matrix_right (ra rh w : ℕ) (a h : List Fp2) (ha : a.length = ra*w) (i : Fin rh) :
    towerRowsMatrix (ra+rh) w (a++h) (Fin.natAdd ra i) = towerRowsMatrix rh w h i := by
  funext j
  unfold towerRowsMatrix
  change ((a++h).getD ((ra+i.val)*w+j.val) Fp2.zero).toK shdP_U = (h.getD (i.val*w+j.val) Fp2.zero).toK shdP_U
  have hj : a.length ≤ (ra+i.val)*w+j.val := by rw [ha,Nat.add_mul]; omega
  rw [List.getD_append_right a h Fp2.zero _ hj,ha,
    show (ra+i.val)*w+j.val-ra*w = i.val*w+j.val by rw [Nat.add_mul]; omega]

/-- One complete raw column is determined by its opened values, original salt and stored path.
The conditional U clause is vacuous exactly for native A, whose physical rows contain no U. -/
theorem colView_col (s : Shp) (uw : ℕ) (tree : List (Array Dig)) (salts : ℕ → Dig) (pos : ℕ)
    (D : Fin s.rows → Fin s.width → shdP_K) (P : Fin s.rows → Fin s.pads → shdP_K)
    (U : Fin uw → shdP_K) (UP : Fin s.pads → shdP_K) (dv : Fin s.rows → shdP_K) (uv : shdP_K)
    (hd : ∀ r,rungEval (D r) (P r) (TowerColumn.pointK (K:=shdP_K) s.codeLog pos) = dv r)
    (hu : zkdxWantU s.role = true →
      rungEval (fun j : Fin s.width => uWord U j.val) UP (TowerColumn.pointK (K:=shdP_K) s.codeLog pos) = uv) :
    ZkSDXCol1.zkdxCol s uw tree salts pos D P U UP =
      ⟨colViewWords s dv uv,salts pos,towerBaseStoredPath s.codeLog tree pos⟩ := by
  unfold ZkSDXCol1.zkdxCol ZkSDXCol1.zkdxColWords colViewWords
  simp only [hd]
  cases he : zkdxWantU s.role
  · rfl
  · rw [hu he]

open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB)

/-- A's exact original row positions in the compact first-view union. -/
def colViewBlockAIndex (i : Fin gB.a.rows) : Fin firstRungV2.rows :=
  ⟨i.val,lt_of_lt_of_le i.isLt (by decide +kernel)⟩

/-- H follows ALL A rows in the same logical union. -/
def colViewBlockHIndex (i : Fin gB.h.rows) : Fin firstRungV2.rows :=
  ⟨gB.a.rows+i.val,by have hi := i.isLt; change 36+i.val < 76; change i.val < 40 at hi; omega⟩

/-- Paired native A/H columns from only retained union-row/U evaluations and original public metadata. -/
noncomputable def colViewBlockValues {q : ℕ} (treeA treeH : List (Array Dig)) (saltA saltH : ℕ → Dig)
    (pos : Fin q → ℕ) (rows : Fin firstRungV2.rows → Fin q → shdP_K) (mask : Fin q → shdP_K) : List OldCol :=
  List.ofFn fun t => ⟨pos t,
    ⟨colViewWords gB.a (fun i => rows (colViewBlockAIndex i) t) (mask t),saltA (pos t),towerBaseStoredPath gB.a.codeLog treeA (pos t)⟩,
    ⟨colViewWords gB.h (fun i => rows (colViewBlockHIndex i) t) (mask t),saltH (pos t),towerBaseStoredPath gB.h.codeLog treeH (pos t)⟩⟩

/-- Native A/H source readings reconstruct one CURRENT first view without exposing its private union matrix.
The lower matrix/read laws are derived by the installed consumer; H keeps the UNION15 mask words. -/
theorem colView_block_values {q : ℕ} (treeA treeH : List (Array Dig)) (saltA saltH : ℕ → Dig)
    (a h : SourceRows)
    (P : LaterPub shdP_K firstRungV2.rows firstRungV2.width q (2^firstRungV2.codeLog))
    (G : (Fin firstRungV2.rows → Fin firstRungV2.width → shdP_K) → ℕ → shdP_K × shdP_K × shdP_K)
    (D : Fin firstRungV2.rows → Fin firstRungV2.width → shdP_K)
    (c : LaterCoins shdP_K firstRungV2.rows firstRungV2.pads firstRungV2.foldRounds)
    (ha : a.data.length = gB.a.rows*gB.a.width) (hap : a.pads.length = gB.a.rows*gB.a.pads)
    (hd : towerRowsMatrix firstRungV2.rows firstRungV2.width (a.data++h.data) = D)
    (hp : towerRowsMatrix firstRungV2.rows firstRungV2.pads (a.pads++h.pads) = c.1)
    (hu : zkdxRead (n:=gB.uWords) (h.u.take gB.uWords) = c.2.1)
    (hup : zkdxRead (n:=gB.h.pads) (h.u.drop gB.uWords) = c.2.2)
    (hx : ∀ t : Fin q,P.X (P.s t) = TowerColumn.pointK (K:=shdP_K) firstRungV2.codeLog (P.s t).val) :
    (List.ofFn fun t => (⟨(P.s t).val,
      ZkSDXCol1.zkdxCol gB.a gB.a.maskWords treeA saltA (P.s t).val
        (towerRowsMatrix gB.a.rows gB.a.width a.data) (towerRowsMatrix gB.a.rows gB.a.pads a.pads)
        (zkdxRead (n:=gB.a.maskWords) (a.u.take gB.a.maskWords)) (zkdxRead (n:=gB.a.pads) (a.u.drop gB.a.maskWords)),
      ZkSDXCol1.zkdxCol gB.h gB.uWords treeH saltH (P.s t).val
        (towerRowsMatrix gB.h.rows gB.h.width h.data) (towerRowsMatrix gB.h.rows gB.h.pads h.pads)
        (zkdxRead (n:=gB.uWords) (h.u.take gB.uWords)) (zkdxRead (n:=gB.h.pads) (h.u.drop gB.uWords))⟩ : OldCol)) =
      colViewBlockValues treeA treeH saltA saltH (fun t => (P.s t).val)
        (laterView P G D c).2.2.1 (laterView P G D c).2.2.2 := by
  have hda (i : Fin gB.a.rows) : towerRowsMatrix gB.a.rows gB.a.width a.data i = D (colViewBlockAIndex i) :=
    (colView_matrix_left gB.a.rows gB.h.rows gB.a.width a.data h.data ha i).symm.trans
      (congrArg (fun f => f (Fin.castAdd gB.h.rows i)) hd)
  have hpa (i : Fin gB.a.rows) : towerRowsMatrix gB.a.rows gB.a.pads a.pads i = c.1 (colViewBlockAIndex i) :=
    (colView_matrix_left gB.a.rows gB.h.rows gB.a.pads a.pads h.pads hap i).symm.trans
      (congrArg (fun f => f (Fin.castAdd gB.h.rows i)) hp)
  have hdh (i : Fin gB.h.rows) : towerRowsMatrix gB.h.rows gB.h.width h.data i = D (colViewBlockHIndex i) :=
    (colView_matrix_right gB.a.rows gB.h.rows gB.a.width a.data h.data ha i).symm.trans
      (congrArg (fun f => f (Fin.natAdd gB.a.rows i)) hd)
  have hph (i : Fin gB.h.rows) : towerRowsMatrix gB.h.rows gB.h.pads h.pads i = c.1 (colViewBlockHIndex i) :=
    (colView_matrix_right gB.a.rows gB.h.rows gB.a.pads a.pads h.pads hap i).symm.trans
      (congrArg (fun f => f (Fin.natAdd gB.a.rows i)) hp)
  unfold colViewBlockValues
  apply congrArg List.ofFn
  funext t
  dsimp only
  have hxa : TowerColumn.pointK (K:=shdP_K) gB.a.codeLog (P.s t).val = P.X (P.s t) := (hx t).symm
  have hxh : TowerColumn.pointK (K:=shdP_K) gB.h.codeLog (P.s t).val = P.X (P.s t) := (hx t).symm
  have hea (i : Fin gB.a.rows) : rungEval (towerRowsMatrix gB.a.rows gB.a.width a.data i)
      (towerRowsMatrix gB.a.rows gB.a.pads a.pads i) (TowerColumn.pointK (K:=shdP_K) gB.a.codeLog (P.s t).val) =
      (laterView P G D c).2.2.1 (colViewBlockAIndex i) t := by
    rw [hda i,hpa i,hxa]
    rfl
  have heh (i : Fin gB.h.rows) : rungEval (towerRowsMatrix gB.h.rows gB.h.width h.data i)
      (towerRowsMatrix gB.h.rows gB.h.pads h.pads i) (TowerColumn.pointK (K:=shdP_K) gB.h.codeLog (P.s t).val) =
      (laterView P G D c).2.2.1 (colViewBlockHIndex i) t := by
    rw [hdh i,hph i,hxh]
    rfl
  have heu : rungEval (fun j : Fin gB.h.width => uWord (zkdxRead (n:=gB.uWords) (h.u.take gB.uWords)) j.val)
      (zkdxRead (n:=gB.h.pads) (h.u.drop gB.uWords)) (TowerColumn.pointK (K:=shdP_K) gB.h.codeLog (P.s t).val) =
      (laterView P G D c).2.2.2 t := by
    rw [hu,hup,hxh]
    rfl
  rw [colView_col gB.a gB.a.maskWords treeA saltA (P.s t).val _ _ _ _ _ ((laterView P G D c).2.2.2 t) hea
    (fun hbad => by change false = true at hbad; cases hbad)]
  rw [colView_col gB.h gB.uWords treeH saltH (P.s t).val _ _ _ _ _ ((laterView P G D c).2.2.2 t) heh (fun _ => heu)]

/-- Both original extension lanes determine the retained field value. -/
theorem colView_lanes_injective {x y : shdP_K} (h : zkdxLane true x = zkdxLane true y) : x = y := by
  unfold zkdxLane at h
  have h0 := (List.cons.inj h).1
  have h1 := (List.cons.inj (List.cons.inj h).2).1
  have he : ofK shdP_U shdP_hbij x = ofK shdP_U shdP_hbij y := congrArg₂ Fp2.mk h0 h1
  exact (toK_ofK shdP_U shdP_hbij x).symm.trans
    ((congrArg (fun a : Fp2 => a.toK shdP_U) he).trans (toK_ofK shdP_U shdP_hbij y))

/-- Small valid column geometry for the retained-value negative control. -/
def colViewControlShape : Shp := ⟨.w2,1,2,1,1,3⟩

/-- The actual retained-value getter, after changing only ONE opened data value. -/
noncomputable def colViewControl (bad : Bool) : List Opened :=
  colViewCols (q:=1) colViewControlShape [] (fun _ => zeroDig) (fun _ => 0)
    (fun _ _ => if bad then (1 : shdP_K) else 0) (fun _ => 0)

/-- Changing one opened value changes the SAME full column getter; salt, position and path stay fixed. -/
theorem colView_failure : colViewControl false ≠ colViewControl true := by
  intro h
  have hc := (List.cons.inj h).1
  have hw := congrArg Opened.col hc
  have he := congrArg Col.words hw
  change zkdxLane true (0 : shdP_K) ++ zkdxLane true 0 =
    zkdxLane true (1 : shdP_K) ++ zkdxLane true 0 at he
  have hl := congrArg (fun xs : List Fp => xs.take 2) he
  change zkdxLane true (0 : shdP_K) = zkdxLane true (1 : shdP_K) at hl
  exact zero_ne_one (colView_lanes_injective hl)

open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)

include ha in
/-- ACTUAL accepted joint source data/pads/U readings are EXACTLY the current first view's input and coins. -/
theorem colView_joint_fields (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    colViewSourceFields jJointSrcShp ZK60.J.sourceRung.foldShape.k e.stages.block.1.owner.sourceSeal.source.source
      (liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.1 (proofCoins B hdom hsh hx0 W v cs).2.1.1))
      (B1BasePad.padsVia B1Shear.basePad (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1) := by
  have hf := SolB1DFirstFold.firstFold_joint_source B hdom hsh hx0 hPins W v vd ha y cs e he
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hsp := congrArg (fun c : Committed => c.source.pads) hs
  have hsu := congrArg (fun c : Committed => c.source.u) hs
  dsimp only [towerArrayJoint] at hsp hsu
  have hp := SolB1DTowerSource.towerSource_joint_pads B hdom hsh hx0 W v (asAdm y) cs
  have hu := congrArg Prod.fst (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v (asAdm y) cs)
  dsimp only at hu
  have hr := colView_u_read (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1
  unfold colViewSourceFields
  refine ⟨hf.2.1,?_,?_,?_⟩
  · rw [hsp]
    exact hp
  · rw [hsu,hu]
    exact hr.1
  · rw [hsu,hu]
    exact hr.2

/-- Joint FIRST columns from ONLY the already-retained opened values and original public metadata. -/
noncomputable def colViewJointFirst (x1 : SolB1DViewProofs.proofRetainedL1 B hdom hsh hx0 W v)
    (tree : List (Array Dig)) (salts : ℕ → Dig) : List Opened :=
  colViewCols jJointSrcShp tree salts
    (fun t : Fin ZK60.J.sourceRung.checks => (((towSideAt B hdom hsh hx0).jdOf W v).first.s t).val)
    x1.2.1.2.2.2.1.2.2.1 x1.2.1.2.2.2.1.2.2.2

include ha in
/-- ENTIRE original joint FIRST opening list equals the CURRENT retained-value getter, including all salts/paths.
No source, column or opened-value law is supplied by a caller. -/
theorem colView_joint_first (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (st : RoundState) (odW2 : OracleData) :
    ((B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source st odW2).res
      (fun _ => zeroDig) (extend (vJ B W v))
      (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))).1 =
    colViewJointFirst B hdom hsh hx0 W v
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.sourceSalt := by
  rw [ZkSDXCol2.zkdx_joint_first_cols B hdom hsh hx0 W v vd y cs e he st odW2]
  have hf := colView_joint_fields B hdom hsh hx0 hPins W v vd ha y cs e he
  have hp := colView_source jJointSrcShp
    (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase))
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.sourceSalt
    (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P
    (AstParams.astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).G
    e.stages.block.1.owner.sourceSeal.source.source
    (liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
      (proofCoins B hdom hsh hx0 W v cs).2.1.2.1 (proofCoins B hdom hsh hx0 W v cs).2.1.1))
    (B1BasePad.padsVia B1Shear.basePad (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1)
    (colView_domain ZK60.J.sourceRung (by decide) ((towSideAt B hdom hsh hx0).jdOf W v).first
      ((towSideAt B hdom hsh hx0).jdOf W v).w) hf
  unfold colViewJointFirst
  rw [colView_joint_projection]
  exact hp

open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (blkSrcA blkSrcH)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)

/-- Native paired source arrays, original row sizes and U readings at the CURRENT compact first view. -/
noncomputable def colViewBlockFields (k : Fin ZK60.J.blocks) : Prop :=
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k
  let a := blkSrcA ms
  let h := blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
  let D := liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1)
  let c := B1BasePad.padsVia B1Shear.basePad ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1
  a.data.length = gB.a.rows*gB.a.width ∧ a.pads.length = gB.a.rows*gB.a.pads ∧
    towerRowsMatrix firstRungV2.rows firstRungV2.width (a.data++h.data) = D ∧
    towerRowsMatrix firstRungV2.rows firstRungV2.pads (a.pads++h.pads) = c.1 ∧
    zkdxRead (n:=gB.uWords) (h.u.take gB.uWords) = c.2.1 ∧
    zkdxRead (n:=gB.h.pads) (h.u.drop gB.uWords) = c.2.2

include ha in
/-- All native paired source/read laws are DERIVED at the actual sample and current retained builder/coins. -/
theorem colView_block_fields (k : Fin ZK60.J.blocks) : colViewBlockFields B hdom hsh hx0 hPins W v vd y cs k := by
  unfold colViewBlockFields
  intro ms a h D c
  have hinv := B1ShapeIndep.dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase (asAdm y) cs
  have hAf := SolB1DTowerArrays.towerArray_row_facts gB.a a gB.a.maskWords (hinv.blkSrcAOk k)
  have hpack := SolB1DTowerArrays.towerArray_block_packs hR hW hIn hOut cfg dBase (asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
  have hsrc : (⟨a.data++h.data,a.pads++h.pads,h.u⟩ : SourceRows) =
      towerArrayBlock hR hW hIn hOut cfg dBase (asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) :=
    (SolB1DBlockSource.blockSource_packed_rows ms _ hpack.1 hpack.2).trans
      (SolB1DBlockSource.blockSource_sample_rows hR hW hIn hOut cfg dBase (asAdm y) cs k _)
  have hd0 := congrArg (fun source : SourceRows => towerRowsMatrix firstRungV2.rows firstRungV2.width source.data) hsrc
  have hp0 := congrArg (fun source : SourceRows => towerRowsMatrix firstRungV2.rows firstRungV2.pads source.pads) hsrc
  have hd : towerRowsMatrix firstRungV2.rows firstRungV2.width
      (towerArrayBlock hR hW hIn hOut cfg dBase (asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)).data = D := by
    dsimp only [towerArrayBlock]
    exact SolB1DTowerSource.towerSource_block_matrix B hdom hsh hx0 hPins W v vd ha y cs k
  have hp : towerRowsMatrix firstRungV2.rows firstRungV2.pads
      (towerArrayBlock hR hW hIn hOut cfg dBase (asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)).pads = c.1 := by
    dsimp only [towerArrayBlock]
    exact SolB1DTowerSource.towerSource_block_pads B hdom hsh hx0 W v (asAdm y) cs k
  have hu0 := SolB1DBlockSource.blockSource_u ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
  have hu := congrArg Prod.fst (SolB1DTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v (asAdm y) cs k)
  dsimp only at hu
  have hr := colView_u_read ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1
  refine ⟨hAf.1.1,hAf.2.1,hd0.trans hd,hp0.trans hp,?_,?_⟩
  · rw [hu0,hu]
    exact hr.1
  · rw [hu0,hu]
    exact hr.2

/-- Every original paired first opening from only CURRENT retained values and original public metadata. -/
noncomputable def colViewBlockFirst (x1 : SolB1DViewProofs.proofRetainedL1 B hdom hsh hx0 W v)
    (k : Fin ZK60.J.blocks) (treeA treeH : List (Array Dig)) (saltA saltH : ℕ → Dig) : List OldCol :=
  colViewBlockValues treeA treeH saltA saltH
    (fun t : Fin firstRungV2.checks => (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val)
    ((x1.2.2 k).2.2.2.1.2.2.1) ((x1.2.2 k).2.2.2.1.2.2.2)

include ha in
/-- SAME native paired A/H columns at public current positions equal the retained first-value getter. -/
theorem colView_block_read (k : Fin ZK60.J.blocks) (treeA treeH : List (Array Dig)) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    (List.ofFn fun t : Fin firstRungV2.checks => (⟨(((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val,
      ZkSDXCol2.zkdxColA s k treeA (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val,
      ZkSDXCol2.zkdxColH s k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) treeH
        (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val⟩ : OldCol)) =
      colViewBlockFirst B hdom hsh hx0 W v
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
        k treeA treeH (s.middle k).aSalt (s.middle k).hSalt := by
  intro s
  have hf := colView_block_fields B hdom hsh hx0 hPins W v vd ha y cs k
  unfold colViewBlockFields at hf
  dsimp only at hf
  have hp := colView_block_values treeA treeH (s.middle k).aSalt (s.middle k).hSalt
    (blkSrcA (s.middle k)) (blkSrcH (s.middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))
    (AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P
    (AstParams.astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).G
    (liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
      ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1))
    (B1BasePad.padsVia B1Shear.basePad ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2
    (colView_domain firstRungV2 (by decide) ((towSideAt B hdom hsh hx0).bdOf W v k).first
      ((towSideAt B hdom hsh hx0).bdOf W v k).w)
  unfold colViewBlockFirst
  rw [colView_block_projection]
  exact hp

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkLen)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)

/-- ENTIRE paired first-opening list at the SAME original installed A/M/H prefix and its OWN oracles. -/
noncomputable def colViewBlockFirstCore (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed)
    (st : RoundState) (odW2 : OracleData) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res
    (fun _ => zeroDig) u base
  let hb := base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) u hb
  ((B1TowerBlk.blockTowerIdxDrawProg L hL gB ⟨blkSrcA (s.middle k),am.2.1⟩
    ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩ st odW2).res (fun _ => zeroDig) u
    (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))).1 =
      colViewBlockFirst B hdom hsh hx0 W v
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base+2)))
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k))) (hb+7+3)))
        (s.middle k).aSalt (s.middle k).hSalt

include ha in
/-- The ORIGINAL installed prefix is normalized at an ABSTRACT config, preserving its own metadata. -/
theorem colView_block_first_core (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed)
    (st : RoundState) (odW2 : OracleData) : colViewBlockFirstCore B hdom hsh hx0 hPins W v vd y cs k C before st odW2 := by
  unfold colViewBlockFirstCore
  intro s u base
  have hn := ZkSDXCol2.zkdx_block_first_cols_at (B:=B) (hdom:=hdom) (hsh:=hsh) (hx0:=hx0)
    (W:=W) (v:=v) (cs:=cs) (asAdm y) k C before base st odW2
  dsimp only at hn
  generalize ham : (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res
    (fun _ => zeroDig) u base = am at hn ⊢
  dsimp only at hn ⊢
  generalize hhh : (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) u (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hn ⊢
  have hb0 : hh.1 = ZkSD2BlkG.blkBgaU u k := (congrArg Prod.fst hhh).symm.trans
    (ZkSD2Stg.jBlkDrawHProg_res_bga hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) s k
      am.2.1.root am.2.2.getRoot am.1 (fun _ => zeroDig) u base)
  have hb := hb0.trans (SolB1DBlockSource.blockSource_bga u k)
  rw [hb] at hn ⊢
  exact hn.trans (colView_block_read B hdom hsh hx0 hPins W v vd ha y cs k
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base+2)))
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k)))
      (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))+7+3))))

/-- ENTIRE original paired first-opening list at the ACTUAL deployed config, before-state and source/oracles. -/
noncomputable def colViewBlockFirstAt (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (st : RoundState) (odW2 : OracleData) : Prop :=
  colViewBlockFirstCore B hdom hsh hx0 hPins W v vd y cs k (incCfg cfg vd) before st odW2

include ha in
/-- ALL26 actual paired first columns equal CURRENT retained values, with no caller reconstruction input. -/
theorem colView_block_first (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (st : RoundState) (odW2 : OracleData) : colViewBlockFirstAt B hdom hsh hx0 hPins W v vd y cs k before st odW2 :=
  colView_block_first_core B hdom hsh hx0 hPins W v vd ha y cs k (incCfg cfg vd) before st odW2

/-- The actual joint FIRST list, with only its accepted source state retained as a native input. -/
noncomputable def colViewJointFirstAt (e : Ends) (st : RoundState) (odW2 : OracleData) : Prop :=
  ((B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source st odW2).res
    (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))).1 =
    colViewJointFirst B hdom hsh hx0 W v
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.sourceSalt

/-- SAME original source/end/byte pins and ALL27 first native column lists reconstructed from CURRENT opened values. -/
noncomputable def colViewReady (e : Ends) : Prop :=
  SolB1DClaimsPin.claimsPinReady B hdom hsh hx0 hPins W v vd y cs e ∧
    (∀ (st : RoundState) (odW2 : OracleData),colViewJointFirstAt B hdom hsh hx0 hPins W v vd y cs e st odW2) ∧
    ∀ (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (st : RoundState) (odW2 : OracleData),
      colViewBlockFirstAt B hdom hsh hx0 hPins W v vd y cs k before st odW2

include ha in
/-- One ORIGINAL accepted execution realizes all27 first list reconstructions at its CURRENT retained views. -/
theorem colView_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ colViewReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hp⟩ := SolB1DClaimsPin.claimsPin_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e,he,hp,fun st od => colView_joint_first B hdom hsh hx0 hPins W v vd ha y cs e he st od,
    fun k before st od => colView_block_first B hdom hsh hx0 hPins W v vd ha y cs k before st od⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL deployed accepting vectors realize ALL27 FIRST native column lists from the existing CURRENT views.
The one-opened-value change control is INSIDE this component spec; final Dp remains separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        colViewReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    colViewControl false ≠ colViewControl true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,colView_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => colView_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The SAME full retained-value getter distinguishes the single changed opened data value. -/
theorem nonVacuity_discriminates : colViewControl false ≠ colViewControl true := colView_failure

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DColView
