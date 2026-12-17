/-
Original fixed-answer tower rounds at the retained fold messages and carried rows.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerSource
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1PackRes

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg

open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape
  (commitTowerTreeFixedProg_ptLen chIdxFixedProg_ptLen drawsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows SwitchCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldRoundsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold
  (towerFoldWords towerFold_shrink_words towerFoldMessages towerFoldMessages_tabRounds
   towerFold_step_message_at towerFold_prefix_rho towerFold_next_rho towerFold_uRound_congr
   towerFold_foldl_words towerFoldProofOfView towerFold_mask_total towerFoldMessage)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows
  (towerRowsShapes towerRows_geometry towerRowsTable towerRowsPadTable towerRowsMatrix
   towerRows_padded_native towerRows_pads_native)
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
open private stepCoefficients transmitted from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold

/-- Name the unchanged original round update so its fields can be normalized separately. -/
def towerProgNext (s : RoundState) (w : Fp2 × Fp2) (x : Fp2) (t : Tr) : RoundState :=
  ⟨s.point ++ [x],w.1.add (x.mul (((s.sum.sub (dbl w.1)).sub w.2).add (x.mul w.2))),t,
    shrink s.coeff x,shrink s.data x,shrink s.pads x⟩

/-- EXACT original value-driven loop equation, with the two points consumed at their original indices. -/
theorem towerProg_res_succ {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let w := transmitted (stepCoefficients k u eps s)
    let next := towerProgNext s w (challengeFp2Of (v (base + 1))) ⟨v (base + 1),s.tr.counter + 1,tk.key⟩
    let rest := (foldRoundsFixedProg L hL tk k u eps n next).res H v (base + 2)
    (foldRoundsFixedProg L hL tk k u eps (n + 1) s).res H v base = (w :: rest.1,rest.2) := by
  intro w next rest
  unfold foldRoundsFixedProg
  rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen L hL tk.key s.tr _ _ _)]
  dsimp only [trAbsorbKeyed,PProg.res]
  rw [PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _)]
  rw [B1PackRes.trChallengeFp2Keyed_res]
  rw [show base + 1 + 1 = base + 2 by omega]
  rw [PProg.res_andThen H v _ _ (2 * n) (base + 2) (foldRoundsFixedProg_ptLen L hL tk k u eps n _)]
  rfl

/-- Public challenge words at the actual two-points-per-round addresses, preserving their order. -/
def towerProgPoints (v : ℕ → Dig) (base n : ℕ) : List Fp2 :=
  List.ofFn fun i : Fin n => challengeFp2Of (v (base + 2 * i.val + 1))

theorem towerProgPoints_succ (v : ℕ → Dig) (base n : ℕ) :
    towerProgPoints v base (n + 1) = challengeFp2Of (v (base + 1)) :: towerProgPoints v (base + 2) n := by
  unfold towerProgPoints
  rw [List.ofFn_succ]
  apply congrArg₂ List.cons
  · simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  · apply congrArg List.ofFn
    funext j
    congr 2
    simp only [Fin.val_succ]
    omega

/-- Every returned native point is its original prefix followed by the public challenge words. -/
theorem towerProg_points {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (k : ℕ) (u : List Fp2) (eps : Fp2) (H : QB L → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (s : RoundState) (base : ℕ),
      ((foldRoundsFixedProg L hL tk k u eps n s).res H v base).2.point =
        s.point ++ towerProgPoints v base n
  | 0, s, base => by rw [foldRoundsFixedProg]; simp only [PProg.res,towerProgPoints,List.ofFn_zero,List.append_nil]
  | n + 1, s, base => by
    rw [towerProg_res_succ]
    dsimp only
    rw [towerProg_points hL tk k u eps H v n]
    rw [towerProgPoints_succ]
    exact List.append_assoc _ _ _

/-- All three carried native arrays fold at the SAME original public challenges. -/
theorem towerProg_arrays {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (k : ℕ) (u : List Fp2) (eps : Fp2) (H : QB L → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (s : RoundState) (base : ℕ),
      let out := ((foldRoundsFixedProg L hL tk k u eps n s).res H v base).2
      out.coeff = (towerProgPoints v base n).foldl shrink s.coeff ∧
      out.data = (towerProgPoints v base n).foldl shrink s.data ∧
      out.pads = (towerProgPoints v base n).foldl shrink s.pads
  | 0, s, base => by simp only [foldRoundsFixedProg,PProg.res,towerProgPoints,List.ofFn_zero,List.foldl_nil]; exact ⟨trivial,trivial,trivial⟩
  | n + 1, s, base => by
    rw [towerProg_res_succ]
    dsimp only
    rw [towerProgPoints_succ]
    simp only [List.foldl_cons]
    exact towerProg_arrays hL tk k u eps H v n _ (base + 2)

/-- Full original round messages at any field representation of the SAME returned native point.
The point-prefix relation is derived from the actual .res loop. -/
theorem towerProg_messages {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) {n : ℕ}
    (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (hp : 2 ^ k < 2 ^ 64) (rho : ℕ → shdP_K) :
    ∀ (d : ℕ) (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (st : RoundState)
      (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ),
      st.coeff = towerFoldWords d C → st.data = towerFoldWords d V →
      (∀ j < ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d st).res H v base).2.point.length,
        (((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d st).res H v base).2.point.getD j Fp2.zero).toK shdP_U = rho j) →
      ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d st).res H v base).1 =
        towerFoldMessages k U (eps.toK shdP_U) rho d C V st.point.length := by
  intro d
  induction d with
  | zero =>
    intro C V eps st H v base hc hd hr
    rfl
  | succ d ih =>
    intro C V eps st H v base hc hd hr
    let x := challengeFp2Of (v (base + 1))
    let w := transmitted (stepCoefficients k (idealExtWords U) eps st)
    let next := towerProgNext st w x ⟨v (base + 1),st.tr.counter + 1,tk.key⟩
    have he := towerProg_res_succ hL tk k (idealExtWords U) eps d st H v base
    change (foldRoundsFixedProg L hL tk k (idealExtWords U) eps (d + 1) st).res H v base =
      (w :: ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d next).res H v (base + 2)).1,
        ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d next).res H v (base + 2)).2) at he
    have hpt := towerProg_points hL tk k (idealExtWords U) eps H v (d + 1) st base
    have hprefix := towerFold_prefix_rho st.point (towerProgPoints v base (d + 1)) rho (by
      rw [← hpt]
      exact hr)
    have hw := towerFold_step_message_at k U C V eps st hc hd hp
    rw [towerFold_uRound_congr k U _ rho st.point.length hprefix] at hw
    change w = _ at hw
    have hnC : next.coeff = towerFoldWords d (ZK60.B6b.shrinkT (x.toK shdP_U) C) := by
      change shrink st.coeff x = _
      rw [hc,towerFold_shrink_words]
    have hnV : next.data = towerFoldWords d (ZK60.B6b.shrinkT (x.toK shdP_U) V) := by
      change shrink st.data x = _
      rw [hd,towerFold_shrink_words]
    have hrem : ∀ j < ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d next).res H v (base + 2)).2.point.length,
        (((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d next).res H v (base + 2)).2.point.getD j Fp2.zero).toK shdP_U = rho j := by
      rw [he] at hr
      exact hr
    have hrest := ih _ _ eps next H v (base + 2) hnC hnV hrem
    have hrempt := towerProg_points hL tk k (idealExtWords U) eps H v d next (base + 2)
    have hx : x.toK shdP_U = rho st.point.length := by
      apply towerFold_next_rho st.point (towerProgPoints v (base + 2) d) x rho
      change ∀ j < (next.point ++ towerProgPoints v (base + 2) d).length,
        ((next.point ++ towerProgPoints v (base + 2) d).getD j Fp2.zero).toK shdP_U = rho j
      rw [← hrempt]
      exact hrem
    have hlen : next.point.length = st.point.length + 1 := by
      change (st.point ++ [x]).length = _
      rw [List.length_append,List.length_singleton]
    rw [hlen,hx] at hrest
    rw [he]
    change w :: _ = _
    rw [towerFoldMessages,hw,hrest]

/-- No point-equality premise remains: the actual returned point determines the retained round view. -/
theorem towerProg_messages_native {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) {n d : ℕ}
    (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (hp : 2 ^ k < 2 ^ 64)
    (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (pt : List Fp2) (sum : Fp2) (tr : Tr) (pads : List Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk k (idealExtWords U) eps d
      ⟨pt,sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩).res H v base
    out.1 = towerFoldMessages k U (eps.toK shdP_U)
      (fun j => (out.2.point.getD j Fp2.zero).toK shdP_U) d C V pt.length := by
  intro out
  exact towerProg_messages hL tk k U hp _ d C V eps _ H v base rfl rfl (fun _ _ => rfl)

/-- Exact public word lookup, including the final challenge of the original loop. -/
theorem towerProgPoints_getD (v : ℕ → Dig) (base n j : ℕ) (hj : j < n) :
    (towerProgPoints v base n).getD j Fp2.zero = challengeFp2Of (v (base + 2 * j + 1)) := by
  unfold towerProgPoints
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj)]
  simp only [Option.getD_some,List.getElem_ofFn]

/-- At an empty initial point, the SAME original output has exactly the public answer-read challenges. -/
theorem towerProg_public_rho {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (k : ℕ) (u : List Fp2) (eps : Fp2) (d : ℕ) (s : RoundState) (hs : s.point = [])
    (H : QB L → Dig) (v : ℕ → Dig) (base j : ℕ) (hj : j < d) :
    (((foldRoundsFixedProg L hL tk k u eps d s).res H v base).2.point.getD j Fp2.zero).toK shdP_U =
      (challengeFp2Of (v (base + 2 * j + 1))).toK shdP_U := by
  rw [towerProg_points hL tk k u eps H v d s base,hs,List.nil_append,towerProgPoints_getD v base d j hj]

/-- Total public draw reader already used by the deployed rung parameters. -/
noncomputable def towerProgRho (v : ℕ → Dig) (base : ℕ) : ℕ → shdP_K :=
  fun j => (challengeFp2Of (v (base + 2 * j + 1))).toK shdP_U

/-- The SAME original full message list is the existing retained tabRounds/uRound view
at the public draw reader, without a caller point or word equality. -/
theorem towerProg_messages_public {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) {n d : ℕ}
    (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (hp : 2 ^ k < 2 ^ 64)
    (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (sum : Fp2) (tr : Tr) (pads : List Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d
      ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩).res H v base).1 =
      List.ofFn (fun i : Fin d => towerFoldMessage (eps.toK shdP_U)
        (ZK60.B6b.tabRounds d C V (towerProgRho v base) i.val)
        (ZK60.B6b.uRound k (towerProgRho v base) U i.val)) := by
  let st : RoundState := ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩
  have hl : ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d st).res H v base).2.point.length = d := by
    rw [towerProg_points hL tk k (idealExtWords U) eps H v d st base]
    simp only [st,List.nil_append,towerProgPoints,List.length_ofFn]
  have hm := towerProg_messages hL tk k U hp (towerProgRho v base) d C V eps st H v base rfl rfl (by
    intro j hj
    exact towerProg_public_rho hL tk k (idealExtWords U) eps d st rfl H v base j (by rwa [hl] at hj))
  change _ = towerFoldMessages k U (eps.toK shdP_U) (towerProgRho v base) d C V 0 at hm
  rw [hm,towerFoldMessages_tabRounds]
  simp only [Nat.zero_add]

/-- COMPLETE original FoldP, including its original maskCubeSum scalar, from ONLY the retained view. -/
theorem towerProg_packet_public {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) {n d : ℕ}
    (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (hp : 2 ^ k < 2 ^ 64)
    (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (sum : Fp2) (tr : Tr) (pads : List Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (⟨maskCubeSum k (idealExtWords U),
      ((foldRoundsFixedProg L hL tk k (idealExtWords U) eps d
        ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩).res H v base).1⟩ : FoldP) =
      towerFoldProofOfView (ZK60.B6b.uTotal k U,fun i : Fin d =>
        let g := ZK60.B6b.tabRounds d C V (towerProgRho v base) i.val
        let m := ZK60.B6b.uRound k (towerProgRho v base) U i.val
        (eps.toK shdP_U * g.1 + m.1,eps.toK shdP_U * g.2.2 + m.2.2)) := by
  rw [towerFold_mask_total k U hp,towerProg_messages_public hL tk k U hp]
  rfl

/-- Folding a table consults only the draws inside that table's own variable count. -/
theorem towerProg_tabFold_congr {n : ℕ} : ∀ (d : ℕ) (T : ZK60.B6b.BitTab shdP_K d n)
    (rho rho' : ℕ → shdP_K), (∀ j < d, rho j = rho' j) →
    ZK60.B6b.tabFold d T rho = ZK60.B6b.tabFold d T rho'
  | 0, T, rho, rho', _ => rfl
  | d + 1, T, rho, rho', he => by
    rw [ZK60.B6b.tabFold,ZK60.B6b.tabFold,he 0 (by omega)]
    apply towerProg_tabFold_congr
    intro j hj
    exact he (j + 1) (by omega)

/-- All three SAME original final arrays are the existing tabFold rows at the public reader. -/
theorem towerProg_carry_public {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) {n Q d : ℕ}
    (k : ℕ) (u : List Fp2) (eps : Fp2)
    (C V : ZK60.B6b.BitTab shdP_K d n) (P : ZK60.B6b.BitTab shdP_K d Q)
    (sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk k u eps d
      ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,towerFoldWords d P⟩).res H v base
    out.2.coeff = idealExtWords (ZK60.B6b.tabFold d C (towerProgRho v base)) ∧
    out.2.data = idealExtWords (ZK60.B6b.tabFold d V (towerProgRho v base)) ∧
    out.2.pads = idealExtWords (ZK60.B6b.tabFold d P (towerProgRho v base)) := by
  intro out
  have ha := towerProg_arrays hL tk k u eps H v d
    ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,towerFoldWords d P⟩ base
  have hl : (towerProgPoints v base d).length = d := List.length_ofFn
  have hR : ∀ T : ZK60.B6b.BitTab shdP_K d n,
      (towerProgPoints v base d).foldl shrink (towerFoldWords d T) =
        idealExtWords (ZK60.B6b.tabFold d T (towerProgRho v base)) := by
    intro T
    rw [towerFold_foldl_words d T _ hl]
    apply congrArg idealExtWords
    apply towerProg_tabFold_congr
    intro j hj
    rw [towerProgPoints_getD v base d j hj]
    rfl
  have hP : (towerProgPoints v base d).foldl shrink (towerFoldWords d P) =
      idealExtWords (ZK60.B6b.tabFold d P (towerProgRho v base)) := by
    rw [towerFold_foldl_words d P _ hl]
    apply congrArg idealExtWords
    apply towerProg_tabFold_congr
    intro j hj
    rw [towerProgPoints_getD v base d j hj]
    rfl
  exact ⟨ha.1.trans (hR C),ha.2.1.trans (hR V),ha.2.2.trans hP⟩

/-- The existing deployed rung reader uses precisely these public epsilon and rho addresses. -/
theorem towerProg_rung_reader (a : ZK60.B6b.Rung) (v : ℕ → Dig) (pe pf pi pd : ℕ) :
    (ZkSDRead.rungAt a v pe pf pi pd).eps = (challengeFp2Of (v pe)).toK shdP_U ∧
    (ZkSDRead.rungAt a v pe pf pi pd).rho = towerProgRho v pf := ⟨rfl,rfl⟩

/-- The actual joint FIRST reader is the public loop reader at jointFirstFold. -/
theorem towerProg_joint_reader (v : ℕ → Dig) (b : ℕ) (ts : List (List TermJ)) :
    (ZkSDRead.jointDrawsAt v b ts).first.rho = towerProgRho v (ZkSDRead.jointFirstFold b) := rfl

/-- All block FIRST readers use their actual blkFirstFold addresses. -/
theorem towerProg_block_reader (k : Fin ZK60.J.blocks) (v : ℕ → Dig) (b : ℕ)
    (a h : List (List TermJ)) :
    (ZkSDRead.blkDrawsAt k v b a h).first.rho = towerProgRho v (ZkSDRead.blkFirstFold b) := rfl

/-- The existing later-rung reader uses the same loop after its five absorbs and epsilon draw. -/
theorem towerProg_later_reader (a : ZK60.B6b.Rung) (s : Shp) (tid : FullSaltedCoinsCountBridge.JTreeId)
    (v : ℕ → Dig) (b : ℕ) :
    (ZkSDRead.laterAt a s tid v b).rho = towerProgRho v (b + 6) := rfl

/-- Widths of ALL SIX original installed source/W2/W3 fold shapes are positive. -/
theorem towerProg_widths (s : Shp) (hs : s ∈ towerRowsShapes) : 0 < s.width ∧ 0 < s.pads := by
  simp only [towerRowsShapes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The ORIGINAL fixed-answer folded packet on raw installed arrays, at all six geometries.
Only native array size/canonicity facts are inputs; padding and geometry are internally derived. -/
theorem towerProg_packet_installed {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (s : Shp) (hs : s ∈ towerRowsShapes) (coeff data pads : List Fp2)
    (hc : coeff.length = s.rows * s.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : data.length = s.rows * s.width ∧ ∀ x ∈ data, x.Canon)
    (U : Fin (2 * s.rowVars + 1) → shdP_K) (eps sum : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (⟨maskCubeSum s.rowVars (idealExtWords U),
      ((foldRoundsFixedProg L hL tk s.rowVars (idealExtWords U) eps s.rowVars
        ⟨[],sum,tr,padded s coeff,padded s data,
          pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base).1⟩ : FoldP) =
      towerFoldProofOfView (ZK60.B6b.uTotal s.rowVars U,fun i : Fin s.rowVars =>
        let g := ZK60.B6b.tabRounds s.rowVars (towerRowsTable s coeff) (towerRowsTable s data) (towerProgRho v base) i.val
        let m := ZK60.B6b.uRound s.rowVars (towerProgRho v base) U i.val
        (eps.toK shdP_U * g.1 + m.1,eps.toK shdP_U * g.2.2 + m.2.2)) := by
  obtain ⟨hr,hpow⟩ := towerRows_geometry s hs
  have hc0 := towerRows_padded_native s coeff (towerProg_widths s hs).1 hr hc.1 hc.2
  have hd0 := towerRows_padded_native s data (towerProg_widths s hs).1 hr hd.1 hd.2
  change padded s coeff = towerFoldWords s.rowVars (towerRowsTable s coeff) at hc0
  change padded s data = towerFoldWords s.rowVars (towerRowsTable s data) at hd0
  rw [hc0,hd0]
  exact towerProg_packet_public hL tk s.rowVars U hpow _ _ eps sum tr _ H v base

/-- SAME original fixed-answer final arrays at the actual rowEqWeight/rowFold carry interface. -/
theorem towerProg_carry_installed {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (s : Shp) (hs : s ∈ towerRowsShapes) (coeff data pads u : List Fp2)
    (hc : coeff.length = s.rows * s.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : data.length = s.rows * s.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = s.rows * s.pads ∧ ∀ x ∈ pads, x.Canon)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk s.rowVars u eps s.rowVars
      ⟨[],sum,tr,padded s coeff,padded s data,
        pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base
    let w := fun i : Fin s.rows => ZK60.B6b.rowEqWeight s.rowVars (towerProgRho v base)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.rowBits s.rowVars i.val)
    out.2.coeff = idealExtWords (ZK60.B6b.rowFold w (towerRowsMatrix s.rows s.width coeff)) ∧
    out.2.data = idealExtWords (ZK60.B6b.rowFold w (towerRowsMatrix s.rows s.width data)) ∧
    out.2.pads = idealExtWords (ZK60.B6b.rowFold w (towerRowsMatrix s.rows s.pads pads)) := by
  intro out w
  obtain ⟨hr,_⟩ := towerRows_geometry s hs
  have hc0 := towerRows_padded_native s coeff (towerProg_widths s hs).1 hr hc.1 hc.2
  have hd0 := towerRows_padded_native s data (towerProg_widths s hs).1 hr hd.1 hd.2
  have hp0 := towerRows_pads_native s pads (towerProg_widths s hs).2 hr hp.1 hp.2
  change padded s coeff = towerFoldWords s.rowVars (towerRowsTable s coeff) at hc0
  change padded s data = towerFoldWords s.rowVars (towerRowsTable s data) at hd0
  have ha := towerProg_carry_public hL tk s.rowVars u eps
    (towerRowsTable s coeff) (towerRowsTable s data) (towerRowsPadTable s pads) sum tr H v base
  dsimp only [towerRowsTable,towerRowsPadTable] at ha
  rw [SolB1DTowerFold.towerFold_embedded_row,SolB1DTowerFold.towerFold_embedded_row,
    SolB1DTowerFold.towerFold_embedded_row] at ha
  dsimp only [out]
  rw [hc0,hd0,hp0]
  exact ha

section OriginalStages

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The actual joint fold/W2 stage returns the SAME loop result; the tree commit leaves it intact. -/
theorem towerProg_joint_fold {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff u : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid g source coeff u target sum eps tr coins).res H v base).1 =
      (foldRoundsFixedProg L hL .jointOpen g.src.rowVars u eps g.src.rowVars
        ⟨[],sum.add (eps.mul target),tr,padded g.src coeff,padded g.src source.source.data,
          source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩).res H v base := by
  unfold B1TowerJnt.jointTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars) base (foldRoundsFixedProg_ptLen L hL .jointOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * g.src.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- The actual block fold/W2 stage returns the SAME original A/H-union loop result. -/
theorem towerProg_block_fold {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : FirstGeo) (s : Shp) (source : SourceRows) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid g s source coeff target sum eps tr coins).res H v base).1 =
      (foldRoundsFixedProg L hL .blkOpen s.rowVars (source.u.take g.uWords) eps s.rowVars
        ⟨[],sum.add (eps.mul target),tr,padded s coeff,padded s source.data,
          source.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base := by
  unfold B1TowerBlk.blockTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * s.rowVars) base (foldRoundsFixedProg_ptLen L hL .blkOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * s.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- The actual later-rung program keeps its ORIGINAL complete FoldP through the tree,
column, batching and later-weight phases; all fixed-point offsets are original. -/
theorem towerProg_later_fold {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let u := data.source.u.take T.src.maskWords
    let sum := maskCubeSum T.src.rowVars u
    let t0 := (B1TowerOps.trAbsOpsFixedProg L hL tk batch.tr
      (B1TowerSuffix.laterT0Ops T data.oracle.root batch.target sum)
      (B1TowerSuffix.laterT0Ops_lab64 T data.oracle.root batch.target sum)).res H v base
    let rEps := (trChallengeFp2Keyed L (by omega) tk.key t0).res H v (base + 5)
    let rFold := (foldRoundsFixedProg L hL tk T.src.rowVars u rEps.1 T.src.rowVars
      ⟨[],sum.add (rEps.1.mul batch.target),rEps.2,padded T.src batch.weights,padded T.src data.source.data,
        data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res H v (base + 6)
    ((B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).1.fold =
      ⟨sum,rFold.1⟩ := by
  intro u sum t0 rEps rFold
  unfold B1TowerSuffix.laterRungFixedProg
  rw [PProg.res_andThen H v _ _ 5 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + 5) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _)]
  rw [show base + 5 + 1 = base + 6 by omega]
  rw [PProg.res_andThen H v _ _ (2 * T.src.rowVars) (base + 6) (foldRoundsFixedProg_ptLen L hL tk _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) _ (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 _ (trAbsorbKeyed_ptLen L hL tk.key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ ((T.src.checks + 3) / 4) _ (chIdxFixedProg_ptLen L (by omega) tk _ _ _)]
  rw [PProg.res_andThen H v _ _ (1 + 2 * T.src.checks) _
    (trAbsOpsFixedProg_pad_ptLen hL tk (1 + 2 * T.src.checks) _ _ _)]
  rw [PProg.res_andThen H v _ _ (2 + 2 * T.src.checks) _ (drawsFixedProg_ptLen L hL tk _ _ _ _ _ _)]
  rfl

end OriginalStages

/-- Small ORIGINAL fixed-answer loop with genuinely nonzero source data; both mixing cases are exercised. -/
def towerProgFixtureState : RoundState :=
  ⟨[],Fp2.zero,⟨zeroDig,0,none⟩,[Fp2.one,Fp2.one],[Fp2.one,Fp2.one],[Fp2.zero,Fp2.zero]⟩

def towerProgFixture (zeroMix : Bool) (v : ℕ → Dig) : List (Fp2 × Fp2) × RoundState :=
  (foldRoundsFixedProg (2 ^ 20) le_rfl .jointOpen 1 [Fp2.zero,Fp2.zero,Fp2.zero]
    (if zeroMix then Fp2.zero else Fp2.one) 1 towerProgFixtureState).res (fun _ => zeroDig) v 0

/-- The actual .res emits the native constant/quadratic words and consumes its challenge at index1. -/
theorem towerProg_fixture_result (zeroMix : Bool) (v : ℕ → Dig) :
    (towerProgFixture zeroMix v).1 = [(if zeroMix then Fp2.zero else Fp2.one,Fp2.zero)] ∧
    (towerProgFixture zeroMix v).2.point = [challengeFp2Of (v 1)] := by
  unfold towerProgFixture
  rw [towerProg_res_succ]
  change [transmitted (stepCoefficients 1 [Fp2.zero,Fp2.zero,Fp2.zero]
      (if zeroMix then Fp2.zero else Fp2.one) towerProgFixtureState)] = _ ∧ _
  constructor
  · cases zeroMix <;> decide +kernel
  · rfl

/-- Component non-vacuity uses the ACTUAL fixed-answer loop and a decoded public challenge1. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ :=
    (towerProgFixture false (fun _ => SolB1DFixedDraws.fixtureOne)).1 = [(Fp2.one,Fp2.zero)] ∧
    (towerProgFixture false (fun _ => SolB1DFixedDraws.fixtureOne)).2.point = [Fp2.one] ∧
    (towerProgFixture true (fun _ => SolB1DFixedDraws.fixtureOne)).1 = [(Fp2.zero,Fp2.zero)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(),trivial,?_,?_,?_⟩
  · exact (towerProg_fixture_result false _).1
  · rw [(towerProg_fixture_result false _).2,SolB1DFixedDraws.fixture_one_decode]
  · exact (towerProg_fixture_result true _).1

/-- A wrong retained message in the zero-mixing branch is rejected by the SAME original loop. -/
theorem nonVacuity_discriminates :
    (towerProgFixture true (fun _ => SolB1DFixedDraws.fixtureOne)).1 ≠ [(Fp2.one,Fp2.zero)] := by
  rw [(towerProg_fixture_result true _).1]
  decide +kernel

/-- Changing ONLY the public challenge answer changes the original returned native point. -/
theorem nonVacuity_address_discriminates :
    (towerProgFixture false (fun i => if i = 1 then SolB1DFixedDraws.fixtureU else SolB1DFixedDraws.fixtureOne)).2.point ≠
      (towerProgFixture false (fun _ => SolB1DFixedDraws.fixtureOne)).2.point := by
  rw [(towerProg_fixture_result false _).2,(towerProg_fixture_result false _).2]
  simp only [ite_true,SolB1DFixedDraws.fixture_u_decode,SolB1DFixedDraws.fixture_one_decode]
  decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg
