/-
Later tower rungs at fixed answers: the ORIGINAL later-rung program's emitted FoldP packet,
and its outgoing batch weights in closed form, for any committed input at an installed fold
shape whose oracle opens at every drawn index.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXSites

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows SwitchCoins OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldRoundsFixedProg drawsFixedProg chIdxFixedProg decodeChIdx
  commitTowerTreeFixedProg combineBatDraws)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape
  (commitTowerTreeFixedProg_ptLen chIdxFixedProg_ptLen drawsFixedProg_ptLen decodeChIdx_lt physicalRows_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen laterRungFixedProg decodeChIdx_length)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsShapes towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgRho towerProgPoints)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldModel firstFold_packet)
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

section Rung

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-! ## 1. The emitted FoldP packet of one ORIGINAL later rung -/

/-- One ORIGINAL later rung at ANY committed input, batch, coins and tree id: its FoldP packet is
the parameter library's bit-table packet of the batch weight matrix `C`, the input data matrix
`D`, the public epsilon at `base + 5`, the fold challenges from `base + 6` and the input's U. -/
theorem zkdxPkt_fold {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (s next : Shp) (hs : s ∈ towerRowsShapes) (tid : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins)
    (hc : batch.weights.length = s.rows * s.width ∧ ∀ x ∈ batch.weights, x.Canon)
    (hd : data.source.data.length = s.rows * s.width ∧ ∀ x ∈ data.source.data, x.Canon)
    (C D : Fin s.rows → Fin s.width → shdP_K)
    (hC : towerRowsMatrix s.rows s.width batch.weights = C)
    (hD : towerRowsMatrix s.rows s.width data.source.data = D)
    (U : Fin (2 * s.rowVars + 1) → shdP_K)
    (hu : data.source.u.take s.maskWords = idealExtWords U)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog ⟨s,next⟩ tid data batch coins).res H v base).1.fold =
      firstFoldModel C D ((challengeFp2Of (v (base + 5))).toK shdP_U) (towerProgRho v (base + 6)) U := by
  have h := SolB1DTowerProg.towerProg_later_fold hL cs tk nttLog ⟨s,next⟩ tid data batch coins H v base
  dsimp only at h
  rw [h, hu, B1PackRes.trChallengeFp2Keyed_res]
  exact firstFold_packet hL tk s hs batch.weights data.source.data data.source.pads hc hd C D hC hD U _ _ _
    H v (base + 6)

/-! ## 2. The `draws` block at fixed answers -/

/-- The pair list of the original batching combiner keeps every position, in order, with the two
draws of its slot. -/
theorem zkdxPkt_go : ∀ (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)),
    2 * gens.length ≤ ws.length →
    (combineBatDraws.go gens ws tg ps).2 =
      ps ++ (List.range gens.length).map (fun i =>
        ((gens.getD i (0, Fp2.zero, Fp2.zero)).1, ws.getD (2 * i) Fp2.zero, ws.getD (2 * i + 1) Fp2.zero))
  | [], ws, tg, ps, _ => by
    simp only [combineBatDraws.go, List.length_nil, List.range_zero, List.map_nil, List.append_nil]
  | g :: gs, a :: u :: rest, tg, ps, h => by
    simp only [List.length_cons] at h
    simp only [combineBatDraws.go]
    rw [zkdxPkt_go gs rest _ _ (by omega)]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc]
    congr 1
  | _ :: _, [], _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [_], _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega

theorem zkdxPkt_cbd_fst (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) :
    (combineBatDraws target gens ws).1 = ws.headD Fp2.zero := rfl

theorem zkdxPkt_cbd_ps (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) :
    (combineBatDraws target gens ws).2.2 =
      (combineBatDraws.go gens ws.tail (target.mul (ws.headD Fp2.zero)) []).2 := rfl

/-- The original `draws` block at fixed answers: its scalar is the word at `b + 1`, its pairs keep
every generator position with the words at `b + 2 + 2 i` and `b + 3 + 2 i`. -/
theorem zkdxPkt_draws {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag) (n : ℕ) (t : Tr) (label : List UInt8)
    (hlab : label.length ≤ 64) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (hlen : gens.length = n)
    (H : QB L → Dig) (v : ℕ → Dig) (b : ℕ) :
    ((drawsFixedProg L hL tk n t label hlab target gens).res H v b).1 = challengeFp2Of (v (b + 1)) ∧
    ((drawsFixedProg L hL tk n t label hlab target gens).res H v b).2.2.1 =
      List.ofFn (fun i : Fin n => ((gens.getD i.val (0, Fp2.zero, Fp2.zero)).1,
        challengeFp2Of (v (b + 2 + 2 * i.val)), challengeFp2Of (v (b + 3 + 2 * i.val)))) := by
  have hr : (drawsFixedProg L hL tk n t label hlab target gens).res H v b =
      let ws := (List.range (1 + 2 * n)).map (fun k => challengeFp2Of (v (b + 1 + k)))
      ((combineBatDraws target gens ws).1, (combineBatDraws target gens ws).2.1,
        (combineBatDraws target gens ws).2.2,
        ((drawsFixedProg L hL tk n t label hlab target gens).res H v b).2.2.2) := by
    unfold drawsFixedProg
    rw [PProg.res_andThen H v _ _ 1 b (trAbsorbKeyed_ptLen L hL tk.key t label hlab _)]
    rw [PProg.res_andThen H v _ _ (1 + 2 * n) (b + 1)
      (trChallengeFp2VecKeyed_ptLen L (by omega) tk.key (1 + 2 * n) _)]
    rw [B1PackRes.trChallengeFp2VecKeyed_res L (by omega) tk.key H v (1 + 2 * n) _ (b + 1)]
    rfl
  rw [hr]
  dsimp only
  rw [zkdxPkt_cbd_fst, zkdxPkt_cbd_ps]
  subst hlen
  rw [show 1 + 2 * gens.length = 2 * gens.length + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.tail_cons, List.headD_cons, List.map_map]
  have hw : 2 * gens.length ≤
      ((List.range (2 * gens.length)).map ((fun k => challengeFp2Of (v (b + 1 + k))) ∘ Nat.succ)).length := by
    rw [List.length_map, List.length_range]
  rw [zkdxPkt_go gens _ _ [] hw, List.nil_append]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_ofFn]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    rw [List.length_map, List.length_range] at h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_range (by omega), List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, Function.comp_apply, Prod.mk.injEq, true_and]
    constructor
    · congr 2
      omega
    · congr 2
      omega

/-! ## 3. Openings at a fixed-answer commitment, and the generator list -/

theorem zkdxPkt_pairsOf_length : ∀ l : List Fp, (pairsOf l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairsOf]
  | _ :: _ :: r => by
    rw [pairsOf, List.length_cons, zkdxPkt_pairsOf_length r]
    simp only [List.length_cons]
    omega

/-- Every position of an original fixed-answer commitment of depth `codeLog` opens, with one
word per physical row. -/
theorem zkdxPkt_open {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId)
    (s : Shp) (hdep : jTreeDepth tid = s.codeLog) (src : SourceRows) (salts : ℕ → Dig)
    (H : QB L → Dig) (v : ℕ → Dig) (b p : ℕ) (hp : p < 2 ^ s.codeLog) :
    ∃ c : Col, ProverCommit.opening
        ((commitTowerTreeFixedProg L hL cs tid s s.maskWords src salts).res H v b) p = some c ∧
      c.words.length = s.lanes := by
  have h := B1PackRes.commitTowerTreeFixedProg_res L hL cs tid s s.maskWords src salts H v b
  dsimp only at h
  rw [h, hdep]
  obtain ⟨path, -, ho⟩ := B1PackRes.proverCommit_opening_levelsOfV s _ _ salts v b p hp
  exact ⟨_, ho, by rw [List.length_map, List.length_map, physicalRows_length]⟩

theorem zkdxPkt_openAt (data : Committed) (rows : ℕ) :
    ∀ idx : List ℕ, (∀ p ∈ idx, ∃ c : Col, ProverCommit.opening data.oracle p = some c ∧
        rows < (pairsOf c.words).length) →
      ∃ cols : List Opened, openAt data idx = some cols ∧ cols.map Opened.pos = idx ∧
        ∀ x ∈ cols, rows < (pairsOf x.col.words).length
  | [], _ => ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | p :: ps, h => by
    obtain ⟨c, hc, hr⟩ := h p List.mem_cons_self
    obtain ⟨cols, ho, hm, hall⟩ := zkdxPkt_openAt data rows ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p, c⟩ :: cols, ?_, ?_, ?_⟩
    · unfold openAt at ho ⊢
      rw [List.mapM_cons, hc, ho]
      rfl
    · rw [List.map_cons, hm]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact hall x hx

theorem zkdxPkt_gens_map (rowW : List Fp2) (rows : ℕ) :
    ∀ cols : List Opened, (∀ x ∈ cols, rows < (pairsOf x.col.words).length) →
      ∃ gs : List (ℕ × Fp2 × Fp2),
        ((List.zip (cols.map Opened.pos) cols).mapM fun x =>
          (genTarget rowW rows x.2.col).map fun fu => (x.1, fu.1, fu.2)) = some gs ∧
        gs.map Prod.fst = cols.map Opened.pos
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, h => by
    obtain ⟨gs, hg, hm⟩ := zkdxPkt_gens_map rowW rows xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨fu, hfu⟩ : ∃ fu, genTarget rowW rows x.col = some fu := by
      unfold genTarget
      simp only [h x List.mem_cons_self, ite_true, Option.some.injEq, exists_eq']
    refine ⟨(x.pos, fu.1, fu.2) :: gs, ?_, ?_⟩
    · rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, hfu, hg]
      rfl
    · rw [List.map_cons, List.map_cons, hm]

/-! ## 4. The outgoing batch weights of one ORIGINAL later rung -/

/-- The query squeezes of a later rung at base `base` (after its five absorbs, epsilon, the fold,
the next tree and the bind absorb). -/
def zkdxPktIdxPos (T : Trans) (tid : JTreeId) (base : ℕ) : ℕ :=
  base + 6 + 2 * T.src.rowVars + treePtLen tid + 1

/-- The `draws` block of a later rung at base `base`. -/
def zkdxPktDrawPos (T : Trans) (tid : JTreeId) (base : ℕ) : ℕ :=
  zkdxPktIdxPos T tid base + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks)

/-- The decoded query positions of a later rung at base `base`. -/
def zkdxPktIdx (T : Trans) (tid : JTreeId) (v : ℕ → Dig) (base : ℕ) : List ℕ :=
  decodeChIdx T.src.domain T.src.checks
    ((List.range ((T.src.checks + 3) / 4)).map fun k => v (zkdxPktIdxPos T tid base + k))

/-- The generator list of the original later rung on its opened columns. -/
noncomputable def zkdxPktGens (data : Committed) (idx : List ℕ) (rowW : List Fp2) (rows : ℕ) :
    List (ℕ × Fp2 × Fp2) :=
  ((List.zip idx ((openAt data idx).getD [])).mapM fun x =>
    (genTarget rowW rows x.2.col).map fun fu => (x.1, fu.1, fu.2)).getD []

/-- The original later rung's outgoing weights, through its fold, query, column and `draws`
phases, with only the transcript-only values left open. -/
theorem zkdxPkt_out_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ∃ (sum : Fp2) (tr : Tr) (rowW : List Fp2) (t3 : Tr) (tg : Fp2),
      let rFold := (foldRoundsFixedProg L hL tk T.src.rowVars (data.source.u.take T.src.maskWords)
        (challengeFp2Of (v (base + 5))) T.src.rowVars
        ⟨[], sum, tr, padded T.src batch.weights, padded T.src data.source.data,
          data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res
        H v (base + 6)
      let rDr := (drawsFixedProg L hL tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel) tg
        (zkdxPktGens data (zkdxPktIdx T tid v base) rowW T.src.rows)).res H v (zkdxPktDrawPos T tid base)
      ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).2.2.weights =
        laterWeights T.src ((generatorWeights nttLog T.src T.src.maskWords T.nxt rDr.2.2.1).getD [])
          rFold.2.coeff rFold.2.point rDr.1 (challengeFp2Of (v (base + 5))) := by
  unfold laterRungFixedProg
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
  rw [B1PackRes.trChallengeFp2Keyed_res, B1PackRes.chIdxFixedProg_res]
  exact ⟨_, _, _, _, _, rfl⟩

/-- The pairs of the ORIGINAL `draws` block at fixed answers: every decoded position, with the
two answer words of its slot. -/
noncomputable def zkdxPktPairs (T : Trans) (tid : JTreeId) (v : ℕ → Dig) (base : ℕ) :
    List (ℕ × Fp2 × Fp2) :=
  List.ofFn (fun i : Fin T.src.checks => ((zkdxPktIdx T tid v base).getD i.val 0,
    challengeFp2Of (v (zkdxPktDrawPos T tid base + 2 + 2 * i.val)),
    challengeFp2Of (v (zkdxPktDrawPos T tid base + 3 + 2 * i.val))))

theorem zkdxPkt_getD_fst (gs : List (ℕ × Fp2 × Fp2)) (i : ℕ) :
    (gs.map Prod.fst).getD i 0 = (gs.getD i (0, Fp2.zero, Fp2.zero)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases gs[i]? <;> rfl

/-- **Closed form of the ORIGINAL later rung's outgoing weights** at an installed fold shape:
from ANY committed input whose data / pads are canonical and whose oracle opens at every
position below the domain, and ANY canonical batch weights. Folded coefficients at the public
fold challenges, the fixed public points, `draws` scalar and pairs, and the public epsilon. -/
theorem zkdxPkt_out {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (s next : Shp) (hs : s ∈ towerRowsShapes) (tid : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins)
    (hc : batch.weights.length = s.rows * s.width ∧ ∀ x ∈ batch.weights, x.Canon)
    (hd : data.source.data.length = s.rows * s.width ∧ ∀ x ∈ data.source.data, x.Canon)
    (hp : data.source.pads.length = s.rows * s.pads ∧ ∀ x ∈ data.source.pads, x.Canon)
    (hop : ∀ p < 2 ^ s.codeLog, ∃ c : Col, ProverCommit.opening data.oracle p = some c ∧
      s.rows < (pairsOf c.words).length)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog ⟨s,next⟩ tid data batch coins).res H v base).2.2.weights =
      laterWeights s ((generatorWeights nttLog s s.maskWords next (zkdxPktPairs ⟨s,next⟩ tid v base)).getD [])
        (idealExtWords (rowFold (ZkSDXRung.zkdxW s v (base + 6)) (towerRowsMatrix s.rows s.width batch.weights)))
        (towerProgPoints v (base + 6) s.rowVars)
        (challengeFp2Of (v (zkdxPktDrawPos ⟨s,next⟩ tid base + 1))) (challengeFp2Of (v (base + 5))) := by
  obtain ⟨sum, tr, rowW, t3, tg, h⟩ := zkdxPkt_out_res hL cs tk nttLog ⟨s,next⟩ tid data batch coins H v base
  dsimp only at h
  rw [h]
  have hcar := (SolB1DTowerProg.towerProg_carry_installed hL tk s hs batch.weights data.source.data
    data.source.pads (data.source.u.take s.maskWords) hc hd hp (challengeFp2Of (v (base + 5))) sum tr
    H v (base + 6)).1
  have hpt := SolB1DTowerProg.towerProg_points hL tk s.rowVars (data.source.u.take s.maskWords)
    (challengeFp2Of (v (base + 5))) H v s.rowVars
    ⟨[], sum, tr, padded s batch.weights, padded s data.source.data,
      data.source.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩ (base + 6)
  rw [List.nil_append] at hpt
  have hidx : ∀ p ∈ zkdxPktIdx ⟨s,next⟩ tid v base, ∃ c : Col, ProverCommit.opening data.oracle p = some c ∧
      s.rows < (pairsOf c.words).length :=
    fun p hp' => hop p (decodeChIdx_lt s.codeLog s.checks _ p hp')
  obtain ⟨cols, ho, hm, hall⟩ := zkdxPkt_openAt data s.rows _ hidx
  obtain ⟨gs, hg, hgm⟩ := zkdxPkt_gens_map rowW s.rows cols hall
  have hG : zkdxPktGens data (zkdxPktIdx ⟨s,next⟩ tid v base) rowW s.rows = gs := by
    unfold zkdxPktGens
    rw [ho, Option.getD_some, ← hm, hg, Option.getD_some]
  have hil : (zkdxPktIdx ⟨s,next⟩ tid v base).length = s.checks :=
    decodeChIdx_length _ _ _ (by rw [List.length_map, List.length_range])
  have hlen : gs.length = s.checks := by
    rw [← List.length_map (f := Prod.fst), hgm, hm, hil]
  obtain ⟨hd1, hd2⟩ := zkdxPkt_draws hL tk s.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel) tg gs hlen
    H v (zkdxPktDrawPos ⟨s,next⟩ tid base)
  rw [hG, hd1, hd2, hcar, hpt]
  congr 3
  unfold zkdxPktPairs
  congr 1
  funext i
  rw [← zkdxPkt_getD_fst, hgm, hm]

end Rung

/-- Component fixture: the ORIGINAL `draws` block at the decoded all-one answer keeps its one
generator position, with both slot draws one. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (ℕ × Fp2 × Fp2)
  premises gens := gens = [(5, Fp2.zero, Fp2.zero)]
  honestAccepts gens :=
    ((drawsFixedProg (2 ^ 20) le_rfl .jointOpen 1 ⟨zeroDig, 0, none⟩ (ascii "b6b-later-bat-weights")
      (by decide +kernel) Fp2.zero gens).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).2.2.1 =
      [(5, Fp2.one, Fp2.one)]

theorem zkdxPkt_nv_res (g : ℕ) :
    ((drawsFixedProg (2 ^ 20) le_rfl .jointOpen 1 ⟨zeroDig, 0, none⟩ (ascii "b6b-later-bat-weights")
      (by decide +kernel) Fp2.zero [(g, Fp2.zero, Fp2.zero)]).res (fun _ => zeroDig)
        (fun _ => SolB1DFixedDraws.fixtureOne) 0).2.2.1 = [(g, Fp2.one, Fp2.one)] := by
  rw [(zkdxPkt_draws le_rfl .jointOpen 1 _ _ _ Fp2.zero [(g, Fp2.zero, Fp2.zero)] rfl _ _ 0).2]
  rw [List.ofFn_succ, List.ofFn_zero, SolB1DFixedDraws.fixture_one_decode]
  rfl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(5, Fp2.zero, Fp2.zero)], rfl, zkdxPkt_nv_res 5⟩

/-- Failure control: a generator at another position is emitted at THAT position. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts [(6, Fp2.zero, Fp2.zero)] := by
  intro h
  change _ = _ at h
  rw [zkdxPkt_nv_res 6] at h
  have := congrArg (fun l : List (ℕ × Fp2 × Fp2) => (l.headD (0, Fp2.zero, Fp2.zero)).1) h
  exact absurd this (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1
