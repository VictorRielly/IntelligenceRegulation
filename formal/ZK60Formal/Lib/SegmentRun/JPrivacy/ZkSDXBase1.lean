/-
BASE line at the deployed fixed-answer program. The original `baseLineFixedProg` result packet
is the complete retained BASE proof `SolB1DTowerBase.towerBaseProofOfView` of the existing view
`baseView`, read from the fixed public challenge word at `base + treePtLen tidMask + 4`, the public
sampled indices at `base + baseLineIdxOff tidMask`, the same committed data and the original
base-mask coins and fixed-answer tree. No native sender and no `.run` is used.

Generic over the program's committed input, batch, coins, oracle, answer vector and offset. The
only intermediate facts are exported premises: the source passes the original `sourceRowsOk`,
the data oracle is the original fixed-answer commitment of that source, and the base-mask coins
have the original shapes. No premise on the batch.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerBase
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXSites

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.HonestShield ZK60.HonestClassify ZK60.ZKHonest
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData physicalRows sourceRowsOk
  sourceRowsOkWith encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2TowerTags)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (idealBaseMaskCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg trAbsOpsFixedProg_ptLen chIdxFixedProg
  decodeChIdx commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (chIdxFixedProg_ptLen commitTowerTreeFixedProg_ptLen decodeChIdx_lt)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (baseLineFixedProg treePtLen baseLineIdxOff decodeChIdx_length)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseProofOfView towerBaseColumn towerBaseWords_length
  towerBaseWords_getD towerBase_response_words towerBase_mapM_packet)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)

/-! ## Readings -/

/-- The K-reading of a word list on `n` positions (positions past its end read zero). -/
noncomputable def zkdxRead {n : ℕ} (l : List Fp2) : Fin n → shdP_K :=
  fun i => (l.getD i.val Fp2.zero).toK shdP_U

/-- The one-row matrix reader is the same reading. -/
theorem zkdxRead_matrix {n : ℕ} (l : List Fp2) : towerRowsMatrix 1 n l 0 = zkdxRead l := by
  funext i
  unfold towerRowsMatrix zkdxRead
  simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]

theorem zkdxRead_ideal {n : ℕ} (f : Fin n → shdP_K) : zkdxRead (idealExtWords f) = f := by
  funext i
  unfold zkdxRead
  rw [towerBaseWords_getD f i.val i.isLt, toK_ofK]

/-- A canonical list of length `n` is the canonical list of its reading. -/
theorem zkdxRead_words (l : List Fp2) (n : ℕ) (hl : l.length = n) (hc : ∀ x ∈ l, x.Canon) :
    l = idealExtWords (zkdxRead (n := n) l) := by
  apply List.ext_getElem (by rw [towerBaseWords_length, hl])
  intro i h1 h2
  simp only [idealExtWords, List.getElem_ofFn, zkdxRead]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  exact (ZK60.Lib.SegmentRun.JTowerSound.LaterExec.ofK_toK shdP_U shdP_hU shdP_hbij _
    (hc _ (List.getElem_mem h1))).symm

/-- `dot`'s accumulation over ANY first list, read in K, summed over the SECOND list's length. -/
theorem zkdx_dot_aux : ∀ (c w : List Fp2) (a : Fp2), a.Canon →
    ((List.zip c w).foldl (fun s (x, y) => s.add (x.mul y)) a).toK shdP_U
        = a.toK shdP_U + ∑ i ∈ Finset.range w.length,
            (c.getD i Fp2.zero).toK shdP_U * (w.getD i Fp2.zero).toK shdP_U
      ∧ ((List.zip c w).foldl (fun s (x, y) => s.add (x.mul y)) a).Canon
  | _, [], a, ha => by simp [ha]
  | [], y :: w, a, ha => by
    refine ⟨?_, by simpa using ha⟩
    simp only [List.zip_nil_left, List.foldl_nil, List.getD_nil, toK_zero shdP_U, zero_mul,
      Finset.sum_const_zero, add_zero]
  | x :: c, y :: w, a, ha => by
    obtain ⟨ih, ihc⟩ := zkdx_dot_aux c w (a.add (x.mul y)) (canon_add _ _)
    simp only [List.zip_cons_cons, List.foldl_cons]
    refine ⟨?_, ihc⟩
    rw [ih, Fp2.toK_add shdP_U _ _ ha (Fp2.canon_mul _ _), Fp2.toK_mul shdP_U shdP_hU, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- The original masked target with ANY weight list is the retained scalar of the weight reading. -/
theorem zkdx_dot_read {n : ℕ} (ws : List Fp2) (m : Fin n → shdP_K) :
    dot ws (idealExtWords m) = ofK shdP_U shdP_hbij (∑ i, zkdxRead ws i * m i) := by
  obtain ⟨hv, hc⟩ := zkdx_dot_aux ws (idealExtWords m) Fp2.zero canon_zero
  apply Fp2.toK_injective shdP_U shdP_hU hc (ofK_canon shdP_U shdP_hbij _)
  rw [hv, toK_zero shdP_U, zero_add, toK_ofK, towerBaseWords_length]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    (ws.getD i Fp2.zero).toK shdP_U * ((idealExtWords m).getD i Fp2.zero).toK shdP_U) n]
  apply Finset.sum_congr rfl
  intro i _
  rw [towerBaseWords_getD m i.val i.isLt, toK_ofK]
  rfl

/-! ## Openings of a fixed-answer tower oracle -/

/-- The original rows of a one-row source, under ANY root / salts and the fixed-answer tree, open at
every domain position to the retained column (words, the same salt, the stored path). -/
theorem zkdx_open_res (s : Shp) (hrole : s.role = .w4 ∨ s.role = .baseMask) (hrows : s.rows = 1)
    (D : Fin s.width → shdP_K) (P : Fin s.pads → shdP_K) (u : List Fp2)
    (hok : sourceRowsOkWith s s.maskWords ⟨idealExtWords D, idealExtWords P, u⟩ = true)
    (root : Dig) (salts : ℕ → Dig) (v : ℕ → Dig) (d b : ℕ) (hd : s.codeLog = d) (j : ℕ) (hj : j < s.domain) :
    ProverCommit.opening ⟨s, root, (physicalRows s s.maskWords ⟨idealExtWords D, idealExtWords P, u⟩).map
        (fun r => encodeCoeffRow s r.1 r.2), salts, merkleLevelsToArrays (levelsOfV v d b)⟩ j =
      some (towerBaseColumn s.codeLog (merkleLevelsToArrays (levelsOfV v d b)) salts j
        (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j))) := by
  subst hd
  have F := TowerBase.baseFacts_of s hrole hrows s.maskWords _ hok
  obtain ⟨o, hc, -, -⟩ := TowerCommitR.commitRowsWith_totalR lrV2 (fun _ => zeroDig) jV2TowerTags s
    s.maskWords _ salts hok (fun h => by rcases hrole with hr | hr <;> simp [hr] at h)
  obtain ⟨col, ho, -, hw⟩ := SolB1DTowerBase.towerBase_open_words lrV2 (fun _ => zeroDig) jV2TowerTags s
    hrole hrows D P u salts o hc F j hj
  have hw' := TowerColumn.opening_words o j col ho
  rw [(TowerCommitR.commitRowsWith_rowsR lrV2 _ _ s s.maskWords _ salts o hc).1] at hw'
  obtain ⟨path, -, hop⟩ := B1PackRes.proverCommit_opening_levelsOfV s root _ salts v b j hj
  have hpath := (SolB1DTowerBase.towerBase_open_fields _ j _ hop).2
  dsimp only at hpath
  rw [hop, hpath]
  unfold towerBaseColumn
  congr 2
  rw [← hw, hw']
  rfl

/-! ## The public BASE draws at the fixed answers -/

/-- The fixed public BASE challenge: the answer word at `base + treePtLen tidMask + 4`. -/
def zkdxBaseLam (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) : Fp2 :=
  challengeFp2Of (v (base + treePtLen tidMask + 4))

/-- The public sampled BASE indices: decoded from the `(checks + 3) / 4` answer words starting at
`base + baseLineIdxOff tidMask`. -/
def zkdxBaseIdx (s : Shp) (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) : List ℕ :=
  decodeChIdx s.domain s.checks
    ((List.range ((s.checks + 3) / 4)).map fun k => v (base + baseLineIdxOff tidMask + k))

theorem zkdxBaseIdx_length (s : Shp) (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) :
    (zkdxBaseIdx s tidMask v base).length = s.checks :=
  decodeChIdx_length _ _ _ (by rw [List.length_map, List.length_range])

theorem zkdxBaseIdx_lt (s : Shp) (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) :
    ∀ j ∈ zkdxBaseIdx s tidMask v base, j < s.domain :=
  decodeChIdx_lt s.codeLog s.checks _

/-- The public sampled indices as the view's sample map. -/
def zkdxBaseSample (s : Shp) (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) : Fin s.checks → Fin s.domain :=
  SolB1DFixedDraws.sample (zkdxBaseIdx s tidMask v base) (zkdxBaseIdx_length s tidMask v base)
    (zkdxBaseIdx_lt s tidMask v base)

/-- The fixed-answer base-mask tree. -/
def zkdxMaskTree (tidMask : JTreeId) (v : ℕ → Dig) (base : ℕ) : MerkleLevels (jTreeDepth tidMask) :=
  levelsOfV v (jTreeDepth tidMask) base

section Base

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Let-free form of the original index-draw evaluation. -/
theorem zkdx_chIdx_res {L : ℕ} (h47 : 47 ≤ L) (tk : JTrTag) (n bound : ℕ) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (b : ℕ) :
    (chIdxFixedProg L h47 tk n bound t).res H v b =
      (decodeChIdx bound n ((List.range ((n + 3) / 4)).map (fun k => v (b + k))),
        if (n + 3) / 4 = 0 then t else ⟨v (b + (n + 3) / 4 - 1), t.counter + UInt64.ofNat ((n + 3) / 4), tk.key⟩) :=
  B1PackRes.chIdxFixedProg_res L h47 tk n bound t H v b

/-- Field form of the ORIGINAL fixed-answer BASE packet: the fixed-answer mask commitment's root, the
original masked target and responses at the fixed public challenge, and the original column
openings at the public sampled indices. -/
theorem zkdxBase_fields {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag)
    (s : Shp) (tidMask : JTreeId) (data : Committed) (batch : Batch) (coins : BaseCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((baseLineFixedProg L hL cs tk s tidMask data batch coins).res H v base).1 =
      ⟨((commitTowerTreeFixedProg L hL cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
          ⟨coins.message, coins.pads, []⟩ coins.salts).res H v base).root,
        dot batch.weights coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul (zkdxBaseLam tidMask v base))) data.source.data coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul (zkdxBaseLam tidMask v base))) data.source.pads coins.pads,
        ((zkdxBaseIdx s tidMask v base).mapM fun p => do
          let d ← ProverCommit.opening data.oracle p
          let m ← ProverCommit.opening ((commitTowerTreeFixedProg L hL cs tidMask (s.withRole .baseMask)
            (s.withRole .baseMask).maskWords ⟨coins.message, coins.pads, []⟩ coins.salts).res H v base) p
          some (⟨p, d, m⟩ : BaseCol)).getD []⟩ := by
  unfold baseLineFixedProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidMask) base (commitTowerTreeFixedProg_ptLen L hL cs tidMask _ _ _ _)]
  generalize (commitTowerTreeFixedProg L hL cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
    ⟨coins.message, coins.pads, []⟩ coins.salts).res H v base = od
  dsimp only
  rw [PProg.res_andThen H v _ _ 4 (base + treePtLen tidMask) (trAbsOpsFixedProg_ptLen L hL tk batch.tr _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + treePtLen tidMask + 4) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _),
    B1PackRes.trChallengeFp2Keyed_res L (by omega) tk.key _ H v (base + treePtLen tidMask + 4)]
  dsimp only
  rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidMask + 4 + 1) (trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
  rw [PProg.res_andThen H v _ _ ((s.checks + 3) / 4) (base + treePtLen tidMask + 4 + 1 + 2)
    (chIdxFixedProg_ptLen L (by omega) tk s.checks s.domain _)]
  rw [zkdx_chIdx_res]
  have hoff : base + treePtLen tidMask + 4 + 1 + 2 = base + baseLineIdxOff tidMask := by
    unfold baseLineIdxOff; omega
  rw [hoff]
  rfl

/-- **The BASE line, reconstructed at the deployed fixed-answer program.** For ANY committed input
whose source passes the original `sourceRowsOk` at a one-row W4 shape and whose oracle is the
original fixed-answer commitment of that same source (exported commit fact, any tree id / salts /
offset), ANY batch, and ANY base-mask coins of the original shapes (exported shape fact): the
ORIGINAL `baseLineFixedProg` packet is `towerBaseProofOfView` of the existing `baseView`, at
- the fixed public challenge `zkdxBaseLam` (answer word at `base + treePtLen tidMask + 4`),
- the public sampled indices `zkdxBaseSample` (answer words from `base + baseLineIdxOff tidMask`),
- the batch's own weight reading, the data's own words and pads, the coins' own message and pads,
- the data oracle's own tree and salts, and the fixed-answer mask tree with the coins' own salts.
Columns and response words are the ORIGINAL program's; nothing comes from the native sender. -/
theorem zkdxBase_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag)
    (s : Shp) (tidMask : JTreeId) (hrole : s.role = .w4) (hrows : s.rows = 1)
    (hdM : s.codeLog = jTreeDepth tidMask)
    (data : Committed) (batch : Batch) (coins : BaseCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (hsrc : sourceRowsOk s data.source = true)
    (tidD : JTreeId) (hdD : s.codeLog = jTreeDepth tidD) (saltD : ℕ → Dig) (bD : ℕ)
    (hod : data.oracle = (commitTowerTreeFixedProg L hL cs tidD s s.maskWords data.source saltD).res H v bD)
    (hco : TowerBase.BaseCoinsOk s coins) :
    ((baseLineFixedProg L hL cs tk s tidMask data batch coins).res H v base).1 =
      towerBaseProofOfView (fun i => (zkdxBaseSample s tidMask v base i).val)
        (zkdxMaskTree tidMask v base).getRoot s.codeLog s.codeLog
        data.oracle.tree (merkleLevelsToArrays (zkdxMaskTree tidMask v base)) data.oracle.salts coins.salts
        (ZK60.B6b.baseView (fun j : Fin s.domain => TowerColumn.pointK (K := shdP_K) s.codeLog j.val)
          (zkdxBaseSample s tidMask v base) (zkdxRead (n := s.width) batch.weights)
          ((zkdxBaseLam tidMask v base).toK shdP_U) (zkdxRead (n := s.width) data.source.data)
          (zkdxRead (n := s.width) coins.message, zkdxRead (n := s.pads) coins.pads,
            zkdxRead (n := s.pads) data.source.pads)) := by
  rw [zkdxBase_fields]
  obtain ⟨⟨dd, dp, du⟩, dO⟩ := data
  obtain ⟨cm, cp, csalt⟩ := coins
  dsimp only at hsrc hod hco ⊢
  subst hod
  have F := TowerBase.baseFacts_of s (Or.inl hrole) hrows s.maskWords _ hsrc
  have hdd := zkdxRead_words dd s.width F.dl (fun x hx => F.can x (List.mem_append_left _ hx))
  have hdp := zkdxRead_words dp s.pads F.pl (fun x hx => F.can x (List.mem_append_right _ hx))
  have hcm := zkdxRead_words cm s.width hco.msg (fun x hx => hco.canon x (List.mem_append_left _ hx))
  have hcp := zkdxRead_words cp s.pads hco.pads (fun x hx => hco.canon x (List.mem_append_right _ hx))
  generalize (zkdxRead (n := s.width) dd) = D at hdd ⊢
  generalize (zkdxRead (n := s.pads) dp) = P at hdp ⊢
  generalize (zkdxRead (n := s.width) cm) = CM at hcm ⊢
  generalize (zkdxRead (n := s.pads) cp) = CP at hcp ⊢
  subst hdd hdp hcm hcp
  have hcD : (commitTowerTreeFixedProg L hL cs tidD s s.maskWords ⟨idealExtWords D, idealExtWords P, du⟩
      saltD).res H v bD = ⟨s, (levelsOfV v (jTreeDepth tidD) bD).getRoot,
        (physicalRows s s.maskWords ⟨idealExtWords D, idealExtWords P, du⟩).map
          (fun r => encodeCoeffRow s r.1 r.2), saltD, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidD) bD)⟩ :=
    B1PackRes.commitTowerTreeFixedProg_res L hL cs tidD s s.maskWords _ saltD H v bD
  have hcM : (commitTowerTreeFixedProg L hL cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨idealExtWords CM, idealExtWords CP, []⟩ csalt).res H v base = ⟨s.withRole .baseMask,
        (levelsOfV v (jTreeDepth tidMask) base).getRoot,
        (physicalRows (s.withRole .baseMask) (s.withRole .baseMask).maskWords
          ⟨idealExtWords CM, idealExtWords CP, []⟩).map (fun r => encodeCoeffRow (s.withRole .baseMask) r.1 r.2),
        csalt, merkleLevelsToArrays (levelsOfV v (jTreeDepth tidMask) base)⟩ :=
    B1PackRes.commitTowerTreeFixedProg_res L hL cs tidMask _ _ _ csalt H v base
  rw [hcD, hcM]
  have FM : sourceRowsOkWith (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨idealExtWords CM, idealExtWords CP, []⟩ = true :=
    TowerBase.mask_rowsOk s _ F hrows _ ⟨idealExtWords CM, idealExtWords CP, csalt⟩ hco
  let g : ℕ → BaseCol := fun j => ⟨j,
    towerBaseColumn s.codeLog (merkleLevelsToArrays (levelsOfV v (jTreeDepth tidD) bD)) saltD j
      (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j)),
    towerBaseColumn s.codeLog (merkleLevelsToArrays (levelsOfV v (jTreeDepth tidMask) base)) csalt j
      (ZK60.B6b.rungEval CM CP (TowerColumn.pointK (K := shdP_K) s.codeLog j))⟩
  rw [towerBase_mapM_packet _ g (zkdxBaseIdx s tidMask v base) ?hall, Option.getD_some]
  case hall =>
    intro j hj
    have hjd := zkdxBaseIdx_lt s tidMask v base j hj
    rw [zkdx_open_res s (Or.inl hrole) hrows D P du hsrc _ saltD v _ bD hdD j hjd]
    have hm := zkdx_open_res (s.withRole .baseMask) (Or.inr rfl) hrows CM CP [] FM
      (levelsOfV v (jTreeDepth tidMask) base).getRoot csalt v (jTreeDepth tidMask) base hdM j hjd
    erw [hm]
    rfl
  have hvalues := SolB1DFixedDraws.sample_values (zkdxBaseIdx s tidMask v base)
    (zkdxBaseIdx_length s tidMask v base) (zkdxBaseIdx_lt s tidMask v base)
  unfold towerBaseProofOfView SolB1DTowerBase.baseCoreOfView
  congr 1
  · rw [zkdx_dot_read]
    rfl
  · exact towerBase_response_words D CM _
  · exact towerBase_response_words P CP _
  · conv_lhs => rw [← hvalues]
    rw [List.map_ofFn]
    rfl

end Base

/-! ## Non-vacuity -/

/-- A two-word canonical mask message (fixture). -/
noncomputable def zkdxNVMsg : Fin 2 → shdP_K := fun _ => 1

/-- A ONE-word public weight list, shorter than the two-word message (fixture). -/
noncomputable def zkdxNVWeights : List Fp2 := idealExtWords (fun _ : Fin 1 => (1 : shdP_K))

/-- Component fixture: the masked-target law used by the reconstruction holds at a concrete weight
list whose length differs from the message's, so no weight-length premise is needed. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises ws := ws = zkdxNVWeights
  honestAccepts ws := ws.length < 2 ∧
    dot ws (idealExtWords zkdxNVMsg) = ofK shdP_U shdP_hbij (∑ i, zkdxRead ws i * zkdxNVMsg i)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zkdxNVWeights, rfl, by
    unfold zkdxNVWeights
    rw [towerBaseWords_length]
    decide, zkdx_dot_read _ _⟩

/-- Failure control: changing the single public weight word changes the ORIGINAL masked target. -/
theorem nonVacuity_discriminates :
    dot zkdxNVWeights (idealExtWords zkdxNVMsg) ≠
      dot (idealExtWords (fun _ : Fin 1 => (0 : shdP_K))) (idealExtWords zkdxNVMsg) := by
  rw [zkdx_dot_read, zkdx_dot_read]
  intro h
  have h' := congrArg (fun a : Fp2 => a.toK shdP_U) h
  simp only [toK_ofK] at h'
  have hr : ∀ (c : shdP_K) (i : Fin 2), zkdxRead (n := 2) (idealExtWords (fun _ : Fin 1 => c)) i =
      if i.val = 0 then c else 0 := by
    intro c i
    unfold zkdxRead
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, hi, towerBaseWords_getD _ 0 (by decide), toK_ofK]
    · rw [ite_eq_right hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [towerBaseWords_length]; omega),
        Option.getD_none, toK_zero shdP_U]
  unfold zkdxNVWeights at h'
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hr, hr, hr, hr] at h'
  simp [zkdxNVMsg] at h'

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1
