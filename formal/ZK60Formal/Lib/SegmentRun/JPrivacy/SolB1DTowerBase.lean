/-
The native BASE sender's complete scalar and response vectors from its retained view.
Column restoration and the enclosing tower assembly are separate consumers.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndPayloads
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBaseR

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.HonestShield ZK60.HonestClassify
open ZK60.HonestShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData SourceRows)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (proveBaseLineR commitSourceR)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (idealBaseMaskCoins)
open private encBase baseFixture from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-- The existing BASE view, including both sampled codeword values. -/
abbrev TowerBaseView (n Q q : ℕ) :=
  shdP_K × (Fin n → shdP_K) × (Fin Q → shdP_K) × (Fin q → shdP_K) × (Fin q → shdP_K)

/-- Restore every non-column BASE field using only its existing retained view.
The root and column packet are supplied by the public-tree consumer. -/
noncomputable def baseCoreOfView {n Q q : ℕ} (root : Dig) (cols : List BaseCol)
    (vw : TowerBaseView n Q q) : BaseP :=
  ⟨root, ofK shdP_U shdP_hbij vw.1, idealExtWords vw.2.1, idealExtWords vw.2.2.1, cols⟩

theorem towerBaseWords_length {n : ℕ} (f : Fin n → shdP_K) :
    (idealExtWords f).length = n := List.length_ofFn

theorem towerBaseWords_getD {n : ℕ} (f : Fin n → shdP_K) (i : ℕ) (hi : i < n) :
    (idealExtWords f).getD i Fp2.zero = ofK shdP_U shdP_hbij (f ⟨i,hi⟩) := by
  unfold idealExtWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi)]
  simp only [Option.getD_some, List.getElem_ofFn]

theorem towerBaseWords_canon {n : ℕ} (f : Fin n → shdP_K) :
    ∀ a ∈ idealExtWords f, a.Canon := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ofK_canon shdP_U shdP_hbij (f i)

/-- The native masked target equals the retained BASE scalar, including empty vectors. -/
theorem towerBase_dot_words {n : ℕ} (w m : Fin n → shdP_K) :
    dot (idealExtWords w) (idealExtWords m) = ofK shdP_U shdP_hbij (∑ i, w i * m i) := by
  obtain ⟨hv,hc⟩ := ZK60.B6b.TowerExec.toK_dot shdP_U shdP_hU (idealExtWords w) (idealExtWords m)
    (by rw [towerBaseWords_length, towerBaseWords_length])
  apply Fp2.toK_injective shdP_U shdP_hU hc (ofK_canon shdP_U shdP_hbij _)
  rw [hv, toK_ofK, towerBaseWords_length]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    ((idealExtWords w).getD i Fp2.zero).toK shdP_U * ((idealExtWords m).getD i Fp2.zero).toK shdP_U) n]
  apply Finset.sum_congr rfl
  intro i hi
  rw [towerBaseWords_getD w i.val i.isLt, towerBaseWords_getD m i.val i.isLt, toK_ofK, toK_ofK]

/-- The original response list is exactly the canonical retained vector.
No nonzero condition on the challenge is used. -/
theorem towerBase_response_words {n : ℕ} (D m : Fin n → shdP_K) (lam : Fp2) :
    List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords D) (idealExtWords m) =
      idealExtWords (m + lam.toK shdP_U • D) := by
  apply List.ext_getElem
  · rw [List.length_zipWith, towerBaseWords_length, towerBaseWords_length,
      towerBaseWords_length, Nat.min_self]
  intro i hi hj
  have hit : i < n := by rw [List.length_zipWith, towerBaseWords_length,
    towerBaseWords_length, Nat.min_self] at hi; exact hi
  simp only [List.getElem_zipWith, idealExtWords, List.getElem_ofFn]
  apply Fp2.toK_injective shdP_U shdP_hU (Fp2.canon_add _ _) (ofK_canon shdP_U shdP_hbij _)
  rw [Fp2.toK_add shdP_U _ _ (ofK_canon shdP_U shdP_hbij _) (Fp2.canon_mul _ _),
    Fp2.toK_mul shdP_U shdP_hU, toK_ofK, toK_ofK, toK_ofK]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- All scalar and response fields of the mathematical BASE view reconstruct
the ORIGINAL native record. Sample values remain in that same view for columns. -/
theorem towerBase_core_native {n Q N q : ℕ} (X : Fin N → shdP_K) (s : Fin q → Fin N)
    (w D : Fin n → shdP_K) (c : ZK60.B6b.BaseCoins shdP_K n Q) (lam : Fp2)
    (root : Dig) (cols : List BaseCol) :
    baseCoreOfView root cols (ZK60.B6b.baseView X s w (lam.toK shdP_U) D c) =
      (⟨root, dot (idealExtWords w) (idealExtWords c.1),
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords D) (idealExtWords c.1),
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords c.2.2) (idealExtWords c.2.1), cols⟩ : BaseP) := by
  rw [towerBase_dot_words, towerBase_response_words, towerBase_response_words]
  rfl

/-- The exact head whose challenge is consumed by the native BASE sender. -/
def towerBaseHead (H : HIn → Dig) (s : Shp) (dataRoot maskRoot : Dig)
    (batch : Batch) (maskedTarget : Fp2) : Tr :=
  (((batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H
    (ascii "b6b-base-data-root") dataRoot.toList).absorb H
    (ascii "b6b-base-independent-mask-root") maskRoot.toList).absorbFp2 H
    (ascii "b6b-base-targets") [batch.target,maskedTarget]

/-- A successful native sender fixes ALL original fields and opening order.
This is an elimination lemma for the code's result, with no field-equality premise. -/
theorem towerBase_native_fields (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)
    (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins) (p : BaseP) (ending : Tr)
    (hok : proveBaseLineR lr H tags s data batch coins = some (p,ending)) :
    ∃ (mask : Committed) (lam : Fp2) (tLam : Tr) (positions : List ℕ) (tIdx : Tr),
      commitSourceR lr H tags (s.withRole .baseMask) ⟨coins.message,coins.pads,[]⟩ coins.salts = some mask ∧
      drawField H (towerBaseHead H s data.oracle.root mask.oracle.root batch
        (dot batch.weights coins.message)) batch.allowZero = some (lam,tLam) ∧
      (tLam.absorbFp2 H (ascii "b6b-base-masked-message")
        (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message) |>.absorbFp2 H
        (ascii "b6b-base-masked-pads")
        (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads)).challengeIndices H
          s.checks s.domain = some (positions,tIdx) ∧
      positions.mapM (fun position => do
        let d ← ProverCommit.opening data.oracle position
        let m ← ProverCommit.opening mask.oracle position
        some (⟨position,d,m⟩ : BaseCol)) = some p.cols ∧
      p = ⟨mask.oracle.root, dot batch.weights coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message,
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads, p.cols⟩ := by
  unfold proveBaseLineR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_,_,_,_,mask,hm,⟨lam,tLam⟩,hl,⟨positions,tIdx⟩,hi,cols,hcols,endTr,hver,hres⟩ := hok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  exact ⟨mask,lam,tLam,positions,tIdx,hm,hl,hi,hcols,rfl⟩

/-- Applying the code's result to ideal BASE source/mask words replaces the
ORIGINAL complete scalar and response vectors by the existing retained getter.
Only the same original root and columns await public-tree restoration. -/
theorem towerBase_native_core {n Q N q : ℕ} (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)
    (s : Shp) (data : OracleData) (u : List Fp2) (batch : Batch)
    (X : Fin N → shdP_K) (idx : Fin q → Fin N) (w D : Fin n → shdP_K)
    (c : ZK60.B6b.BaseCoins shdP_K n Q) (salts : ℕ → Dig) (p : BaseP) (ending : Tr)
    (hok : proveBaseLineR lr H tags s ⟨⟨idealExtWords D,idealExtWords c.2.2,u⟩,data⟩
      {batch with weights := idealExtWords w} (idealBaseMaskCoins c salts) = some (p,ending)) :
    ∃ (mask : Committed) (lam : Fp2) (tLam : Tr),
      commitSourceR lr H tags (s.withRole .baseMask)
        ⟨idealExtWords c.1,idealExtWords c.2.1,[]⟩ salts = some mask ∧
      drawField H (towerBaseHead H s data.root mask.oracle.root {batch with weights := idealExtWords w}
        (dot (idealExtWords w) (idealExtWords c.1))) batch.allowZero = some (lam,tLam) ∧
      baseCoreOfView mask.oracle.root p.cols
        (ZK60.B6b.baseView X idx w (lam.toK shdP_U) D c) = p := by
  obtain ⟨mask,lam,tLam,positions,tIdx,hm,hl,hi,hcols,hp⟩ := towerBase_native_fields lr H tags s
    ⟨⟨idealExtWords D,idealExtWords c.2.2,u⟩,data⟩ {batch with weights := idealExtWords w}
    (idealBaseMaskCoins c salts) p ending hok
  refine ⟨mask,lam,tLam,hm,hl,?_⟩
  rw [towerBase_core_native]
  exact hp.symm

/-- Exact ORIGINAL BASE bytes after scalar/response replacement; no new codec. -/
theorem towerBase_core_bytes {n Q N q : ℕ} (X : Fin N → shdP_K) (idx : Fin q → Fin N)
    (w D : Fin n → shdP_K) (c : ZK60.B6b.BaseCoins shdP_K n Q) (lam : Fp2)
    (root : Dig) (cols : List BaseCol) :
    encBase (baseCoreOfView root cols (ZK60.B6b.baseView X idx w (lam.toK shdP_U) D c)) =
      encBase ⟨root, dot (idealExtWords w) (idealExtWords c.1),
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords D) (idealExtWords c.1),
        List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords c.2.2) (idealExtWords c.2.1), cols⟩ :=
  congrArg encBase (towerBase_core_native X idx w D c lam root cols)

/-- The coefficient-form native encoder is the existing retained BASE evaluator. -/
theorem towerBase_code_words (s : Shp) (D : Fin s.width → shdP_K) (P : Fin s.pads → shdP_K) (j : ℕ) :
    TowerColumn.codeK shdP_U s j (idealExtWords D) (idealExtWords P) =
      ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j) := by
  unfold TowerColumn.codeK ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.encCo ZK60.B6b.rungEval
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    TowerColumn.pointK (K := shdP_K) s.codeLog j ^ i * ((idealExtWords D).getD i Fp2.zero).toK shdP_U) s.width,
    ← Fin.sum_univ_eq_sum_range (fun i =>
    TowerColumn.pointK (K := shdP_K) s.codeLog j ^ i * ((idealExtWords P).getD i Fp2.zero).toK shdP_U) s.pads]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [towerBaseWords_getD D i.val i.isLt, toK_ofK]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [towerBaseWords_getD P i.val i.isLt, toK_ofK]
    ring

/-- The exact two physical lanes of a retained extension-field column value. -/
noncomputable def towerBaseColumnWords (z : shdP_K) : List Fp :=
  let a := ofK shdP_U shdP_hbij z
  [a.c0,a.c1]

/-- An ORIGINAL honest BASE opening carries precisely the retained evaluator's
two native words. The same opening, salt and authentication path are preserved. -/
theorem towerBase_open_words (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (hrole : s.role = .w4 ∨ s.role = .baseMask) (hrows : s.rows = 1)
    (D : Fin s.width → shdP_K) (P : Fin s.pads → shdP_K) (u : List Fp2)
    (salts : ℕ → Dig) (o : OracleData)
    (hc : LeafRuleProver.commitRowsWithR lr H tags s s.maskWords
      ⟨idealExtWords D,idealExtWords P,u⟩ salts = some o)
    (F : TowerBase.BaseFacts s ⟨idealExtWords D,idealExtWords P,u⟩) (j : ℕ) (hj : j < s.domain) :
    ∃ col, ProverCommit.opening o j = some col ∧
      LeafRuleExec.authenticateR lr H tags s o.root j col = true ∧
      col.words = towerBaseColumnWords (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j)) := by
  obtain ⟨col,ho,ha,hk⟩ := TowerBaseR.w4_wordR lr H tags s hrole hrows
    ⟨idealExtWords D,idealExtWords P,u⟩ salts o hc F j hj
  refine ⟨col,ho,ha,?_⟩
  have he : (⟨col.words.getD 0 Fp.zero,col.words.getD 1 Fp.zero⟩ : Fp2) =
      ofK shdP_U shdP_hbij (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j)) := by
    apply Fp2.toK_injective shdP_U shdP_hU
      ⟨TowerBaseR.auth_canonR lr H tags s o.root j col ha 0,
       TowerBaseR.auth_canonR lr H tags s o.root j col ha 1⟩ (ofK_canon shdP_U shdP_hbij _)
    rw [hk shdP_K shdP_U shdP_hU, towerBase_code_words, toK_ofK]
  have hl : col.words.length = 2 := by
    have ht := ha
    simp only [LeafRuleExec.authenticateR, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hlen := ht.1.1.1.2
    rcases hrole with hr | hr <;> simpa only [Shp.lanes,hr,hrows,Nat.one_mul] using hlen
  have h0 := congrArg Fp2.c0 he
  have h1 := congrArg Fp2.c1 he
  apply List.ext_getElem (by simpa only [towerBaseColumnWords,List.length_cons,List.length_nil] using hl)
  intro i hi hj'
  rw [hl] at hi
  have hn : i = 0 ∨ i = 1 := by omega
  rcases hn with rfl | rfl
  · change col.words.getD 0 Fp.zero = _ at h0
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some] at h0
    exact h0
  · change col.words.getD 1 Fp.zero = _ at h1
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some] at h1
    exact h1

/-- Read stored sibling words without issuing any query or recomputing a hash. -/
def towerBaseStoredPath (d : ℕ) (lv : List (Array Dig)) (position : ℕ) : List Dig :=
  ((lv.take d).zipIdx).map fun li =>
    let j := position / 2 ^ li.2
    li.1[if j % 2 = 0 then j + 1 else j - 1]?.getD zeroDig

/-- Successful native openings have precisely the total stored-path reader. -/
theorem towerBase_open_fields (o : OracleData) (position : ℕ) (col : Col)
    (ho : ProverCommit.opening o position = some col) :
    col.salt = o.salts position ∧ col.path = towerBaseStoredPath o.shape.codeLog o.tree position := by
  unfold ProverCommit.opening at ho
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ho
  obtain ⟨_,_,path,hp,hcol⟩ := ho
  cases Option.some.inj hcol
  refine ⟨rfl,?_⟩
  change path = towerBaseStoredPath o.shape.codeLog o.tree position
  unfold towerBaseStoredPath
  obtain ⟨hl,hget⟩ := B1TOCAuth.b1MapM_some_getElem _ _ path hp
  change path.length = ((o.tree.take o.shape.codeLog).zipIdx).length at hl
  apply List.ext_getElem (by rw [List.length_map]; exact hl)
  intro i hi hj
  change i < path.length at hi
  have hb : i < ((o.tree.take o.shape.codeLog).zipIdx).length := by rw [← hl]; exact hi
  have h := hget i hb
  rw [List.getElem?_eq_getElem hi] at h
  rw [List.getElem_map]
  exact (congrArg (fun x : Option Dig => x.getD zeroDig) h).symm

/-- A complete original column from one retained value and public tree metadata. -/
noncomputable def towerBaseColumn (d : ℕ) (lv : List (Array Dig)) (salts : ℕ → Dig)
    (position : ℕ) (value : shdP_K) : Col :=
  ⟨towerBaseColumnWords value,salts position,towerBaseStoredPath d lv position⟩

/-- Honest commitment execution fixes the original shape and coin-side salts. -/
theorem towerBase_commit_metadata (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (hc : LeafRuleProver.commitRowsWithR lr H tags s uWords src salts = some o) :
    o.shape = s ∧ o.salts = salts := by
  unfold LeafRuleProver.commitRowsWithR at hc
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
  obtain ⟨_,_,_,_,top,ht,hres⟩ := hc
  cases Option.some.inj hres
  exact ⟨rfl,rfl⟩

/-- Original commitment/opening execution agrees with the complete retained
column getter. All word, salt and path equations are derived from execution. -/
theorem towerBase_open_from_view (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (hrole : s.role = .w4 ∨ s.role = .baseMask) (hrows : s.rows = 1)
    (D : Fin s.width → shdP_K) (P : Fin s.pads → shdP_K) (u : List Fp2)
    (salts : ℕ → Dig) (o : OracleData)
    (hc : LeafRuleProver.commitRowsWithR lr H tags s s.maskWords
      ⟨idealExtWords D,idealExtWords P,u⟩ salts = some o)
    (F : TowerBase.BaseFacts s ⟨idealExtWords D,idealExtWords P,u⟩) (j : ℕ) (hj : j < s.domain) :
    ProverCommit.opening o j = some (towerBaseColumn s.codeLog o.tree salts j
      (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j))) := by
  obtain ⟨col,ho,ha,hw⟩ := towerBase_open_words lr H tags s hrole hrows D P u salts o hc F j hj
  obtain ⟨hs,hp⟩ := towerBase_open_fields o j col ho
  obtain ⟨hshape,hsalt⟩ := towerBase_commit_metadata lr H tags s s.maskWords _ salts o hc
  rw [hshape] at hp
  rw [hsalt] at hs
  have he : col = towerBaseColumn s.codeLog o.tree salts j
      (ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog j)) := by
    cases col
    simp only at hw hs hp
    cases hw; cases hs; cases hp
    rfl
  exact ho.trans (congrArg some he)

/-- COMPLETE BASE proof from the existing view, public sampled indices, stored
tree answers and the separately retained Merkle salts. -/
noncomputable def towerBaseProofOfView {n Q q : ℕ} (idx : Fin q → ℕ) (maskRoot : Dig)
    (dData dMask : ℕ) (treeData treeMask : List (Array Dig)) (saltData saltMask : ℕ → Dig)
    (vw : TowerBaseView n Q q) : BaseP :=
  baseCoreOfView maskRoot (List.ofFn fun i => ⟨idx i,
    towerBaseColumn dData treeData saltData (idx i) (vw.2.2.2.1 i),
    towerBaseColumn dMask treeMask saltMask (idx i) (vw.2.2.2.2 i)⟩) vw

/-- Keep the exact sample list when total original openings are reconstructed. -/
theorem towerBase_mapM_packet {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons,h x (by simp),towerBase_mapM_packet f g xs (fun y hy => h y (by simp [hy]))]
    rfl

/-- The successful source commitment itself supplies BASE's sampler facts. -/
theorem towerBase_committed_facts (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (hrole : s.role = .w4 ∨ s.role = .baseMask) (hrows : s.rows = 1) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (hc : LeafRuleProver.commitRowsWithR lr H tags s uWords src salts = some o) :
    TowerBase.BaseFacts s src := by
  unfold LeafRuleProver.commitRowsWithR at hc
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
  obtain ⟨_,hg,hrest⟩ := hc
  have hs : ProverCommit.sourceRowsOkWith s uWords src = true := by
    unfold guard at hg
    split at hg
    · rename_i h; exact h.1
    · cases hg
  exact TowerBase.baseFacts_of s hrole hrows uWords src hs

/-- A complete native BASE proof is reconstructed from its EXISTING view.
The source's honest commitment and sampler validity are intermediate producer
facts, not conclusions or additional premises of the final decomposition.
Challenge and sampled-index metadata are obtained from the original sender. -/
theorem towerBase_proof_native (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (hrole : s.role = .w4) (hrows : s.rows = 1) (D w : Fin s.width → shdP_K)
    (c : ZK60.B6b.BaseCoins shdP_K s.width s.pads) (u : List Fp2)
    (saltData saltMask : ℕ → Dig) (data : OracleData)
    (hc : LeafRuleProver.commitRowsWithR lr H tags s s.maskWords
      ⟨idealExtWords D,idealExtWords c.2.2,u⟩ saltData = some data)
    (batch : Batch) (p : BaseP) (ending : Tr)
    (hok : proveBaseLineR lr H tags s ⟨⟨idealExtWords D,idealExtWords c.2.2,u⟩,data⟩
      {batch with weights := idealExtWords w} (idealBaseMaskCoins c saltMask) = some (p,ending)) :
    ∃ (mask : OracleData) (lam : Fp2) (tLam : Tr) (idx : Fin s.checks → Fin s.domain) (tIdx : Tr),
      LeafRuleProver.commitRowsWithR lr H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
        ⟨idealExtWords c.1,idealExtWords c.2.1,[]⟩ saltMask = some mask ∧
      drawField H (towerBaseHead H s data.root mask.root {batch with weights := idealExtWords w}
        (dot (idealExtWords w) (idealExtWords c.1))) batch.allowZero = some (lam,tLam) ∧
      (tLam.absorbFp2 H (ascii "b6b-base-masked-message") (idealExtWords (c.1 + lam.toK shdP_U • D))
        |>.absorbFp2 H (ascii "b6b-base-masked-pads") (idealExtWords (c.2.1 + lam.toK shdP_U • c.2.2))).challengeIndices
          H s.checks s.domain = some (List.ofFn (fun i => (idx i).val),tIdx) ∧
      towerBaseProofOfView (fun i => (idx i).val) mask.root s.codeLog s.codeLog
        data.tree mask.tree saltData saltMask
        (ZK60.B6b.baseView (fun j : Fin s.domain => TowerColumn.pointK (K := shdP_K) s.codeLog j.val)
          idx w (lam.toK shdP_U) D c) = p := by
  have F := towerBase_committed_facts lr H tags s (Or.inl hrole) hrows s.maskWords
    ⟨idealExtWords D,idealExtWords c.2.2,u⟩ saltData data hc
  obtain ⟨mask,lam,tLam,positions,tIdx,hm,hl,hi,hcols,hp⟩ := towerBase_native_fields lr H tags s
    ⟨⟨idealExtWords D,idealExtWords c.2.2,u⟩,data⟩ {batch with weights := idealExtWords w}
    (idealBaseMaskCoins c saltMask) p ending hok
  unfold commitSourceR LeafRuleProver.commitRowsR at hm
  simp only [Option.map_eq_some_iff] at hm
  obtain ⟨mo,hmo,rfl⟩ := hm
  have C : TowerBase.BaseCoinsOk s (idealBaseMaskCoins c saltMask) := by
    refine ⟨towerBaseWords_length _,towerBaseWords_length _,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact towerBaseWords_canon _ x h
    · exact towerBaseWords_canon _ x h
  have FM : TowerBase.BaseFacts (s.withRole .baseMask)
      ⟨idealExtWords c.1,idealExtWords c.2.1,[]⟩ :=
    TowerBase.baseFacts_of (s.withRole .baseMask) (Or.inr rfl) hrows (s.withRole .baseMask).maskWords _
      (TowerBase.mask_rowsOk s _ F hrows _ (idealBaseMaskCoins c saltMask) C)
  obtain ⟨pos',tr',hidx,hlen,hlt,hkey⟩ := TowerTotal.challengeIndices_pow2_total H
    (tLam.absorbFp2 H (ascii "b6b-base-masked-message")
        (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords D) (idealExtWords c.1)) |>.absorbFp2 H
        (ascii "b6b-base-masked-pads")
        (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords c.2.2) (idealExtWords c.2.1)))
    s.checks s.codeLog
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hidx))
  let idx : Fin s.checks → Fin s.domain := SolB1DFixedDraws.sample positions hlen hlt
  have hvalues := SolB1DFixedDraws.sample_values positions hlen hlt
  let g : ℕ → BaseCol := fun j => ⟨j,
    towerBaseColumn s.codeLog data.tree saltData j
      (ZK60.B6b.rungEval D c.2.2 (TowerColumn.pointK (K := shdP_K) s.codeLog j)),
    towerBaseColumn s.codeLog mo.tree saltMask j
      (ZK60.B6b.rungEval c.1 c.2.1 (TowerColumn.pointK (K := shdP_K) s.codeLog j))⟩
  have hmap := towerBase_mapM_packet (fun position => do
    let d ← ProverCommit.opening data position
    let m ← ProverCommit.opening mo position
    some (⟨position,d,m⟩ : BaseCol)) g positions (fun j hj => by
      rw [towerBase_open_from_view lr H tags s (Or.inl hrole) hrows D c.2.2 u saltData data hc F j (hlt j hj)]
      rw [towerBase_open_from_view lr H tags (s.withRole .baseMask) (Or.inr rfl) hrows c.1 c.2.1 []
        saltMask mo hmo FM j (hlt j hj)]
      rfl)
  rw [hcols] at hmap
  have hpc := Option.some.inj hmap
  have hpv : p.cols = List.ofFn (fun i : Fin s.checks => g (idx i).val) := by
    rw [hpc,← hvalues,List.map_ofFn]
    rfl
  refine ⟨mo,lam,tLam,idx,tIdx,hmo,hl,?_,?_⟩
  · rw [← towerBase_response_words,← towerBase_response_words]
    exact hi.trans (congrArg some (congrArg (fun ps => (ps,tIdx)) hvalues.symm))
  unfold towerBaseProofOfView
  change baseCoreOfView mo.root (List.ofFn (fun i => g (idx i).val)) _ = p
  rw [← hpv,towerBase_core_native]
  exact hp.symm

/-- Component non-vacuity combines a real successful native BASE sender with
the reconstruction law; the enclosing deployed tower is not asserted here. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises changed := changed = false
  honestAccepts changed := baseFixture changed = some (2,1) ∧
    ∀ (w D : Fin 2 → shdP_K) (c : ZK60.B6b.BaseCoins shdP_K 2 1) (lam : Fp2),
      baseCoreOfView (zeroDig) []
        (ZK60.B6b.baseView (fun _ : Fin 8 => 1) (fun _ : Fin 1 => (0 : Fin 8)) w (lam.toK shdP_U) D c) =
        ⟨zeroDig, dot (idealExtWords w) (idealExtWords c.1),
          List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords D) (idealExtWords c.1),
          List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) (idealExtWords c.2.2) (idealExtWords c.2.1), []⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨false,rfl,ProverTower.baseLine_fixture.1,fun w D c lam => towerBase_core_native _ _ w D c lam zeroDig []⟩

/-- A one-scalar perturbation of the existing retained BASE view. -/
noncomputable def towerBaseViewFixture (changed : Bool) : TowerBaseView 2 1 1 :=
  (if changed then 1 else 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0)

/-- The native false-target run rejects, and changing a retained scalar changes
the COMPLETE reconstructed BASE packet, with every other input fixed. -/
theorem nonVacuity_discriminates : baseFixture true = none ∧
    towerBaseProofOfView (fun _ : Fin 1 => 0) zeroDig 3 3 [] [] (fun _ => zeroDig) (fun _ => zeroDig)
        (towerBaseViewFixture false) ≠
      towerBaseProofOfView (fun _ : Fin 1 => 0) zeroDig 3 3 [] [] (fun _ => zeroDig) (fun _ => zeroDig)
        (towerBaseViewFixture true) := by
  refine ⟨ProverTower.baseLine_fixture.2,?_⟩
  intro he
  have h := congrArg (fun p : BaseP => p.maskTarget.toK shdP_U) he
  change (ofK shdP_U shdP_hbij (0 : shdP_K)).toK shdP_U = (ofK shdP_U shdP_hbij (1 : shdP_K)).toK shdP_U at h
  rw [toK_ofK,toK_ofK] at h
  exact zero_ne_one h

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase
