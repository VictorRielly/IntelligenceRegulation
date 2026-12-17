/-
Order b1 (a) of the J8 lane record (FINDING 12 ruling (a)): **the honest openings are accepted at any leaf rule.**

The twins of `HonestOpen.pcsVerify_of_prove`, `HonestOpen.maskVerify_of_prove` and of the field lemmas of
`HonestOpenFields` (`pcsAt_of_prove`, `pcsField_of_prove`, `maskField_of_prove`) at the leaf-rule openers
`LeafRuleProver.pcsProveR` / `maskProveR` / `bOpenR` / `bMaskR` and verifiers `LeafRuleExec.pcsVerifyR` /
`maskVerifyR` / `pcsAtR` / `pcsFieldR` / `maskFieldR`. No step goes through the prover's own opening check
(`checkOpening`): acceptance is proved from the verifier's conjunction (`PcsOkLJ.pcsVerifyR_ok_iff`,
`RtIncLJ.maskVerifyR_ok_iff`).

The leaf rule enters only the column's Merkle leaf. Every other conjunct of the leaf-rule verifier is the v1
verifier's on the same words (the clear vectors, the proximity vector, the sampled indices and the column values are
the v1 prover's), so each is read off the v1 completeness (`pcsVerify_ok_iff` / `maskVerify_ok_iff` of the v1 honest
opening); the leaf-rule Merkle conjunct is `verifyPathR_honest` (the honest path of the leaf-rule tree climbs to its
root), and the path depth is `pathOfR_length`.

* `pathOfR_length`, **`verifyPathR_honest`**;
* `pcsProveR_eq`, **`pcsVerifyR_of_prove`**;
* `maskProveR_eq`, **`maskVerifyR_of_prove`**;
* **`pcsAtR_of_prove`**, **`pcsFieldR_of_prove`**, **`maskFieldR_of_prove`** (the stage `A`/`H`/token/`B` checks, the
  W16R2 block field and the `M` field, each returning the prover's transcript at every oracle and transcript).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy oracle, a two-leaf v2 table's honest path of column `1`
verifies against its v2 root (`verifyPathR_honest`); failure control: the same path does not verify against the root
`toyDig 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.OpenRJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.Circuit (gP GF)
open ZK60.HonestOpen
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR pcsVerifyR maskVerifyR pcsAtR pcsFieldR
  maskFieldR w16r2OpenCheckR w16r2MCheckR toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (leafAtR rootOfR pathOfR pcsProveR maskProveR bOpenR bMaskR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ (PcsOkL ColOkL pcsVerifyR_ok_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL MColOkL maskVerifyR_ok_iff)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The honest leaf-rule tree -/

section Tree

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

theorem pathOfR_length (depth : ℕ) (T : Table) (j : ℕ) : (pathOfR lr H tag depth T j).length = depth :=
  ZK60.Complete.treePath_length (merkleEnc tag) H depth _ j

/-- **The honest leaf-rule path verifies** against the honest leaf-rule root, from the column's leaf-rule leaf (twin
of `HonestOpen.verifyPath_honest`). -/
theorem verifyPathR_honest (depth : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth) :
    verifyPath H tag (rootOfR lr H tag depth T) j (colLeafR lr H tag (T.cols j) (T.salts j))
      (pathOfR lr H tag depth T j) = true := by
  unfold verifyPath
  rw [decide_eq_true_eq, foldPath_eq_climb]
  exact ZK60.Complete.climb_treePath (merkleEnc tag) H depth (leafAtR lr H tag T) j hj

end Tree

/-! ## 2. The PCS opening -/

section Pcs

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-- **What the honest leaf-rule PCS prover returns** (twin of `pcsProve_eq`): the v1 prover's indices and
transcript, the v1 clear vectors, and the columns with their leaf-rule paths. -/
theorem pcsProveR_eq (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (T : Table)
    (claims : List ZClaim) (t : Tr) :
    ∃ idx t3, (pT2 H prm T claims t).challengeIndices H prm.nQ prm.nn = some (idx, t3) ∧ idx.length = prm.nQ
      ∧ (∀ x ∈ idx, x < prm.nn)
      ∧ pcsProve H tag prm depth T claims t
        = (⟨pVecs H prm T claims t, pProx H prm T claims t,
            idx.map (fun j => (j, T.cols j, T.salts j, pathOf H tag depth T j))⟩, t3)
      ∧ pcsProveR lr H tag prm depth T claims t
        = (⟨pVecs H prm T claims t, pProx H prm T claims t,
            idx.map (fun j => (j, T.cols j, T.salts j, pathOfR lr H tag depth T j))⟩, t3) := by
  obtain ⟨idx, t3, hidx, hlen, hlt, hop⟩ := pcsProve_eq H tag prm depth hnn hnQ T claims t
  have hpi : pIdx H prm T claims t = (idx, t3) := by
    unfold pIdx
    rw [hidx]
    rfl
  refine ⟨idx, t3, hidx, hlen, hlt, hop, ?_⟩
  unfold pcsProveR
  rw [hpi]

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **The leaf-rule opening verifier accepts the honest leaf-rule opening** (twin of `pcsVerify_of_prove`): for an
honest table, true claims, a tree of `2^depth = nn` leaves and at least one sampled column, at EVERY oracle and from
EVERY transcript, `pcsVerifyR lr` returns the prover's transcript. -/
theorem pcsVerifyR_of_prove (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (hev : ∀ x vs, (ev x vs).length = vs.length) (R : RowForm K prm.n) (hspec : ColEncSpec U R prm.qPad pt ev)
    (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (hq : prm.nQ ≤ prm.qPad) (T : Table)
    (hcols : ColsHonest U R prm.qPad pt prm.nn T) (claims : List ZClaim)
    (htrue : ∀ c ∈ claims, ClaimTrue U prm.n prm.logCols T.rows c) (t : Tr) :
    pcsVerifyR lr H tag prm pt ev (rootOfR lr H tag depth T) T.rows.length prm.logCols claims
        (pcsProveR lr H tag prm depth T claims t).1 t
      = .ok (pcsProveR lr H tag prm depth T claims t).2 := by
  have hv1 := (pcsVerify_ok_iff H tag prm pt ev hev _ _ _ _ _ t _).mp
    (pcsVerify_of_prove H tag U hU prm pt ev hev R hspec depth hnn hnQ hq T hcols claims htrue t)
  obtain ⟨idx, t3, -, -, hlt, hop, hopR⟩ := pcsProveR_eq lr H tag prm depth hnn hnQ T claims t
  rw [hop] at hv1
  rw [hopR, pcsVerifyR_ok_iff lr H tag prm pt ev hev]
  obtain ⟨h1, h2, -, h4, h5, h6, idx', hidx', h7, h8⟩ := hv1
  refine ⟨h1, h2, ?_, h4, h5, h6, idx', hidx', ?_, ?_⟩
  · intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
    show (pathOfR lr H tag depth T j).length = Nat.log2 prm.nn
    rw [hnn, Nat.log2_two_pow]
    exact pathOfR_length lr H tag depth T j
  · show (idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).length = idx'.length
    rw [List.length_map]
    have h7' : (idx.map (fun j => ((j, T.cols j, T.salts j, pathOf H tag depth T j) : OCol))).length
        = idx'.length := h7
    rwa [List.length_map] at h7'
  · intro k hk
    have hk' : k < idx.length := by
      have : k < (idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).length := hk
      rwa [List.length_map] at this
    have hk1 : k < (idx.map (fun j => ((j, T.cols j, T.salts j, pathOf H tag depth T j) : OCol))).length := by
      rw [List.length_map]
      exact hk'
    have hc1 : (idx.map (fun j => ((j, T.cols j, T.salts j, pathOf H tag depth T j) : OCol))).getD k
        (0, [], zeroDig, []) = (idx.getD k 0, T.cols (idx.getD k 0), T.salts (idx.getD k 0),
          pathOf H tag depth T (idx.getD k 0)) :=
      getD_map_lt' _ idx k hk' 0 _
    have hcR : (idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).getD k
        (0, [], zeroDig, []) = (idx.getD k 0, T.cols (idx.getD k 0), T.salts (idx.getD k 0),
          pathOfR lr H tag depth T (idx.getD k 0)) :=
      getD_map_lt' _ idx k hk' 0 _
    have hok := h8 k hk1
    change ColOk H tag (rootOf H tag depth T) T.rows.length _ _
      ((idx.map (fun j => ((j, T.cols j, T.salts j, pathOf H tag depth T j) : OCol))).getD k
        (0, [], zeroDig, [])) (idx'.getD k 0) at hok
    rw [hc1] at hok
    obtain ⟨ha, hb, -, hd⟩ := hok
    change ColOkL lr H tag (rootOfR lr H tag depth T) T.rows.length _ _
      ((idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).getD k
        (0, [], zeroDig, [])) (idx'.getD k 0)
    rw [hcR]
    have hj : idx.getD k 0 < 2 ^ depth := by
      rw [← hnn]
      exact hlt _ (mem_of_getD_lt idx k hk' 0)
    exact ⟨ha, hb, verifyPathR_honest lr H tag depth T (idx.getD k 0) hj, hd⟩

end Pcs

/-! ## 3. The mask opening -/

section Mask

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (ω512 ω4096 : Fp)

/-- **What the honest leaf-rule `M` prover returns** (twin of `maskProve_eq`): the v1 prover's indices, transcript and
words, and the columns with their leaf-rule paths. -/
theorem maskProveR_eq (M : MTable) (S : ℕ) (fs : List MaskFunctional) (t : Tr) :
    ∃ (idx : List ℕ) (t3 : Tr), idx.length = mQ ∧ (∀ x ∈ idx, x < mDom)
      ∧ maskProve H tag U hbij ω512 ω4096 M S fs t
        = (⟨mQw H U hbij ω512 M S fs t, mPw H U hbij ω512 M S fs t,
            idx.map (fun j => (j, mCol S (cosetPt ω4096) M j, M.salts j,
              pathOf H tag 12 (mTab S (cosetPt ω4096) M) j))⟩, t3)
      ∧ maskProveR lr H tag U hbij ω512 ω4096 M S fs t
        = (⟨mQw H U hbij ω512 M S fs t, mPw H U hbij ω512 M S fs t,
            idx.map (fun j => (j, mCol S (cosetPt ω4096) M j, M.salts j,
              pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j))⟩, t3) := by
  obtain ⟨idx, t3, hidx, hlen, hlt, hop⟩ := maskProve_eq H tag U hbij ω512 ω4096 M S fs t
  have hpi : mIdx H U hbij ω512 M S fs t = (idx, t3) := by
    unfold mIdx
    rw [hidx]
    rfl
  refine ⟨idx, t3, hlen, hlt, hop, ?_⟩
  unfold maskProveR
  rw [hpi]

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **The leaf-rule `M` verifier accepts the honest leaf-rule `M` opening** (twin of `maskVerify_of_prove`): for honest
rows and functionals TRUE of the masks, at EVERY oracle and from EVERY transcript, `maskVerifyR lr` returns the
prover's transcript. -/
theorem maskVerifyR_of_prove (h512 : IsPrimitiveRoot ω512.toGF 512) (h4096 : IsPrimitiveRoot ω4096.toGF 4096)
    (M : MTable) (S : ℕ) (hM : MHonest U (algebraMap GF K ω512.toGF) M S) (fs : List MaskFunctional)
    (htrue : ∀ i : Fin fs.length, (fs.get i).value.toK U
      = mTrue (algebraMap GF K ω512.toGF) (wtOf U fs S) (mA U M S) i) (t : Tr) :
    maskVerifyR lr H tag ω512 ω4096 (rootOfR lr H tag 12 (mTab S (cosetPt ω4096) M)) S fs
        (maskProveR lr H tag U hbij ω512 ω4096 M S fs t).1 t
      = .ok (maskProveR lr H tag U hbij ω512 ω4096 M S fs t).2 := by
  have hv1 := (maskVerify_ok_iff H tag ω512 ω4096 _ S fs _ t _).mp
    (maskVerify_of_prove H tag U hbij ω512 ω4096 hU h512 h4096 M S hM fs htrue t)
  obtain ⟨idx, t3, -, hlt, hop, hopR⟩ := maskProveR_eq lr H tag U hbij ω512 ω4096 M S fs t
  rw [hop] at hv1
  rw [hopR, maskVerifyR_ok_iff]
  obtain ⟨h1, h2, h3, idx', hidx', h7, h8⟩ := hv1
  refine ⟨h1, h2, h3, idx', hidx', ?_, ?_⟩
  · show (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
      pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).length = idx'.length
    rw [List.length_map]
    have h7' : (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
        pathOf H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).length = idx'.length := h7
    rwa [List.length_map] at h7'
  · intro k hk
    have hk' : k < idx.length := by
      have : k < (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
        pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).length := hk
      rwa [List.length_map] at this
    have hk1 : k < (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
        pathOf H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).length := by
      rw [List.length_map]
      exact hk'
    have hc1 : (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
          pathOf H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).getD k (0, [], zeroDig, [])
        = (idx.getD k 0, mCol S (cosetPt ω4096) M (idx.getD k 0), M.salts (idx.getD k 0),
          pathOf H tag 12 (mTab S (cosetPt ω4096) M) (idx.getD k 0)) :=
      getD_map_lt' _ idx k hk' 0 _
    have hcR : (idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
          pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).getD k (0, [], zeroDig, [])
        = (idx.getD k 0, mCol S (cosetPt ω4096) M (idx.getD k 0), M.salts (idx.getD k 0),
          pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) (idx.getD k 0)) :=
      getD_map_lt' _ idx k hk' 0 _
    have hok := h8 k hk1
    change MColOk H tag ω512 ω4096 (rootOf H tag 12 (mTab S (cosetPt ω4096) M)) S _ _ _ _
      ((idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
        pathOf H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).getD k (0, [], zeroDig, [])) (idx'.getD k 0) at hok
    rw [hc1] at hok
    obtain ⟨ha, hb, -, -, he, hf⟩ := hok
    change MColOkL lr H tag ω512 ω4096 (rootOfR lr H tag 12 (mTab S (cosetPt ω4096) M)) S _ _ _ _
      ((idx.map (fun j => ((j, mCol S (cosetPt ω4096) M j, M.salts j,
        pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j) : OCol))).getD k (0, [], zeroDig, [])) (idx'.getD k 0)
    rw [hcR]
    have hj : idx.getD k 0 < 2 ^ 12 := hlt _ (mem_of_getD_lt idx k hk' 0)
    exact ⟨ha, hb, pathOfR_length lr H tag 12 _ _,
      verifyPathR_honest lr H tag 12 (mTab S (cosetPt ω4096) M) (idx.getD k 0) hj, he, hf⟩

end Mask

/-! ## 4. The fields -/

section Fields

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **A stage's leaf-rule opening check accepts the honest leaf-rule opening** (twin of `pcsAt_of_prove`: `A`, `H`, the
token endpoint and `B` of IN-C and OUT-C). -/
theorem pcsAtR_of_prove (logN lr' q : ℕ) (hk : logN + lr' ≤ 31) (hq : 0 < q) (T : Table)
    (hcols : ColsHonest U (lagK logN (by omega)) q (cosetPt (rootFp (logN + lr'))) (2 ^ logN * 2 ^ lr') T)
    (cl : List Block.ZClaim) (htrue : ∀ c ∈ cl, ClaimTrue U (2 ^ logN) logN T.rows (toZClaim c)) (t : Tr) :
    pcsAtR lr tag logN lr' q H (rootOfR lr H tag (logN + lr') T) T.rows.length cl
        (bOpenR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (logN + lr') T cl t).1 t
      = .ok (bOpenR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (logN + lr') T cl t).2 := by
  show mapErr _ (pcsVerifyR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
      (colEncLag (rootFp logN) (2 ^ logN) q) (rootOfR lr H tag (logN + lr') T) T.rows.length logN (cl.map toZClaim)
      (toOZ (ofOZ (pcsProveR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (logN + lr') T (cl.map toZClaim) t).1)) t)
    = .ok (pcsProveR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (logN + lr') T (cl.map toZClaim) t).2
  rw [mapErr_ok, toOZ_ofOZ]
  exact pcsVerifyR_of_prove lr H tag U hU ⟨logN, 2 ^ lr', q, q⟩ _ _ (fun x vs => by simp [colEncLag])
    (lagK logN (by omega)) (colEnc_spec_at U logN lr' q hk) (logN + lr') (pow_add 2 logN lr').symm hq le_rfl T
    hcols (cl.map toZClaim) (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact htrue c' hc') t

include hU in
/-- **The leaf-rule W16R2 block field accepts the honest leaf-rule opening** (twin of `pcsField_of_prove`). -/
theorem pcsFieldR_of_prove (rowsOf : Block.Cm → ℕ) (cm : Block.Cm) (T : Table) (hrows : rowsOf cm = T.rows.length)
    (hcols : ColsHonest U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) T) (cl : List Block.ZClaim)
    (htrue : ∀ c ∈ cl, ClaimTrue U (2 ^ 14) 14 T.rows (toZClaim c)) (t : Tr) :
    pcsFieldR lr tag rowsOf H cm (rootOfR lr H tag 15 T) cl (bOpenR lr H tag w16r2Prm 15 T cl t).1 t
      = .ok (bOpenR lr H tag w16r2Prm 15 T cl t).2 := by
  show mapErr _ (pcsVerifyR lr H tag w16r2Prm (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280)
      (rootOfR lr H tag 15 T) (rowsOf cm) 14 (cl.map toZClaim)
      (toOZ (ofOZ (pcsProveR lr H tag w16r2Prm 15 T (cl.map toZClaim) t).1)) t)
    = .ok (pcsProveR lr H tag w16r2Prm 15 T (cl.map toZClaim) t).2
  rw [mapErr_ok, toOZ_ofOZ, hrows]
  exact pcsVerifyR_of_prove lr H tag U hU w16r2Prm _ _ w16r2_colEnc_length (lagK 14 (by norm_num))
    (w16r2_colEnc_spec U) 15 (by norm_num [PcsPrm.nn, w16r2Prm]) (by norm_num [w16r2Prm]) le_rfl T hcols
    (cl.map toZClaim) (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact htrue c' hc') t

include hU in
/-- **The leaf-rule `M` field accepts the honest leaf-rule `M` opening** (twin of `maskField_of_prove`). -/
theorem maskFieldR_of_prove (M : MTable) (S : ℕ) (hM : MHonest U (algebraMap GF K (rootFp 9).toGF) M S)
    (fs : List Block.MaskFunctional)
    (htrue : ∀ i : Fin (fs.map toMF).length, ((fs.map toMF).get i).value.toK U
      = mTrue (algebraMap GF K (rootFp 9).toGF) (wtOf U (fs.map toMF) S) (mA U M S) i) (t : Tr) :
    maskFieldR lr tag S H (rootOfR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M)) fs
        (bMaskR lr H tag U hbij M S fs t).1 t
      = .ok (bMaskR lr H tag U hbij M S fs t).2 := by
  show mapErr _ (maskVerifyR lr H tag (rootFp 9) (rootFp 12) (rootOfR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M)) S
      (fs.map toMF) (toMO (ofMO (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t).1)) t)
    = .ok (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t).2
  rw [mapErr_ok, toMO_ofMO]
  exact maskVerifyR_of_prove lr H tag U hbij (rootFp 9) (rootFp 12) hU
    (show IsPrimitiveRoot (rootFp 9).toGF 512 from rootFp_isPrimitiveRoot (by norm_num))
    (show IsPrimitiveRoot (rootFp 12).toGF 4096 from rootFp_isPrimitiveRoot (by norm_num)) M S hM (fs.map toMF)
    htrue t

end Fields

/-! ## Non-vacuity -/

/-- A two-column table: every column `[0]`, every salt `toyDig 1`, no rows. -/
def fxTab : Table := ⟨[], fun _ => [Fp.zero], fun _ => toyDig 1⟩

/-- Non-vacuity. Fixture: a table; premise: it is `fxTab`; conclusion: column `1`'s honest v2 path of the depth-`1`
tree verifies against the honest v2 root (`verifyPathR_honest`), and (failure control) not against `toyDig 0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table
  premises T := T = fxTab
  honestAccepts T :=
    verifyPath toyH MTag.legacy (rootOfR lrV2 toyH MTag.legacy 1 T) 1
        (colLeafR lrV2 toyH MTag.legacy (T.cols 1) (T.salts 1)) (pathOfR lrV2 toyH MTag.legacy 1 T 1) = true
      ∧ verifyPath toyH MTag.legacy (toyDig 0) 1
        (colLeafR lrV2 toyH MTag.legacy (T.cols 1) (T.salts 1)) (pathOfR lrV2 toyH MTag.legacy 1 T 1) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxTab, rfl, verifyPathR_honest lrV2 toyH MTag.legacy 1 fxTab 1 (by norm_num), by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.OpenRJ
