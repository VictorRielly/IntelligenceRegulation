/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), the openers: **the leaf-rule endpoint openers' laws.**

The twins of `HonestOpenFields`' shape lemmas (`bOpen_canon`, `bOpen_shape`, `bOpen_pathsDepth`, `bMask_canon`,
`bMask_shape`, `bMask_pathsDepth`) and of `OpenerLaws` (`firstColRoot_honest`, `maskFrom_laws`, `pcsFrom_laws`) at
the leaf-rule openers `LeafRuleProver.bOpenR` / `bMaskR` / `pcsFromR` / `maskFromR`. The leaf-rule opening is the v1
opening's words with the columns' paths taken in the leaf-rule tree (`OpenRJ.pcsProveR_eq`, `OpenRJ.maskProveR_eq`),
so every word and count fact is the v1 one, the path depth is `OpenRJ.pathOfR_length`, and the first column climbs to
the leaf-rule root (`OpenRJ.verifyPathR_honest`).

* `bOpenR_canon`, `bOpenR_shape`, `bOpenR_pathsDepth`, `bMaskR_canon`, `bMaskR_shape`, `bMaskR_pathsDepth`;
* `firstColRootR_honest`;
* `maskFromR_okJ`, **`maskFromR_laws`**, `pcsFromR_ok`, **`pcsFromR_laws`**.

No premise is taken from a verifier accepting anything.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy oracle, the leaf-rule `v2` opening of a one-row table at
column `0` meets `FirstColRootR lrV2` at the honest `v2` root (`firstColRootR_honest`); failure control: not at the root
`toyDig 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OpenRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InWireRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLaws

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.OpenerLawsRJ

open ZK60.Exec ZK60.Exec.StageV
open ZK60.HonestOpen (Table MTable mTab mCol ofOCol ofOZ ofMO pVecs pProx mQw mPw pathsDepth_ofOCol)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR pcsProveR maskProveR bOpenR bMaskR pcsFromR
  maskFromR maskRootOfR)
open ZK60.Lib.SegmentRun.JHonest.OpenRJ (pathOfR_length verifyPathR_honest pcsProveR_eq maskProveR_eq)
open ZK60.Lib.SegmentRun.JHonest.InWireRJ (FirstColRootR)
open ZK60.Lib.SegmentRun.JHonest.OpenerLaws (shapePrm shapePrm_nn)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-! ## 1. The honest leaf-rule opening's words, counts and paths -/

/-- **The honest leaf-rule opening's words are canonical** (twin of `bOpen_canon`). -/
theorem bOpenR_canon (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (T : Table)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (cl : List Block.ZClaim) (t : Tr) :
    Block.HidingCanon (bOpenR lr H tag prm depth T cl t).1 := by
  obtain ⟨h1, h2, -⟩ := ZK60.HonestOpen.pcsProve_canon H tag prm depth hnn hnQ T hcan (cl.map toZClaim) t
  obtain ⟨idx, t3, -, -, -, hop, hopR⟩ := pcsProveR_eq lr H tag prm depth hnn hnQ T (cl.map toZClaim) t
  rw [hop] at h1 h2
  show Block.HidingCanon (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1)
  rw [hopR]
  refine ⟨h1, h2, fun c hc => ?_⟩
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc'
  exact hcan j

/-- **The honest leaf-rule opening's shape** (twin of `bOpen_shape`). -/
theorem bOpenR_shape (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (T : Table)
    (hlen : ∀ j, (T.cols j).length = T.rows.length) (cl : List Block.ZClaim) (t : Tr) :
    (bOpenR lr H tag prm depth T cl t).1.groupVecs.length
        = (groupZclaims (cl.map toZClaim) T.rows.length prm.logCols).length
      ∧ (∀ v ∈ (bOpenR lr H tag prm depth T cl t).1.groupVecs, v.length = prm.n + prm.qPad)
      ∧ (bOpenR lr H tag prm depth T cl t).1.proxVec.length = prm.n + prm.qPad
      ∧ (bOpenR lr H tag prm depth T cl t).1.columns.length = prm.nQ
      ∧ ∀ c ∈ (bOpenR lr H tag prm depth T cl t).1.columns,
          c.j < prm.nn ∧ c.col.length = T.rows.length ∧ c.path.length = depth := by
  obtain ⟨h1, h2, h3, -, -⟩ := ZK60.HonestOpen.pcsProve_shape H tag prm depth hnn hnQ T (cl.map toZClaim) t
  obtain ⟨idx, t3, -, hl, hlt, hop, hopR⟩ := pcsProveR_eq lr H tag prm depth hnn hnQ T (cl.map toZClaim) t
  rw [hop] at h1 h2 h3
  show (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).groupVecs.length = _
    ∧ (∀ v ∈ (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).groupVecs, v.length = prm.n + prm.qPad)
    ∧ (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).proxVec.length = prm.n + prm.qPad
    ∧ (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).columns.length = prm.nQ
    ∧ ∀ c ∈ (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).columns,
        c.j < prm.nn ∧ c.col.length = T.rows.length ∧ c.path.length = depth
  rw [hopR]
  refine ⟨h1, h2, h3, ?_, fun c hc => ?_⟩
  · show ((idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).map ofOCol).length
      = prm.nQ
    rw [List.length_map, List.length_map, hl]
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc'
    exact ⟨hlt j hj, hlen j, pathOfR_length lr H tag depth T j⟩

/-- **The honest leaf-rule opening's paths pass the depth pre-check** (twin of `bOpen_pathsDepth`). -/
theorem bOpenR_pathsDepth (what : String) (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (T : Table) (cl : List Block.ZClaim) (t : Tr) (i : ℕ) :
    Block.pathsDepth what depth i (bOpenR lr H tag prm depth T cl t).1.columns = .ok () := by
  obtain ⟨idx, t3, -, -, -, -, hopR⟩ := pcsProveR_eq lr H tag prm depth hnn hnQ T (cl.map toZClaim) t
  show Block.pathsDepth what depth i (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1).columns = .ok ()
  rw [hopR]
  refine pathsDepth_ofOCol what depth _ i (fun c hc => ?_)
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
  exact pathOfR_length lr H tag depth T j

section MaskShape

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The honest leaf-rule `M` opening on the wire types is the wire form of the leaf-rule opening. -/
theorem bMaskR_fst (M : MTable) (S : ℕ) (fs : List Block.MaskFunctional) (t : Tr) :
    (bMaskR lr H tag U hbij M S fs t).1
      = ofMO (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t).1 := rfl

/-- **The honest leaf-rule `M` opening's words, counts and paths** (twins of `bMask_canon`, `bMask_shape`,
`bMask_pathsDepth` in one). -/
theorem bMaskR_laws (M : MTable) (S : ℕ) (fs : List Block.MaskFunctional) (t : Tr) :
    Block.MaskCanon (bMaskR lr H tag U hbij M S fs t).1
      ∧ ((bMaskR lr H tag U hbij M S fs t).1.q.length = 2 * mMsg
        ∧ (bMaskR lr H tag U hbij M S fs t).1.prox.length = 2 * mMsg
        ∧ (bMaskR lr H tag U hbij M S fs t).1.columns.length = mQ
        ∧ ∀ c ∈ (bMaskR lr H tag U hbij M S fs t).1.columns,
            c.j < mDom ∧ c.col.length = 2 * S + 4 ∧ c.path.length = 12)
      ∧ ∀ (what : String) (i : ℕ), Block.pathsDepth what 12 i (bMaskR lr H tag U hbij M S fs t).1.columns = .ok () := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := ZK60.HonestOpen.maskProve_shape H tag U hbij (rootFp 9) (rootFp 12) M S
    (fs.map toMF) t
  obtain ⟨idx, t3, hl, hlt, hop, hopR⟩ := maskProveR_eq lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t
  rw [hop] at h1 h2 h3 h4
  rw [bMaskR_fst, hopR]
  have hcol : ∀ c ∈ idx.map (fun j => ((j, mCol S (cosetPt (rootFp 12)) M j, M.salts j,
      pathOfR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M) j) : OCol)),
      c.1 < mDom ∧ c.2.1.length = 2 * S + 4 ∧ (∀ x ∈ c.2.1, x.Canon) ∧ c.2.2.2.length = 12 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    exact ⟨hlt j hj, ZK60.HonestOpen.mCol_length S _ M j, ZK60.HonestOpen.mCol_canon S _ M j,
      pathOfR_length lr H tag 12 _ j⟩
  refine ⟨ZK60.HonestOpen.ofMO_canon _ h2 h4 (fun c hc => (hcol c hc).2.2.1),
    ZK60.HonestOpen.ofMO_shape _ (2 * mMsg) mQ mDom (2 * S + 4) 12 h1 h3 (by rw [List.length_map, hl])
      (fun c hc => ⟨(hcol c hc).1, (hcol c hc).2.1, (hcol c hc).2.2.2⟩),
    fun what i => pathsDepth_ofOCol what 12 _ i (fun c hc => (hcol c hc).2.2.2)⟩

end MaskShape

/-! ## 2. The first honest column climbs to the leaf-rule root -/

/-- Columns opened honestly in the leaf-rule tree at in-range indices: the first authenticates to the leaf-rule root
(twin of `OpenerLaws.firstColRoot_honest`). -/
theorem firstColRootR_honest (depth : ℕ) (T : Table) (idx : List ℕ) (hne : idx ≠ [])
    (hlt : ∀ j ∈ idx, j < 2 ^ depth) :
    FirstColRootR lr H tag depth
      ((idx.map (fun j => ((j, T.cols j, T.salts j, pathOfR lr H tag depth T j) : OCol))).map ofOCol)
      (rootOfR lr H tag depth T) := by
  match idx, hne with
  | j :: js, _ =>
    have hj : j < 2 ^ depth := hlt j List.mem_cons_self
    refine ⟨ofOCol (j, T.cols j, T.salts j, pathOfR lr H tag depth T j), _, rfl, hj, ?_⟩
    have hv := verifyPathR_honest lr H tag depth T j hj
    unfold verifyPath at hv
    exact of_decide_eq_true hv

/-! ## 3. The `M` opener -/

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- A successful `maskFromR lr` is the honest leaf-rule `M` opening at the honest leaf-rule root. -/
theorem maskFromR_okJ (S : ℕ) (M : MTable) (root : Dig) (fs : List Block.MaskFunctional) (t : Tr)
    (m : Block.MaskOpening) (h : maskFromR lr H tag U hbij S M root fs t = .ok m) :
    maskRootOfR lr H tag S M = root ∧ m = (bMaskR lr H tag U hbij M S fs t).1 := by
  unfold maskFromR at h
  split at h
  · cases h
  · rename_i hr
    exact ⟨not_not.mp hr, (Except.ok.inj h).symm⟩

/-- **The leaf-rule `M` opener's laws** (twin of `OpenerLaws.maskFrom_laws`). -/
theorem maskFromR_laws (S : ℕ) (M : MTable) (root : Dig) (fs : List Block.MaskFunctional) (t : Tr)
    (m : Block.MaskOpening) (h : maskFromR lr H tag U hbij S M root fs t = .ok m) :
    Block.MaskCanon m
      ∧ (m.q.length = Block.W16R2.maskVec ∧ m.prox.length = Block.W16R2.maskVec
          ∧ m.columns.length = Block.W16R2.maskQ
          ∧ ∀ col ∈ m.columns, col.j < Block.W16R2.maskDom ∧ col.col.length = 2 * S + 4
              ∧ col.path.length = Block.W16R2.maskPath)
      ∧ (∀ (what : String) (i : ℕ), Block.pathsDepth what Block.W16R2.maskPath i m.columns = .ok ())
      ∧ FirstColRootR lr H tag Block.W16R2.maskPath m.columns root := by
  obtain ⟨hroot, rfl⟩ := maskFromR_okJ lr H tag U hbij S M root fs t m h
  obtain ⟨hc, ⟨h1, h2, h3, h4⟩, hp⟩ := bMaskR_laws lr H tag U hbij M S fs t
  refine ⟨hc, ⟨h1, h2, h3, h4⟩, hp, ?_⟩
  obtain ⟨idx, t3, hlen, hlt, -, hopR⟩ := maskProveR_eq lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t
  rw [← hroot, bMaskR_fst, hopR]
  have hne : idx ≠ [] := by
    intro he
    rw [he] at hlen
    exact absurd hlen (by decide)
  exact firstColRootR_honest lr H tag 12 (mTab S (cosetPt (rootFp 12)) M) idx hne
    (fun j hj => lt_of_lt_of_eq (hlt j hj) (by decide))

end Mask

/-! ## 4. The table opener -/

/-- A successful `pcsFromR lr` is the honest leaf-rule table opening at the honest leaf-rule root. -/
theorem pcsFromR_ok (g : OpeningBackends.CommitShape) (T : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk) (h : pcsFromR lr H tag g T root cs t = .ok o) :
    g.logN ≤ g.depth ∧ rootOfR lr H tag g.depth T = root ∧ o = (bOpenR lr H tag (shapePrm g) g.depth T cs t).1 := by
  unfold pcsFromR at h
  split at h
  · cases h
  · rename_i hn
    simp only [not_or, not_lt, not_not] at hn
    exact ⟨hn.1, hn.2, (Except.ok.inj h).symm⟩

/-- **The leaf-rule table opener's laws** (twin of `OpenerLaws.pcsFrom_laws`). -/
theorem pcsFromR_laws (g : OpeningBackends.CommitShape) (d : Block.Dim)
    (hd : d = ⟨g.checks, 2 ^ g.logN + g.checks, 2 ^ g.depth, g.depth⟩) (hQ : 0 < g.checks)
    (T : Table) (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hlen : ∀ j, (T.cols j).length = T.rows.length)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk) (h : pcsFromR lr H tag g T root cs t = .ok o) :
    Block.HidingCanon o
      ∧ Block.HidingShape d (groupZclaims (cs.map toZClaim) T.rows.length g.logN).length T.rows.length o
      ∧ (∀ (what : String) (i : ℕ), Block.pathsDepth what g.depth i o.columns = .ok ())
      ∧ FirstColRootR lr H tag g.depth o.columns root := by
  obtain ⟨hle, hroot, rfl⟩ := pcsFromR_ok lr H tag g T root cs t o h
  have hnn := shapePrm_nn g hle
  obtain ⟨s1, s2, s3, s4, s5⟩ := bOpenR_shape lr H tag (shapePrm g) g.depth hnn hQ T hlen cs t
  subst hd
  refine ⟨bOpenR_canon lr H tag (shapePrm g) g.depth hnn hQ T hcan cs t,
    ⟨s1, s2, s3, s4, fun c hc => ?_⟩,
    fun what i => bOpenR_pathsDepth lr H tag what (shapePrm g) g.depth hnn hQ T cs t i, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := s5 c hc
    exact ⟨lt_of_lt_of_eq a1 hnn, a2, a3⟩
  · obtain ⟨idx, t3, -, hl, hlt, -, hopR⟩ := pcsProveR_eq lr H tag (shapePrm g) g.depth hnn hQ T
      (cs.map toZClaim) t
    have hfst : (bOpenR lr H tag (shapePrm g) g.depth T cs t).1
        = ofOZ (pcsProveR lr H tag (shapePrm g) g.depth T (cs.map toZClaim) t).1 := rfl
    rw [← hroot, hfst, hopR]
    have hne : idx ≠ [] := by
      intro he
      rw [he] at hl
      exact absurd hl (by show ¬ (0 = g.checks); omega)
    exact firstColRootR_honest lr H tag g.depth T idx hne (fun j hj => lt_of_lt_of_eq (hlt j hj) hnn)

/-! ## Non-vacuity -/

/-- A one-row table: every column `[0]`, every salt `toyDig 1`. -/
def fxTab : Table := ⟨[[Fp.zero]], fun _ => [Fp.zero], fun _ => toyDig 1⟩

/-- Non-vacuity. Fixture: a table; premise: it is `fxTab`; conclusion: the honest `v2` opening of column `0` in the
depth-`1` tree meets `FirstColRootR lrV2` at the honest `v2` root (`firstColRootR_honest`), and (failure control) not
at the root `toyDig 0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table
  premises T := T = fxTab
  honestAccepts T :=
    FirstColRootR lrV2 toyH MTag.legacy 1
        (([0].map (fun j => ((j, T.cols j, T.salts j, pathOfR lrV2 toyH MTag.legacy 1 T j) : OCol))).map ofOCol)
        (rootOfR lrV2 toyH MTag.legacy 1 T)
      ∧ ¬ FirstColRootR lrV2 toyH MTag.legacy 1
        (([0].map (fun j => ((j, T.cols j, T.salts j, pathOfR lrV2 toyH MTag.legacy 1 T j) : OCol))).map ofOCol)
        (toyDig 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxTab, rfl, firstColRootR_honest lrV2 toyH MTag.legacy 1 fxTab [0] (by simp)
    (fun j hj => by simp at hj; subst hj; decide), ?_⟩
  rintro ⟨c, cs, hc, -, hroot⟩
  obtain ⟨rfl, -⟩ := List.cons.inj hc
  revert hroot
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.OpenerLawsRJ
