/-
The installed endpoint openers' laws (review note N1, route (b): from what the honest openers emit).

`OpeningBackends.endpointFrom` is the installed IN-C / OUT-C opening backend: `maskFrom` (the honest `M` opener
`HonestOpen.bMask`, behind a guard comparing the committed `M` root) and `pcsFrom` (the honest table opener
`HonestOpen.bOpen`, behind a guard comparing the committed table root and the rate). Here, for every successful call:
1. `maskFrom_laws`: the opening's words are canonical (`MaskCanon`), it has the mask geometry's counts and lengths,
   its paths pass the depth pre-check, and its first column authenticates to the root it was asked to open
   (`InWire.FirstColRoot`): the guard fixes that root to the honest tree's, and the honest path climbs to it.
2. `pcsFrom_laws`: the same for a table opening (`HidingCanon`, `HidingShape` at the stage `Dim`, the path pre-check,
   `FirstColRoot`), for tables whose columns are canonical and as long as the table has rows (DATA premises on the
   witness tables, not on any output), with at least one opened column.
3. `openMAH_cuts`: the honest producer's `OwnedEndpoints.openM_A_H` is the three opener calls and the producer's own
   `check` calls in sequence (the `check` results are what the producer evaluates on its own claims: route (a) of the
   ruling applies to them only).
No premise is taken from a verifier accepting anything.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OpeningBackends
import ZK60Formal.Lib.SegmentRun.JHonest.InWire

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OpenerLaws

open ZK60.Exec ZK60.Exec.StageV
open ZK60.HonestOpen (Table MTable rootOf mTab mCol bOpen bMask pathOf ofOCol ofOZ ofMO pcsProve maskProve)
open ZK60.Circuit (GF)

variable (H : HIn → Dig) (tag : MTag)

/-! ## 1. Honest columns climb to the honest root -/

/-- Columns opened honestly at in-range indices: the first authenticates to the honest root. -/
theorem firstColRoot_honest (depth : ℕ) (T : Table) (idx : List ℕ) (hne : idx ≠ [])
    (hlt : ∀ j ∈ idx, j < 2 ^ depth) :
    InWire.FirstColRoot H tag depth
      ((idx.map (fun j => ((j, T.cols j, T.salts j, pathOf H tag depth T j) : OCol))).map ofOCol)
      (rootOf H tag depth T) := by
  match idx, hne with
  | j :: js, _ =>
    have hj : j < 2 ^ depth := hlt j List.mem_cons_self
    refine ⟨ofOCol (j, T.cols j, T.salts j, pathOf H tag depth T j), _, rfl, hj, ?_⟩
    have hv := ZK60.HonestOpen.verifyPath_honest H tag depth T j hj
    unfold verifyPath at hv
    exact of_decide_eq_true hv

/-! ## 2. The `M` opener -/

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- A successful `maskFrom` is the honest `M` opening at the honest root. -/
theorem maskFrom_ok (S : ℕ) (M : MTable) (root : Dig) (fs : List Block.MaskFunctional) (t : Tr)
    (m : Block.MaskOpening) (h : OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m) :
    OpeningBackends.maskRootOf H tag S M = root ∧ m = (bMask H tag U hbij M S fs t).1 := by
  unfold OpeningBackends.maskFrom at h
  split at h
  · cases h
  · rename_i hr
    exact ⟨not_not.mp hr, (Except.ok.inj h).symm⟩

/-- **The `M` opener's laws**: canonical words, the mask geometry's counts and lengths, the depth pre-check, and the
first column authenticating to the root it was asked to open. -/
theorem maskFrom_laws (S : ℕ) (M : MTable) (root : Dig) (fs : List Block.MaskFunctional) (t : Tr)
    (m : Block.MaskOpening) (h : OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m) :
    Block.MaskCanon m
      ∧ (m.q.length = Block.W16R2.maskVec ∧ m.prox.length = Block.W16R2.maskVec
          ∧ m.columns.length = Block.W16R2.maskQ
          ∧ ∀ col ∈ m.columns, col.j < Block.W16R2.maskDom ∧ col.col.length = 2 * S + 4
              ∧ col.path.length = Block.W16R2.maskPath)
      ∧ (∀ (what : String) (i : ℕ), Block.pathsDepth what Block.W16R2.maskPath i m.columns = .ok ())
      ∧ InWire.FirstColRoot H tag Block.W16R2.maskPath m.columns root := by
  obtain ⟨hroot, rfl⟩ := maskFrom_ok H tag U hbij S M root fs t m h
  obtain ⟨h1, h2, h3, h4⟩ := ZK60.HonestOpen.bMask_shape H tag U hbij M S fs t
  refine ⟨ZK60.HonestOpen.bMask_canon H tag U hbij M S fs t, ⟨h1, h2, h3, h4⟩,
    fun what i => ZK60.HonestOpen.bMask_pathsDepth H tag U hbij what M S fs t i, ?_⟩
  obtain ⟨idx, t3, -, hlen, hlt, hop⟩ := ZK60.HonestOpen.maskProve_eq H tag U hbij (rootFp 9) (rootFp 12)
    M S (fs.map toMF) t
  rw [← hroot, ZK60.HonestOpen.bMask_fst, hop]
  have hne : idx ≠ [] := by
    intro he
    rw [he] at hlen
    exact absurd hlen (by decide)
  exact firstColRoot_honest H tag 12 (mTab S (cosetPt (rootFp 12)) M) idx hne
    (fun j hj => lt_of_lt_of_eq (hlt j hj) (by decide))

end Mask

/-! ## 3. The table opener -/

/-- The rate parameters `pcsFrom` opens with (its private `CommitShape.prm`, spelled out). -/
def shapePrm (g : OpeningBackends.CommitShape) : PcsPrm := ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩

theorem shapePrm_nn (g : OpeningBackends.CommitShape) (hle : g.logN ≤ g.depth) :
    (shapePrm g).nn = 2 ^ g.depth := by
  show 2 ^ g.logN * 2 ^ (g.depth - g.logN) = 2 ^ g.depth
  rw [← pow_add, Nat.add_sub_cancel' hle]

/-- A successful `pcsFrom` is the honest table opening at the honest root and a rate the tree carries. -/
theorem pcsFrom_ok (g : OpeningBackends.CommitShape) (T : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk) (h : OpeningBackends.pcsFrom H tag g T root cs t = .ok o) :
    g.logN ≤ g.depth ∧ rootOf H tag g.depth T = root ∧ o = (bOpen H tag (shapePrm g) g.depth T cs t).1 := by
  unfold OpeningBackends.pcsFrom at h
  split at h
  · cases h
  · rename_i hn
    simp only [not_or, not_lt, not_not] at hn
    exact ⟨hn.1, hn.2, (Except.ok.inj h).symm⟩

/-- **The table opener's laws** at a stage `Dim` `d` whose counts are the commit shape's: canonical words (for
canonical columns), `HidingShape` with the claims' group count and the table's row count (for columns as long as the
table has rows), the depth pre-check, and the first column authenticating to the root it was asked to open. -/
theorem pcsFrom_laws (g : OpeningBackends.CommitShape) (d : Block.Dim)
    (hd : d = ⟨g.checks, 2 ^ g.logN + g.checks, 2 ^ g.depth, g.depth⟩) (hQ : 0 < g.checks)
    (T : Table) (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hlen : ∀ j, (T.cols j).length = T.rows.length)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk) (h : OpeningBackends.pcsFrom H tag g T root cs t = .ok o) :
    Block.HidingCanon o
      ∧ Block.HidingShape d (groupZclaims (cs.map toZClaim) T.rows.length g.logN).length T.rows.length o
      ∧ (∀ (what : String) (i : ℕ), Block.pathsDepth what g.depth i o.columns = .ok ())
      ∧ InWire.FirstColRoot H tag g.depth o.columns root := by
  obtain ⟨hle, hroot, rfl⟩ := pcsFrom_ok H tag g T root cs t o h
  have hnn := shapePrm_nn g hle
  obtain ⟨s1, s2, s3, s4, s5⟩ := ZK60.HonestOpen.bOpen_shape H tag (shapePrm g) g.depth hnn hQ T hlen cs t
  subst hd
  refine ⟨ZK60.HonestOpen.bOpen_canon H tag (shapePrm g) g.depth hnn hQ T hcan cs t,
    ⟨s1, s2, s3, s4, fun c hc => ?_⟩,
    fun what i => ZK60.HonestOpen.bOpen_pathsDepth H tag what (shapePrm g) g.depth hnn hQ T cs t i, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := s5 c hc
    exact ⟨lt_of_lt_of_eq a1 hnn, a2, a3⟩
  · obtain ⟨idx, t3, -, hl, hlt, hop⟩ := ZK60.HonestOpen.pcsProve_eq H tag (shapePrm g) g.depth hnn hQ T
      (cs.map toZClaim) t
    have hfst : (bOpen H tag (shapePrm g) g.depth T cs t).1
        = ofOZ (pcsProve H tag (shapePrm g) g.depth T (cs.map toZClaim) t).1 := rfl
    rw [← hroot, hfst, hop]
    have hne : idx ≠ [] := by
      intro he
      rw [he] at hl
      exact absurd hl (by show ¬ (0 = g.checks); omega)
    exact firstColRoot_honest H tag g.depth T idx hne (fun j hj => lt_of_lt_of_eq (hlt j hj) hnn)

/-! ## 4. The producer's opening sequence -/

/-- `openM_A_H`'s successful run: the `M` opener, the producer's own `check` of `A`'s claims, the `A` opener, the
producer's own `check` of `H`'s claims and the `H` opener, each on the transcript the previous verifier call returned,
and the producer's functional count. -/
theorem openMAH_cuts (D : OwnedEndpoints.LocalOpenings)
    (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (n : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) (x : OwnedEndpoints.Opened)
    (h : OwnedEndpoints.openM_A_H D check verifyM verifyPCS head n outStage logup st = .ok x) :
    (st.acc.fs ++ st.acc.hostFs).length = n
      ∧ D.m head.m (st.acc.fs ++ st.acc.hostFs) st.tr = .ok x.maskProof
      ∧ check .a st.acc.claims.a x.afterM = .ok ()
      ∧ D.a head.a st.acc.claims.a x.afterM = .ok x.aProof
      ∧ check .h (st.acc.claims.h ++ [logup]) x.afterA = .ok ()
      ∧ D.h head.draws head.h (st.acc.claims.h ++ [logup]) x.afterA = .ok x.hProof := by
  unfold OwnedEndpoints.openM_A_H at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨m, hm, afterM, hvm, h⟩ := h
    split at h
    · cases h
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
      obtain ⟨u1, hc1, a, ha, afterA, hva, u2, hc2, hh, hhh, afterH, hvh, hx⟩ := h
      cases (Except.ok.inj hx)
      cases u1
      cases u2
      exact ⟨not_not.mp hn, hm, hc1, ha, hc2, hhh⟩

/-! ## Witness and negative control -/

/-- An opener guarded on the wrong root refuses (the guard is what pins `FirstColRoot`'s root). -/
theorem pcsFrom_wrongRoot (g : OpeningBackends.CommitShape) (T : Table) (root : Dig) (cs : List Block.ZClaim)
    (t : Tr) (hne : rootOf H tag g.depth T ≠ root) :
    OpeningBackends.pcsFrom H tag g T root cs t = .error "endpoint table root or rate differs" := by
  unfold OpeningBackends.pcsFrom
  simp [hne]

private def toyDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def toyHash : HIn → Dig := fun _ => toyDig 3
private def toyTable : Table := ⟨[[Fp.new 3]], fun _ => [Fp.new 11], fun _ => toyDig 13⟩
private def toyShape : OpeningBackends.CommitShape := ⟨1, 2, 1⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 0 < toyShape.checks ∧ toyShape.logN ≤ toyShape.depth
  honestAccepts _ := InWire.FirstColRoot toyHash .legacy toyShape.depth
    (([0].map (fun j => ((j, toyTable.cols j, toyTable.salts j, pathOf toyHash .legacy 2 toyTable j) : OCol))).map
      ofOCol) (rootOf toyHash .legacy 2 toyTable)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide⟩, firstColRoot_honest toyHash .legacy 2 toyTable [0] (by simp)
    (fun j hj => by simp at hj; subst hj; decide)⟩

end ZK60.Lib.SegmentRun.JHonest.OpenerLaws
