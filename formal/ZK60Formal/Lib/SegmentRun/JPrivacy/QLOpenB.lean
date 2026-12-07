/-
The shared query-log model of the honest prover, part 22: the claim count of an accepted schedule audit, and the
endpoint opening phase's budget.

* **`auditClaims_count`**: an accepted `auditClaims` (`protocol.rs` `audit_claims`) has `2·#claims ≤ #siteRows + 2`:
  every claim but the last touches exactly two reserved rows, every reserved row is touched exactly once, so the
  touched rows form a duplicate-free sublist of the reserved rows (`auditLoop_touched`, `foldl_incAt_getD`);
* `groupZclaims_len_le` (at most one opening group per claim);
* the opening check's, the stored opener's and the endpoint PCS check's budgets, closed in the geometry
  (`checkOpeningOC_bounded`, `checkOpeningOC_claims`, `pcsStoredOC_bounded`, `pcsAtOC_bounded'`);
* **`openMAHOC_bounded`**: the opening phase asks at most `openB` queries on every input and answer.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a geometry whose proximity pair is misplaced refuses every claim list
(`ncAudit_prox`), and the empty claim list passes the audit at the empty reserved-row list (`ncAudit_empty`, the
bound met with equality slack `0 ≤ 2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenAH
import ZK60Formal.LinkW16Trace
import ZK60Formal.HonestRunCover
import ZK60Formal.HonestShieldZKFixedSegs

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLOpenB

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab ofMO ofOZ pGroups)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosBd pcsProveOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC openingChallengesOC_bounded pcsAtOC pcsAtOC_bounded pcsVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC openMAHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open private claimTouched_subset_siteRows from ZK60Formal.HonestShieldZKFixedSegs

/-! ## 1. The claim count of an accepted schedule audit -/

section Audit

theorem incAt_len : ∀ (l : List ℕ) (i : ℕ), (incAt l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by rw [incAt, List.length_cons, List.length_cons, incAt_len l i]

theorem incAt_getD : ∀ (l : List ℕ) (i r : ℕ), r < l.length →
    (incAt l i).getD r 0 = l.getD r 0 + if i = r then 1 else 0
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _ => by simp [incAt]
  | _ :: _, 0, _ + 1, _ => by simp [incAt]
  | _ :: _, _ + 1, 0, _ => by simp [incAt]
  | _ :: l, i + 1, r + 1, h => by
    rw [incAt, List.getD_cons_succ, List.getD_cons_succ,
      incAt_getD l i r (by simp only [List.length_cons] at h; omega)]
    simp

theorem foldl_incAt_len : ∀ (T u : List ℕ), (T.foldl incAt u).length = u.length
  | [], _ => rfl
  | i :: T, u => by rw [List.foldl_cons, foldl_incAt_len T, incAt_len]

theorem foldl_incAt_getD : ∀ (T u : List ℕ) (r : ℕ), r < u.length →
    (T.foldl incAt u).getD r 0 = u.getD r 0 + T.count r
  | [], u, r, _ => by simp
  | i :: T, u, r, h => by
    rw [List.foldl_cons, foldl_incAt_getD T (incAt u i) r (by rw [incAt_len]; exact h), incAt_getD u i r h,
      List.count_cons]
    by_cases hir : i = r
    · subst hir
      simp only [ite_true, beq_self_eq_true]
      omega
    · have hb : (i == r) = false := beq_false_of_ne hir
      simp only [hir, hb, ite_false, Bool.false_eq_true]
      omega

theorem getD_ge (l : List ℕ) (r : ℕ) (h : l.length ≤ r) : l.getD r 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- One claim's audit: its touched rows are reserved rows, the uses are bumped at them, and it touches exactly two
rows unless it is the last claim. -/
theorem auditOne_touched (n rows prox : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ)) (nC ci : ℕ)
    (c : Block.ZClaim) (uses u1 : List ℕ) (h : auditOne n rows prox siteRows sumRows nC ci c uses = .ok u1) :
    ∃ ts : List ℕ, (∀ x ∈ ts, x ∈ siteRows) ∧ u1 = ts.foldl incAt uses ∧ (ts.length = 2 ∨ ci + 1 = nC) := by
  unfold auditOne at h
  cases hct : claimTouched n prox siteRows c with
  | error e => simp [hct, Bind.bind, Except.bind] at h
  | ok ts =>
    simp only [hct, Bind.bind, Except.bind] at h
    refine ⟨ts, claimTouched_subset_siteRows n prox siteRows c ts hct, ?_⟩
    cases his : c.parts.all (fun p => p.point.isEmpty) with
    | true =>
      cases hsrOpt : sumRows with
      | none => simp [his, hsrOpt, auditFail] at h
      | some p =>
        rcases p with ⟨u0, u1'⟩
        simp only [his, hsrOpt] at h
        by_cases hci : ci + 1 = nC
        · rw [ite_eq_left hci] at h
          by_cases hbad1 : (!ts.isEmpty ||
              !c.parts.any (fun p => decide (partLo p n ≤ u0 ∧ u0 < partHi p n) && !p.coef.isZero) ||
              !c.parts.any (fun p => decide (partLo p n ≤ u1' ∧ u1' < partHi p n) && !p.coef.isZero)) = true
          · rw [ite_eq_left hbad1] at h
            simp [auditFail] at h
          · rw [ite_eq_right hbad1] at h
            simp only [pure, Except.pure] at h
            by_cases hdet : (ZK60.Exec.Block.det (claimWeight (Nat.log2 n) c u0)
                (claimWeight (Nat.log2 n) c u1')).v = 0
            · rw [ite_eq_left hdet] at h
              simp [auditFail] at h
            · rw [ite_eq_right hdet] at h
              simp only [Except.ok.injEq] at h
              exact ⟨h.symm, Or.inr hci⟩
        · rw [ite_eq_right hci] at h
          simp [auditFail] at h
    | false =>
      simp only [his] at h
      by_cases hbad : ts.length ≠ 2 ∨ ts.getD 1 0 ≠ ts.getD 0 0 + 1 ∨ (ts.getD 0 0 - siteRows.getD 0 0) % 2 ≠ 0
      · rw [ite_eq_left hbad] at h
        simp [auditFail] at h
      · rw [ite_eq_right hbad] at h
        simp only [pure, Except.pure] at h
        by_cases hdet : (ZK60.Exec.Block.det (claimWeight (Nat.log2 n) c (ts.getD 0 0))
            (claimWeight (Nat.log2 n) c (ts.getD 1 0))).v = 0
        · rw [ite_eq_left hdet] at h
          simp [auditFail] at h
        · rw [ite_eq_right hdet] at h
          simp only [Except.ok.injEq] at h
          exact ⟨h.symm, Or.inl (by by_contra hne; exact hbad (Or.inl hne))⟩

/-- The audit loop: the uses are the start bumped at a list `T` of reserved rows, with `2·#claims ≤ |T| + 2`. -/
theorem auditLoop_touched (n rows prox : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ)) (nC : ℕ) :
    ∀ (ci : ℕ) (cs : List Block.ZClaim) (uses u : List ℕ), ci + cs.length = nC →
      auditLoop n rows prox siteRows sumRows nC ci cs uses = .ok u →
      ∃ T : List ℕ, (∀ x ∈ T, x ∈ siteRows) ∧ u = T.foldl incAt uses ∧ 2 * cs.length ≤ T.length + 2
  | _, [], uses, u, _, h => by
    simp only [auditLoop, Except.ok.injEq] at h
    subst h
    exact ⟨[], fun _ hx => absurd hx List.not_mem_nil, rfl, by simp⟩
  | ci, c :: cs, uses, u, hci, h => by
    unfold auditLoop at h
    cases h1 : auditOne n rows prox siteRows sumRows nC ci c uses with
    | error e => simp [h1, Bind.bind, Except.bind] at h
    | ok u1 =>
      simp only [h1, Bind.bind, Except.bind] at h
      simp only [List.length_cons] at hci
      obtain ⟨ts, hts, hu1, hlen⟩ := auditOne_touched n rows prox siteRows sumRows nC ci c uses u1 h1
      obtain ⟨T, hT, hu, hTl⟩ := auditLoop_touched n rows prox siteRows sumRows nC (ci + 1) cs u1 u
        (by omega) h
      refine ⟨ts ++ T, fun x hx => ?_, by rw [hu, hu1, List.foldl_append], ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hts x hx
        · exact hT x hx
      · rw [List.length_append, List.length_cons]
        rcases hlen with hl | hl <;> omega

/-- **The claim count of an accepted schedule audit**: `2·#claims ≤ #siteRows + 2`. -/
theorem auditClaims_count (cl : List Block.ZClaim) (n rows : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ))
    (prox : ℕ) (h : auditClaims cl n rows siteRows sumRows prox = .ok ()) :
    2 * cl.length ≤ siteRows.length + 2 := by
  unfold auditClaims at h
  by_cases h1 : prox + 2 ≠ rows ∨ siteRows.length % 2 ≠ 0
  · rw [ite_eq_left h1] at h
    simp [auditFail, Bind.bind, Except.bind] at h
  · rw [ite_eq_right h1] at h
    simp only [pure, Except.pure, Bind.bind, Except.bind] at h
    cases hp : isPow2 n with
    | false => simp [hp, auditFail] at h
    | true =>
      simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hal : auditLoop n rows prox siteRows sumRows cl.length 0 cl (List.replicate rows 0) with
      | error e => rw [hal] at h; cases h
      | ok uses =>
        simp only [hal] at h
        by_cases hany : siteRows.any (fun r => decide (uses.getD r 0 ≠ 1)) = true
        · rw [ite_eq_left hany] at h
          simp [auditFail] at h
        · have hall1 : ∀ r ∈ siteRows, uses.getD r 0 = 1 := fun r hr => by
            by_contra hne
            exact hany (List.any_eq_true.mpr ⟨r, hr, decide_eq_true hne⟩)
          obtain ⟨T, hT, hu, hTl⟩ := auditLoop_touched n rows prox siteRows sumRows cl.length 0 cl
            (List.replicate rows 0) uses (Nat.zero_add _) hal
          have hlen : uses.length = rows := by rw [hu, foldl_incAt_len, List.length_replicate]
          have hcnt : ∀ x ∈ T, T.count x = 1 := fun x hx => by
            have h1x := hall1 x (hT x hx)
            have hlt : x < rows := by
              by_contra hge
              rw [getD_ge uses x (by omega)] at h1x
              exact absurd h1x (by decide)
            rw [hu, foldl_incAt_getD T _ x (by rw [List.length_replicate]; exact hlt),
              List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hlt] at h1x
            simpa using h1x
          have hnd : T.Nodup := List.nodup_iff_count_le_one.mpr fun x => by
            by_cases hx : x ∈ T
            · rw [hcnt x hx]
            · rw [List.count_eq_zero_of_not_mem hx]
              omega
          have hsub := (hnd.subperm fun x hx => hT x hx).length_le
          omega

/-- A geometry's claim bound: half its reserved rows, plus the zero-sum claim. -/
def claimB (g : OpenGeom) : ℕ := g.siteRows.length / 2 + 1

theorem auditClaims_claimB (g : OpenGeom) (cl : List Block.ZClaim) (n : ℕ) (u : Unit)
    (h : auditClaims cl n g.rows g.siteRows g.sumRows g.prox = .ok u) : cl.length ≤ claimB g := by
  cases u
  have := auditClaims_count cl n g.rows g.siteRows g.sumRows g.prox h
  unfold claimB
  omega

end Audit

/-! ## 2. Group counts -/

section Groups

theorem groupFold_len_le (rows lc : ℕ) : ∀ (cl : List ZClaim)
    (st : List ZKey × List (List Fp2 × List (List Fp2 × Fp2))),
    (cl.foldl (groupStep rows lc) st).2.length ≤ st.2.length + cl.length
  | [], _ => by simp
  | c :: cs, st => by
    have hstep : (groupStep rows lc st c).2.length ≤ st.2.length + 1 := by
      unfold groupStep
      dsimp only
      cases keyIdx st.1 (claimWeights c rows lc).2 with
      | some gi =>
        dsimp only
        rw [ZK60.Exec.Link.pushAt_length]
        omega
      | none =>
        dsimp only
        simp
    have ih := groupFold_len_le rows lc cs (groupStep rows lc st c)
    rw [List.foldl_cons, List.length_cons]
    omega

/-- At most one opening group per claim. -/
theorem groupZclaims_len_le (cl : List ZClaim) (rows lc : ℕ) : (groupZclaims cl rows lc).length ≤ cl.length := by
  have := groupFold_len_le rows lc cl ([], [])
  simpa [groupZclaims] using this

end Groups

/-! ## 3. The opening checks' budgets, closed in the geometry -/

section Budgets

variable {L : ℕ}

theorem ebind_ret_ok {I O ε α β : Type} (a : α) (k : α → OC I O (Except ε β)) :
    ebind (OC.ret (Except.ok a)) k = k a := rfl

/-- **The opening check's budget**: the groups' draws (as many as claims, at most `claimB`) and the rows. -/
theorem checkOpeningOC_bounded (g : OpenGeom) (logN : ℕ) (cl : List Block.ZClaim) (t : Tr) :
    (checkOpeningOC (L := L) g logN cl t).Bounded (claimB g + (g.rows + 0)) := by
  unfold checkOpeningOC
  cases ha : auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => trivial
  | ok u =>
    have hc := auditClaims_claimB g cl (2 ^ logN) u ha
    rw [ebind_ret_ok]
    cases hg : openingGroupsAt cl logN with
    | error e => trivial
    | ok groups =>
      rw [ebind_ret_ok]
      split
      · trivial
      · have hs := ZK60.HonestRun.openingGroupsAt_sum cl logN groups hg
        exact OC.Bounded.mono (openingChallengesOC_bounded _ _ _ _) (by omega)

/-- **The opening check accepts only an audited claim list**, hence at most `claimB` claims. -/
theorem checkOpeningOC_claims (g : OpenGeom) (logN : ℕ) (cl : List Block.ZClaim) (t : Tr) :
    AllRet (fun e => ∀ v, e = .ok v → cl.length ≤ claimB g) (checkOpeningOC (L := L) g logN cl t) := by
  unfold checkOpeningOC
  cases ha : auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => exact allRet_ret (fun v hv => by cases hv)
  | ok u =>
    exact allRet_mono (fun _ _ _ _ => auditClaims_claimB g cl (2 ^ logN) u ha) (allRet_true _)

/-- The stored opener's budget at `nc` claims. -/
def pStB (rows nc chk : ℕ) : ℕ := rows + 2 * nc + 1 + chk

theorem pcsStoredOC_bounded (lv : List (Array Dig)) (g : CommitShape) (table : Table) (root : Dig)
    (cs : List Block.ZClaim) (t : Tr) :
    (pcsStoredOC (L := L) lv g table root cs t).Bounded (pStB table.rows.length cs.length g.checks) := by
  unfold pcsStoredOC
  split
  · trivial
  split
  · trivial
  refine OC.Bounded.mono (OC.Bounded.bind (pcsProveOC_bounded lv _ table _ t) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) ?_
  have h1 := ZK60.Exec.Link.groupZclaims_count (cs.map toZClaim) table.rows.length g.logN
  have h2 := groupZclaims_len_le (cs.map toZClaim) table.rows.length g.logN
  rw [List.length_map] at h1 h2
  unfold rhosBd pGroups pStB
  dsimp only
  omega

/-- The endpoint PCS check's budget at `nc` claims. -/
def pAtB (bd logN lr' q rows nc : ℕ) : ℕ := rows + 2 * nc + 1 + q + q * (bd + (logN + lr'))

theorem pcsAtOC_bounded' {lr : LeafRule} (lo : LeafOC lr L) (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ)
    (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) :
    (pcsAtOC lo tag logN lr' q root rows cl o t).Bounded (pAtB lo.bd logN lr' q rows cl.length) := by
  refine OC.Bounded.mono (pcsAtOC_bounded lo tag logN lr' q root rows cl o t) ?_
  have h1 := ZK60.Exec.Link.groupZclaims_count (cl.map toZClaim) rows logN
  have h2 := groupZclaims_len_le (cl.map toZClaim) rows logN
  rw [List.length_map] at h1 h2
  have h3 : Nat.log2 (PcsPrm.nn ⟨logN, 2 ^ lr', q, q⟩) = logN + lr' := by
    show Nat.log2 (2 ^ logN * 2 ^ lr') = logN + lr'
    rw [← pow_add, Nat.log2_two_pow]
  unfold pcsVB rhosBd pAtB
  rw [h3]
  dsimp only
  omega

end Budgets

/-! ## 4. The opening phase's budget -/

section Phase

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The opening phase's budget**: the mask opening and check, then for `A` and for `H` the opening check, the stored
opener and the PCS check, each at its geometry's claim bound. -/
def openB (bd ns Sv : ℕ) (oA oH : OpenGeom) (rA rH cA cH logN lr' q rowsA rowsH : ℕ) : ℕ :=
  (1 + (1 + ((2 * ns + 2) + (1 + (mQ + 0))))) + ((maskVB bd Sv + 0) +
    ((claimB oA + (oA.rows + 0)) + (pStB rA (claimB oA) cA + (pAtB bd logN lr' q rowsA (claimB oA) +
    ((claimB oH + (oH.rows + 0)) + (pStB rH (claimB oH) cH + (pAtB bd logN lr' q rowsH (claimB oH) + 0)))))))

/-- **`openMAHOC_bounded`**: the opening phase asks at most `openB` queries on every input and answer. -/
theorem openMAHOC_bounded (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape)
    (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor) :
    (openMAHOC lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH aroot hroot mroot nF
        outStage logup st).Bounded
      (openB lo.bd ns Sv oA oH TA.rows.length TH.rows.length gA.checks gH.checks logN lr' q rowsA rowsH) := by
  unfold openMAHOC openB
  split
  · trivial
  refine OC.Bounded.bind (maskProveOC_bounded U hbij _ _ lvM Tm ns _ st.tr) fun mp => ?_
  refine ebind_bounded (maskFieldOC_bounded lo tag Sv mroot _ _ st.tr) fun afterM => ?_
  split
  · trivial
  refine ebind_bounded_dep (Q := fun _ => st.acc.claims.a.length ≤ claimB oA)
    (checkOpeningOC_bounded oA logN _ afterM) (checkOpeningOC_claims oA logN _ afterM) fun _ hcA => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsStoredOC_bounded lvA gA TA aroot _ afterM)
    (by unfold pStB; omega)) fun a => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsAtOC_bounded' lo tag logN lr' q aroot rowsA _ a afterM)
    (by unfold pAtB; omega)) fun afterA => ?_
  refine ebind_bounded_dep (Q := fun _ => (st.acc.claims.h ++ [logup]).length ≤ claimB oH)
    (checkOpeningOC_bounded oH logN _ afterA) (checkOpeningOC_claims oH logN _ afterA) fun _ hcH => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsStoredOC_bounded lvH gH TH hroot _ afterA)
    (by unfold pStB; omega)) fun h => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsAtOC_bounded' lo tag logN lr' q hroot rowsH _ h afterA)
    (by unfold pAtB; omega)) fun afterH => ?_
  exact ret_bounded _ 0

end Phase

/-! ## 5. Non-vacuity -/

section NonVac

/-- **Failure fixture**: a misplaced proximity pair refuses every claim list. -/
theorem ncAudit_prox (cl : List Block.ZClaim) :
    auditClaims cl 1 3 [] none 0 = auditFail "proximity pair placement" := by
  unfold auditClaims
  simp [auditFail, Bind.bind, Except.bind]

/-- **Witness**: the empty claim list passes the audit at the empty reserved-row list. -/
theorem ncAudit_empty : auditClaims [] 1 2 [] none 0 = .ok () := by
  unfold auditClaims auditLoop
  simp [isPow2, Bind.bind, Except.bind, pure, Except.pure]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Block.ZClaim
  premises cl := cl = []
  honestAccepts cl := auditClaims cl 1 2 [] none 0 = .ok () ∧ 2 * cl.length ≤ 0 + 2
    ∧ auditClaims cl 1 3 [] none 0 ≠ .ok ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨[], rfl, ncAudit_empty, by decide, ?_⟩
  rw [ncAudit_prox]
  simp [auditFail]

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLOpenB
