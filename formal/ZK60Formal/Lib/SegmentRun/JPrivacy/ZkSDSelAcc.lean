/-
Route (b1), piece [D], the joint census's site checks from an ACCEPTED owned slot: the named obligation `hSelAcc`
(`ZkSDJCen.SelOk` of each joint site's selection) at the level of one owned slot step.

* `selOk_of_check`: a selection passes `SelOk` when its challenges are canonical with none `0` or `1`, its terminal
  exists on a plane of at most `width` words (`terminalFor`), its record exists (`recordOf`) and the record's point is
  canonical (the census push check);
* `jStTail_rec`, `pushAll_one`: `jStTail` keeps the slot record; a one-record push passes `SiteClaimOk`;
* **`post_selOk`**: an accepted `ownedSlotPost` at a selected slot (`sel = some lane`) gives `SelOk` of the checked
  table with the slot record's `ρ` and extension challenges, once those challenges pass the code's slot check;
* **`step_selOk`**: an accepted `ownedSlotStepProg` step at a selected slot gives a table `p` with
  `SelOk (p, selRhoAt .., selEsAt ..)`, where `selRhoAt` / `selEsAt` read the slot's sumcheck challenges at their fixed answer
  positions (`b + draws + 3 + 2 r + 1`, `slotProveFixedProg`), and `p` is the table `checkSelected` checked
  (`selectedPrivate lane 0` of the slot's definition).

All of `SelOk` is covered: challenge canonicity (`challengeFp2Of`), no `0` / `1` (`slotProveFixedProg`'s guard), the
owned round and the point length / span fit (`terminalFor`), one slice and the log bound (`recordOf`), the canonical
point (`censusPush`'s `SiteClaimOk`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the one-word selection of `ZkSDJCen` meets every premise of
`selOk_of_check`; failure control: its terminal at the empty plane does not exist.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDJCen
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.J.Blk (recordOf w2)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (evalPlaneTable terminalFor sourcePlane checkSelected)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps

/-! ## 1. `SelOk` from the code's checks -/

/-- **A selection passes `SelOk`** when its challenges pass the slot check, its terminal exists on a plane of at most
`width` words, its record exists and the record's point is canonical. -/
theorem selOk_of_check (p : Priv) (rho es : List Fp2) (plane : List Fp) (hpl : plane.length ≤ width)
    (hes : ∀ e ∈ es, e.Canon) (hany : es.any (fun e => e.isZero || decide (e = Fp2.one)) = false)
    (T : SelectedTerminal) (hT : terminalFor plane p rho es = some T)
    (v : Fp2) (tc : TermClaim)
    (hrec : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v = some tc)
    (hpt : ∀ x ∈ tc.point, canonical x) : SelOk (p, rho, es) := by
  obtain ⟨e, he, -, -, -, hev⟩ := PlaneTermJ.terminalFor_some plane p rho es T hT
  obtain ⟨o, κ, hsl, -, hlog, -, hpoint, -, -⟩ := JointRecTrueJ.recordOf_one p _ _ _ _ tc hrec
  have hext : p.extRound < es.length := (List.getElem?_eq_some_iff.mp he).1
  have hguard : (claimPoint p rho).length = p.log ∧ o + 2 ^ p.log ≤ plane.length := by
    unfold evalPlaneTable at hev
    rw [hsl] at hev
    dsimp only at hev
    by_cases hc : ((claimPoint p rho).length ≠ p.log ||
        !([(o, κ)].all (fun s => decide (s.1 + 2 ^ p.log ≤ plane.length)))) = true
    · rw [ite_eq_left hc] at hev
      cases hev
    · simp only [Bool.or_eq_true, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.all_cons, List.all_nil, Bool.and_true, decide_eq_false_iff_not, not_or, not_not] at hc
      exact ⟨hc.1, by simpa using hc.2⟩
  have hlog32 : p.log < 2 ^ 32 := by
    unfold recordOf record at hrec
    rw [hsl] at hrec
    simp only [List.map_cons, List.map_nil] at hrec
    by_contra hn
    rw [ite_eq_right hn] at hrec
    cases hrec
  refine ⟨hes, hany, hext, ?_, hguard.1, hlog32, o, κ, hsl, le_trans hguard.2 hpl⟩
  intro x hx
  have hw : w2 x ∈ tc.point := by
    rw [hpoint]
    exact List.mem_map_of_mem hx
  exact ⟨(hpt _ hw).1, (hpt _ hw).2⟩

/-! ## 2. The slot record and the census push -/

/-- `jStTail` keeps the slot record. -/
theorem jStTail_rec {P : BlockParams} {sel : Option Lane} {s : ℕ} {hist : Hist} {acc : Acc} {sp : SlotProof}
    {r : SlotRec} {a : Acc} {t : Tr} {rr : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr}
    (h : jStTail P sel s hist acc (.ok (sp, r, a, t)) = .ok rr) : rr.2.1 = r := by
  unfold jStTail at h
  dsimp only at h
  cases hd : P.define s hist r.draws with
  | error _ =>
    rw [hd] at h
    cases h
  | ok df =>
    rw [hd] at h
    dsimp only at h
    cases hj : ZK60.J.Blk.jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] with
    | error _ =>
      rw [hj] at h
      cases h
    | ok q =>
      rw [hj] at h
      obtain ⟨cl, new⟩ := q
      simp only [Except.ok.injEq] at h
      rw [← h]

/-- A one-record push passes the census checks. -/
theorem pushAll_one {c c' : Census} {st : Stage} {ln : Lane} {t : TermClaim}
    (h : pushAll c st [(ln, t)] = some c') : ∃ s, SiteClaimOk c.length s t := by
  unfold pushAll at h
  simp only [List.foldlM_cons, List.foldlM_nil] at h
  unfold censusPush at h
  split at h
  · cases h
  · rename_i s _
    by_cases hok : SiteClaimOk c.length s t
    · exact ⟨s, hok⟩
    · rw [ite_eq_right hok] at h
      cases h

/-! ## 3. An accepted owned slot -/

/-- **An accepted `ownedSlotPost` at a selected slot** gives `SelOk` of the checked table with the slot record's
challenges, once those pass the code's slot check. -/
theorem post_selOk {P : BlockParams} {lane : Lane} {stage : Stage} {prepared : PreparedPairSource} {s : ℕ}
    {cur : SlotCursor} {beta gamma alpha : Fp2} {res : Option (SlotProof × SlotRec × Acc) × Tr}
    {x : SlotProof × SlotCursor}
    (h : ownedSlotPost P (some lane) stage prepared s cur beta gamma alpha res = some x)
    {sp : SlotProof} {rec_ : SlotRec} {acc' : Acc} (hres : res.1 = some (sp, rec_, acc'))
    (hes : ∀ e ∈ rec_.es, e.Canon) (hany : rec_.es.any (fun e => e.isZero || decide (e = Fp2.one)) = false) :
    ∃ p : Priv, SelOk (p, rec_.rho, rec_.es) := by
  rcases res with ⟨r1, t1⟩
  dsimp only at hres
  subst hres
  unfold ownedSlotPost at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i rr htail
      split at h
      · cases h
      · rename_i pair nxt _
        split at h
        · cases h
        · rename_i c hc
          split at h
          · cases h
          · rename_i c' hpush
            have hrr := jStTail_rec htail
            obtain ⟨hT, hrec, hem⟩ := JointRecTrueJ.checkSelected_record P _ pair lane s _ rr c hc
            rw [hem] at hpush
            obtain ⟨_, hok⟩ := pushAll_one hpush
            rw [hrr] at hT hrec
            refine ⟨c.table, selOk_of_check c.table rec_.rho rec_.es _ ?_ hes hany c.terminal hT _ c.record hrec
              hok.1.2.2.2.2.2.2.2.2.2⟩
            unfold sourcePlane
            exact List.length_take_le _ _

/-- The slot's sumcheck challenges at their fixed answer positions (`slotProveFixedProg`, a step at `b`). -/
def selRhoFullAt (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : List Fp2 :=
  (List.range (slotN P s)).map fun r => challengeFp2Of (u (b + P.draws s + 3 + 2 * r + 1))

/-- The slot point (main rounds). -/
def selRhoAt (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : List Fp2 := (selRhoFullAt P u b s).take (slotShape P s).1

/-- The slot's extension challenges. -/
def selEsAt (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : List Fp2 := (selRhoFullAt P u b s).drop (slotShape P s).1

private theorem ite_some' {α : Type} {c : Bool} {x : Option α} {p : α}
    (h : (if c = true then x else none) = some p) : c = true ∧ x = some p := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

private theorem post_some' {P : BlockParams} {sel : Option Lane} {stage : Stage} {prepared : PreparedPairSource}
    {s : ℕ} {cur : SlotCursor} {beta gamma alpha : Fp2} {res : Option (SlotProof × SlotRec × Acc) × Tr}
    {p : SlotProof × SlotCursor}
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha res = some p) : ∃ x, res.1 = some x := by
  rcases res with ⟨_ | x, t⟩
  · unfold ownedSlotPost at h
    cases h
  · exact ⟨x, rfl⟩

/-- **An accepted owned slot step at a selected slot** gives a table `p` (the one `checkSelected` checked) with
`SelOk (p, selRhoAt .., selEsAt ..)` at the step's answer positions. -/
theorem step_selOk {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor} (lane : Lane) (hsel : sel s = some lane)
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    ∃ pT : Priv, SelOk (pT, selRhoAt (atLog P (elog s)) u b s, selEsAt (atLog P (elog s)) u b s) := by
  unfold ownedSlotStepProg at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog s)) s) b
    (B1StageShape.slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  obtain ⟨-, h⟩ := ite_some' h
  obtain ⟨⟨sp, rec_, acc'⟩, hx⟩ := post_some' h
  obtain ⟨_, _, _, _, _, he, _, _, _, _, _, hrho, hes, _⟩ :=
    slotProveFixedProg_res_some Lq hL20 _ _ _ _ _ _ _ _ H u b sp rec_ acc' hx
  rw [hsel] at h hx
  have hesC : ∀ e ∈ rec_.es, e.Canon := by
    intro e hm
    rw [hes] at hm
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hm)
    exact ZK60.ProtocolClassify.challengeFp2Of_canon _
  have he' : rec_.es.any (fun e => e.isZero || decide (e = Fp2.one)) = false := by
    rw [hes]
    exact he
  obtain ⟨pT, hok⟩ := post_selOk h hx hesC he'
  refine ⟨pT, ?_⟩
  have h1 : selRhoAt (atLog P (elog s)) u b s = rec_.rho := by rw [hrho]; rfl
  have h2 : selEsAt (atLog P (elog s)) u b s = rec_.es := by rw [hes]; rfl
  rw [h1, h2]
  exact hok

/-! ## 4. Non-vacuity -/

open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (nvSel nvPriv nvTwo)

/-- A one-word plane. -/
def nvPlane : List Fp := [Fp.zero]

theorem nv_term : (terminalFor nvPlane nvPriv [] [nvTwo]).isSome = true := by
  unfold terminalFor evalPlaneTable
  rfl

theorem nv_term_empty : (terminalFor [] nvPriv [] [nvTwo]).isSome = false := by
  unfold terminalFor evalPlaneTable
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvPlane.length ≤ width ∧ ∀ e ∈ [nvTwo], e.Canon
  honestAccepts _ := (terminalFor nvPlane nvPriv [] [nvTwo]).isSome = true ∧
    (terminalFor [] nvPriv [] [nvTwo]).isSome = false ∧ SelOk nvSel

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by show 1 ≤ width; unfold width widthLog; omega, fun e he => by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨Fp.ofGF_canon _, Fp2.canon_zero.1⟩⟩,
    nv_term, nv_term_empty, ZkSDJCen.nvSel_ok⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc
