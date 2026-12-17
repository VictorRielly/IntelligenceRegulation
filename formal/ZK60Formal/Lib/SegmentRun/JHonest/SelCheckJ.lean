/-
The selected-slot facts of the cursor clauses, generic part (item 4 of the J8 lane record): `checkSelected` and the
pair `take` at a selected slot.

* `slotProve_out`: an accepted honest slot's proof is `slotSP` at the accepted definition, and its record carries the
  proof's terminal words, `ρ` and `e` (the cut of `slotRho`) and the drawn challenges.
* `ownSlotData_terms_sel`: the owned slot data writes the selected table's terminal at its ordinal.
* `jSlotClaims_snoc_rec`: J's claims loop over `l ++ [.priv p]`, `p` the only table of the lane, records exactly one
  record, `p`'s, at the ordinal `privTabCount l`.
* `siteClaimOk_of_record`, `pushAll_single`: the honest record (one unit slice at offset `0`, a canonical point, the
  slot's checked extension challenges, so `cd ≠ 0` and `cm ≠ 0` in the field) passes the census checks at its site,
  and one such record pushes.
* **`checkSelected_of_prove`**: wherever the routed owned slot is accepted, `checkSelected` accepts it, given the
  definition's shape (`SelShape`: no lane table before one last lane table, its extension round inside the schedule,
  a full canonical point, one unit slice inside the plane) and enough private words; the emitted records are the
  checked record alone, and at a canonical pair it passes the census checks.
* `cursor_pairs`, `takes_zero`, `takes_succ`, **`take_at_cursor`**: along `proveSlotCursor` the pair cursor agrees
  with the source and has advanced once per selected slot, so the selected slot's `take` succeeds on schedule.
* `sourcePlane_length`: every site's plane has `width` words.

Non-vacuity: `privTabCount` of an `A` table then a lane table is `1` (the selected ordinal); failure control: the
selected ordinal of a list with two `A` tables before the lane table is `2`, not `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RouteBlkJ
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlotRefusal
import ZK60Formal.Lib.SegmentRun.JHonest.PlaneTermJ
import ZK60Formal.JRunSound

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SelCheckJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.HonestClassify (SlotData slotProve slotSP slotRho slotC)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor scheduledSlotTakes)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal (livePairs_take_total terminalFor_total checkSelected_total)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (privTabCount selectedPrivate_append_last)
open ZK60.J.Run (mulW_w2)

/-! ## 1. The accepted honest slot -/

/-- **An accepted honest slot**: its proof is `slotSP` at the accepted definition; its record carries the proof's
words, the cut of `slotRho` and the drawn challenges. -/
theorem slotProve_out (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (sp : SlotProof) (r : SlotRec) (acc' : Acc) (t' : Tr) (h : slotProve H P D s hist acc t = .ok (sp, r, acc', t')) :
    ∃ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df ∧ sp = slotSP H P D s hist acc t df ∧
      r.terms = sp.terms ∧ r.rho = (slotRho H P D s hist acc t df).take (slotShape P s).1 ∧
      r.es = (slotRho H P D s hist acc t df).drop (slotShape P s).1 ∧
      r.draws = (t.challengeFp2Vec H (P.draws s)).1 := by
  unfold slotProve at h
  split at h
  · cases h
  · rename_i df hdf
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              exact ⟨df, hdf, rfl, rfl, rfl, rfl, rfl⟩

/-- **The owned slot data writes the selected terminal** at the selected ordinal. -/
theorem ownSlotData_terms_sel (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane) (plane : List Fp) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (full : List Fp2) (idx : ℕ) (p : Priv)
    (term : SelectedTerminal) (hsel : OwnedSlot.selectedPrivate lane 0 df.tabs = some (idx, p))
    (hterm : OwnedSlot.terminalFor plane p (full.take (slotShape P s).1) (full.drop (slotShape P s).1) = some term) :
    (OwnedSlot.ownSlotData P D lane plane pair).terms s hist acc df c full =
      ((D pair).terms s hist acc df c full).set idx (term.value pair) := by
  unfold OwnedSlot.ownSlotData
  dsimp only
  rw [hsel]
  dsimp only
  rw [hterm]

/-- **J's claims loop records exactly the last lane table**, at its private ordinal. -/
theorem jSlotClaims_snoc_rec (P : BlockParams) (lane : Lane) (rho es terms : List Fp2) (p : Priv)
    (hp : Blk.ioLane p.cm = some lane) :
    ∀ (l : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4)
      (rs' : List (Lane × TermClaim)), (∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) →
      jSlotClaims P (some lane) rho es terms (l ++ [.priv p]) k cl rs = .ok (cl', rs') →
      ∃ tc, recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD (k + privTabCount l) Fp2.zero) = some tc ∧ rs' = rs ++ [(lane, tc)]
  | [], k, cl, rs, cl', rs', _, h => by
    have h0 : jSlotClaims P (some lane) rho es terms [.priv p] k cl rs =
        if Blk.ioLane p.cm = some lane then
          match recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
          | some tc => jSlotClaims P (some lane) rho es terms [] (k + 1) cl (rs ++ [(lane, tc)])
          | none => .error "joint boundary: terminal record"
        else jSlotClaims P (some lane) rho es terms [] (k + 1)
          (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
            (terms.getD k Fp2.zero))) rs := rfl
    rw [List.nil_append, h0, ite_eq_left hp] at h
    cases hrec : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
    | none => rw [hrec] at h; cases h
    | some tc =>
      rw [hrec] at h
      have h' : (Except.ok (cl, rs ++ [(lane, tc)]) : Except String _) = .ok (cl', rs') := h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
      exact ⟨tc, by rw [privTabCount, Nat.add_zero]; exact hrec, rfl⟩
  | .priv q :: ts, k, cl, rs, cl', rs', hl, h => by
    have hq := hl q List.mem_cons_self
    have h0 : jSlotClaims P (some lane) rho es terms (.priv q :: (ts ++ [.priv p])) k cl rs =
        if Blk.ioLane q.cm = some lane then
          match recordOf q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) (terms.getD k Fp2.zero) with
          | some tc => jSlotClaims P (some lane) rho es terms (ts ++ [.priv p]) (k + 1) cl (rs ++ [(lane, tc)])
          | none => .error "joint boundary: terminal record"
        else jSlotClaims P (some lane) rho es terms (ts ++ [.priv p]) (k + 1)
          (cl.push q.cm (buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound)
            (terms.getD k Fp2.zero))) rs := rfl
    rw [List.cons_append, h0, ite_eq_right hq] at h
    obtain ⟨tc, hrec, hrs⟩ := jSlotClaims_snoc_rec P lane rho es terms p hp ts (k + 1) _ rs cl' rs'
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) h
    refine ⟨tc, ?_, hrs⟩
    rw [show k + privTabCount (.priv q :: ts) = k + 1 + privTabCount ts by simp only [privTabCount]; omega]
    exact hrec
  | .eq a b :: ts, k, cl, rs, cl', rs', hl, h => by
    have h0 : jSlotClaims P (some lane) rho es terms (.eq a b :: (ts ++ [.priv p])) k cl rs =
        jSlotClaims P (some lane) rho es terms (ts ++ [.priv p]) k cl rs := rfl
    rw [List.cons_append, h0] at h
    obtain ⟨tc, hrec, hrs⟩ := jSlotClaims_snoc_rec P lane rho es terms p hp ts k cl rs cl' rs'
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) h
    exact ⟨tc, hrec, hrs⟩
  | .pub v :: ts, k, cl, rs, cl', rs', hl, h => by
    have h0 : jSlotClaims P (some lane) rho es terms (.pub v :: (ts ++ [.priv p])) k cl rs =
        jSlotClaims P (some lane) rho es terms (ts ++ [.priv p]) k cl rs := rfl
    rw [List.cons_append, h0] at h
    obtain ⟨tc, hrec, hrs⟩ := jSlotClaims_snoc_rec P lane rho es terms p hp ts k cl rs cl' rs'
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) h
    exact ⟨tc, hrec, hrs⟩

theorem privTabCount_snoc (p : Priv) : ∀ l : List Tab, privTabCount (l ++ [.priv p]) = privTabCount l + 1
  | [] => rfl
  | .priv _ :: ts => by simp only [List.cons_append, privTabCount, privTabCount_snoc p ts]
  | .eq _ _ :: ts => privTabCount_snoc p ts
  | .pub _ :: ts => privTabCount_snoc p ts

/-! ## 2. The record passes the census checks -/

theorem canonical_w2 (x : Fp2) (h : x.Canon) : canonical (Blk.w2 x) := ⟨h.1, h.2⟩

theorem w2_ne_zero (x : Fp2) (h : x.toK shdP_U ≠ 0) : Blk.w2 x ≠ (0, 0) := by
  intro hw
  apply h
  have h0 : x.c0.v.toNat = 0 := (Prod.mk.inj hw).1
  have h1 : x.c1.v.toNat = 0 := (Prod.mk.inj hw).2
  unfold Fp2.toK Fp.toGF
  rw [h0, h1]
  simp [ZK60.Hiding.fp2]

theorem toK_ne_zero_sc (x : Fp2) (hx : x.Canon) (h : x ≠ Fp2.zero) : x.toK shdP_U ≠ 0 := by
  intro h0
  exact h (Fp2.toK_injective shdP_U shdP_hU hx Fp2.canon_zero (by rw [h0, Fp2.toK_zero]))

theorem foldl_om_canon : ∀ (l : List Fp2) (a : Fp2), a.Canon →
    (l.foldl (fun a e => a.mul (Fp2.one.sub e)) a).Canon
  | [], _, h => h
  | _ :: l, _, _ => foldl_om_canon l _ (Fp2.canon_mul _ _)

theorem foldl_add_canon_sc {α : Type} (f : α → Fp2) : ∀ (l : List α) (a : Fp2), a.Canon →
    (l.foldl (fun acc s => acc.add (f s)) a).Canon
  | [], _, h => h
  | _ :: l, _, _ => foldl_add_canon_sc f l _ (Fp2.canon_add _ _)

theorem evalPlaneTable_canon (plane : List Fp) (p : Priv) (point : List Fp2) (v : Fp2)
    (h : OwnedSlot.evalPlaneTable plane p point = some v) : v.Canon := by
  unfold OwnedSlot.evalPlaneTable at h
  dsimp only at h
  split at h
  · cases h
  · obtain rfl := Option.some.inj h
    exact foldl_add_canon_sc _ _ _ Fp2.canon_zero

theorem omK_ne_zero (es : List Fp2) (hes : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) :
    PlaneTermJ.omK shdP_U es ≠ 0 := by
  unfold PlaneTermJ.omK
  apply List.prod_ne_zero
  intro hm
  obtain ⟨e, he, h0⟩ := List.mem_map.mp hm
  have h1 : e.toK shdP_U = 1 := (sub_eq_zero.mp h0).symm
  exact (hes e he).2.2 (Fp2.toK_injective shdP_U shdP_hU (hes e he).1 Fp2.canon_one (by rw [h1, Fp2.toK_one]))

/-- **The honest record passes the census checks** at its site: one unit slice at offset `0` inside a plane, a point
of the table's log of canonical words, the slot's checked extension challenges, a canonical value. -/
theorem siteClaimOk_of_record (p : Priv) (hsl : p.slices = [(0, Fp2.one)]) (hw : 2 ^ p.log ≤ width)
    (point : List Fp2) (hpl : point.length = p.log) (hpt : ∀ x ∈ point, x.Canon)
    (es : List Fp2) (hes : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) (hext : p.extRound < es.length)
    (v : Fp2) (hv : v.Canon) (tc : TermClaim)
    (hrec : recordOf p point (oneMinusProd es) (maskCoef es p.extRound) v = some tc) (n : ℕ) :
    SiteClaimOk n n tc := by
  have hesC : ∀ e ∈ es, e.Canon := fun e he => (hes e he).1
  have hget : es.getD p.extRound Fp2.zero = es[p.extRound] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hext, Option.getD_some]
  have hmC : (maskCoef es p.extRound).Canon := by
    unfold maskCoef
    apply foldl_om_canon
    rw [hget]
    exact hesC _ (List.getElem_mem hext)
  have hmK : (maskCoef es p.extRound).toK shdP_U ≠ 0 := by
    rw [PlaneTermJ.maskCoef_toK shdP_U shdP_hU es p.extRound hesC, hget]
    refine mul_ne_zero (toK_ne_zero_sc _ (hesC _ (List.getElem_mem hext)) (hes _ (List.getElem_mem hext)).2.1)
      (omK_ne_zero _ (fun e he => hes e (List.mem_of_mem_drop he)))
  have hcK : (Fp2.mul Fp2.one (oneMinusProd es)).toK shdP_U ≠ 0 := by
    rw [Fp2.toK_mul shdP_U shdP_hU, Fp2.toK_one, one_mul, PlaneTermJ.oneMinusProd_toK shdP_U shdP_hU es hesC]
    exact omK_ne_zero es hes
  unfold recordOf at hrec
  rw [hsl] at hrec
  simp only [List.map_cons, List.map_nil, record] at hrec
  split_ifs at hrec with hlt
  obtain rfl := Option.some.inj hrec
  refine ⟨⟨hw, rfl, Nat.zero_mod _, Nat.zero_le _, by rw [List.length_map, hpl], canonical_w2 _ hmC,
    w2_ne_zero _ hmK, ?_, canonical_w2 _ hv, ?_⟩, ?_⟩
  · show canonical (mulW (Blk.w2 Fp2.one) (Blk.w2 (oneMinusProd es)))
    rw [mulW_w2]
    exact canonical_w2 _ (Fp2.canon_mul _ _)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact canonical_w2 _ (hpt y hy)
  · show mulW (Blk.w2 Fp2.one) (Blk.w2 (oneMinusProd es)) ≠ (0, 0)
    rw [mulW_w2]
    exact w2_ne_zero _ hcK

/-- **One record pushes** at its stage's site when it passes the checks there. -/
theorem pushAll_single (c : Census) (st : Stage) (lane : Lane) (tc : TermClaim) (site : ℕ)
    (hs : st.site lane = some site) (hok : SiteClaimOk c.length site tc) :
    ∃ c', pushAll c st [(lane, tc)] = some c' := by
  refine ⟨c ++ [(site, tc)], ?_⟩
  unfold pushAll
  simp only [List.foldlM_cons, List.foldlM_nil, censusPush, hs, ite_eq_left hok]
  rfl

/-! ## 3. `checkSelected` at an accepted owned slot -/

/-- **The shape of a selected slot's definition**: no lane table, then one last lane table with one unit slice at
offset `0`, its extension round inside the schedule, a full point canonical at canonical `ρ`, a span inside the plane. -/
def SelShape (P : BlockParams) (s : ℕ) (lane : Lane) (plane : List Fp) (df : SlotDef) : Prop :=
  ∃ l p, df.tabs = l ++ [.priv p] ∧ Blk.ioLane p.cm = some lane ∧ (∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) ∧
    p.extRound < (slotShape P s).2.1 ∧ p.coords.length = p.log ∧ p.slices = [(0, Fp2.one)] ∧
    2 ^ p.log ≤ plane.length ∧ 2 ^ p.log ≤ width ∧
    (∀ rho : List Fp2, (∀ x ∈ rho, x.Canon) → ∀ x ∈ claimPoint p rho, x.Canon)

/-- **`checkSelected` accepts every accepted owned slot** with a selected shape and enough private words; the slot
emits the checked record alone, and at a canonical pair it passes the census checks. -/
theorem checkSelected_of_prove (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane)
    (plane : List Fp) (pair : Fp2) (hpair : pair.Canon) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (r : OwnedSlot.SlotRun)
    (hr : jStSlotProve H P (OwnedSlot.ownSlotData P D lane plane pair) (some lane) s hist acc t = .ok r)
    (hshape : ∀ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df → SelShape P s lane plane df)
    (hlen : ∀ df c full, privTabCount df.tabs ≤ ((D pair).terms s hist acc df c full).length) :
    ∃ sel, OwnedSlot.checkSelected P plane pair lane s hist r = .ok sel ∧ r.2.2.2.1 = [(lane, sel.record)] ∧
      ∀ n, SiteClaimOk n n sel.record := by
  unfold jStSlotProve at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · rename_i sp r' acc' t' hslot
      split at hr
      · cases hr
      · rename_i df hdf
        split at hr
        · cases hr
        · rename_i cl new hcl
          cases hr
          obtain ⟨df0, hdf0, hsp, hterms, hrho, hes, hdraws⟩ := slotProve_out H P _ s hist acc t sp r' acc' t' hslot
          have hdd : df0 = df := by
            rw [hdraws, hdf0] at hdf
            exact Except.ok.inj hdf
          subst hdd
          obtain ⟨l, p, htabs, hp, hl, hext, hcoord, hsl, hfit, hw, hpt⟩ := hshape df0 hdf0
          obtain ⟨-, -, -, -, -, hesOk, hesLen, -⟩ := slotProve_ok_struct H P _ s hist acc t sp r' acc' t' hslot
          have hsel : OwnedSlot.selectedPrivate lane 0 df0.tabs = some (privTabCount l, p) := by
            rw [htabs, selectedPrivate_append_last lane p hp l 0 hl, Nat.zero_add]
          obtain ⟨term, hterm, hch⟩ := terminalFor_total plane p r'.rho r'.es (by omega)
            (by simp only [claimPoint, List.length_map]; exact hcoord)
            (fun sl hsl' => by rw [hsl, List.mem_singleton] at hsl'; rw [hsl']; simpa using hfit)
          have hterm' := hterm
          rw [hrho, hes] at hterm'
          have hspt : sp.terms = ((D pair).terms s hist acc df0 (slotC H P s t)
              (slotRho H P (OwnedSlot.ownSlotData P D lane plane pair) s hist acc t df0)).set (privTabCount l)
              (term.value pair) := by
            rw [hsp]
            exact ownSlotData_terms_sel P D lane plane pair s hist acc df0 _ _ _ p term hsel hterm'
          have hword : sp.terms[privTabCount l]? = some (term.value pair) := by
            rw [hspt]
            apply List.getElem?_set_self
            have := hlen df0 (slotC H P s t)
              (slotRho H P (OwnedSlot.ownSlotData P D lane plane pair) s hist acc t df0)
            rw [htabs, privTabCount_snoc] at this
            omega
          rw [htabs] at hcl
          obtain ⟨tc, hrec, hnew⟩ := jSlotClaims_snoc_rec P lane r'.rho r'.es r'.terms p hp l 0 acc.claims [] cl new
            hl hcl
          have hgetD : r'.terms.getD (0 + privTabCount l) Fp2.zero = term.value pair := by
            rw [hterms, Nat.zero_add, List.getD_eq_getElem?_getD, hword]
            rfl
          rw [hgetD] at hrec
          have hdf' : P.define s hist r'.draws = .ok df0 := by rw [hdraws]; exact hdf0
          have hrhoC : ∀ x ∈ r'.rho, x.Canon := by
            intro x hx
            rw [hrho] at hx
            exact scChal_canon H _ _ x (List.mem_of_mem_take hx)
          have hesC : ∀ e ∈ r'.es, e.Canon := fun e he => (hesOk e he).1
          obtain ⟨e0, -, -, -, -, hev⟩ := PlaneTermJ.terminalFor_some plane p r'.rho r'.es term hterm
          have hvC := (PlaneTermJ.terminal_value_toK shdP_U shdP_hU plane p r'.rho r'.es term pair hterm hesC
            (evalPlaneTable_canon _ _ _ _ hev) hpair).2
          refine ⟨_, checkSelected_total P plane pair lane s hist _ df0 (privTabCount l) p term tc hdf' hsel hterm
            hword hch hrec (by rw [hnew]; rfl), by rw [hnew]; rfl, fun n => ?_⟩
          exact siteClaimOk_of_record p hsl hw _ (by simp only [claimPoint, List.length_map]; exact hcoord)
            (hpt _ hrhoC) r'.es hesOk (by omega) _ hvC tc hrec n

/-! ## 4. The pair cursor along the loop -/

section Pairs

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (b g a : Fp2)

/-- **Along `proveSlotCursor` the pair cursor agrees with the source** and has advanced once per selected slot. -/
theorem cursor_pairs : ∀ (i s : ℕ) (cur0 cur : SlotCursor),
    proveSlotCursor H P elog sel D prepared stage b g a i s cur0 = some cur →
    cur0.pairs.agrees prepared → cur0.pairs.next = cur0.census.length →
    cur.pairs.agrees prepared ∧ cur.pairs.next = cur.census.length ∧
      cur.pairs.next = cur0.pairs.next + scheduledSlotTakes sel i s
  | 0, _, cur0, cur, h, ha, hc => by
    have he : cur0 = cur := Option.some.inj h
    subst he
    exact ⟨ha, hc, rfl⟩
  | i + 1, s, cur0, cur, h, ha, hc => by
    unfold proveSlotCursor at h
    split at h
    · rename_i sp cur' hadv
      obtain ⟨ha', hc', hn'⟩ := OwnedSchedule.advance_pairCounts H P elog sel D prepared stage b g a s cur0 cur' sp
        ha hc hadv
      obtain ⟨ha'', hc'', hn''⟩ := cursor_pairs i (s + 1) cur' cur h ha' hc'
      refine ⟨ha'', hc'', ?_⟩
      rw [hn'', hn', scheduledSlotTakes, Nat.add_assoc]
    · cases h

end Pairs

theorem takes_zero (sel : ℕ → Option Lane) : ∀ (m s : ℕ), (∀ j, s ≤ j → j < s + m → sel j = none) →
    scheduledSlotTakes sel m s = 0
  | 0, _, _ => rfl
  | m + 1, s, h => by
    rw [scheduledSlotTakes, h s le_rfl (by omega), takes_zero sel m (s + 1) (fun j h1 h2 => h j (by omega) (by omega))]
    rfl

theorem takes_succ (sel : ℕ → Option Lane) : ∀ (m s : ℕ),
    scheduledSlotTakes sel (m + 1) s = scheduledSlotTakes sel m s + (if (sel (s + m)).isSome then 1 else 0)
  | 0, s => by simp [scheduledSlotTakes]
  | m + 1, s => by
    rw [scheduledSlotTakes, takes_succ sel m (s + 1), scheduledSlotTakes,
      show s + 1 + m = s + (m + 1) by omega, Nat.add_assoc]

/-- **The selected slot's `take` succeeds on schedule**: at a cursor reached from a start that agrees with the source,
if the stage's site of the lane is the start's pair index plus the selected slots so far, inside the sites. -/
theorem take_at_cursor (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (b g a : Fp2) (i : ℕ) (cur0 cur : SlotCursor)
    (hcur : proveSlotCursor H P elog sel D prepared stage b g a i 0 cur0 = some cur)
    (ha : cur0.pairs.agrees prepared) (hc : cur0.pairs.next = cur0.census.length) (lane : Lane)
    (hsite : stage.site lane = some (cur0.pairs.next + scheduledSlotTakes sel i 0))
    (hlt : cur0.pairs.next + scheduledSlotTakes sel i 0 < sites) :
    ∃ tk, cur.pairs.take stage lane = some tk := by
  obtain ⟨ha', -, hn⟩ := cursor_pairs H P elog sel D prepared stage b g a i 0 cur0 cur hcur ha hc
  rw [← hn] at hsite hlt
  exact ⟨_, livePairs_take_total prepared cur.pairs stage lane ha' hsite hlt⟩

/-- **Every site's plane has `width` words.** -/
theorem sourcePlane_length (prepared : PreparedPairSource) (site : ℕ) (hs : site < sites) :
    (OwnedSlot.sourcePlane prepared site).length = width := by
  unfold OwnedSlot.sourcePlane
  rw [List.length_take, List.length_drop, prepared.messageLength]
  simp only [siteRow, sites, planes, blocks, width, widthLog] at hs ⊢
  omega

/-! ## Non-vacuity -/

/-- An `A` table, then one `Inp` table. -/
def fxSel : List Tab := [.priv ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩]

/-- Non-vacuity: the lane table after one `A` table sits at ordinal `1 = privTabCount [A]` (fixture); failure
control: after two `A` tables it sits at `2`, not `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises l := l = fxSel
  honestAccepts l :=
    OwnedSlot.selectedPrivate .input 0 (l ++ [.priv ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩]) =
        some (privTabCount l, ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩) ∧ privTabCount l = 1 ∧
      OwnedSlot.selectedPrivate .input 0 (l ++ l ++ [.priv ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩]) ≠
        some (1, ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxSel, rfl, ?_, rfl, ?_⟩
  · exact selectedPrivate_append_last .input _ rfl fxSel 0 (fun q hq => by
      simp only [fxSel, List.mem_cons, List.not_mem_nil, or_false, Tab.priv.injEq] at hq
      subst hq
      simp [Blk.ioLane])
  · rw [selectedPrivate_append_last .input _ rfl (fxSel ++ fxSel) 0 (fun q hq => by
      simp only [fxSel, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        Tab.priv.injEq] at hq
      rcases hq with rfl | rfl <;> simp [Blk.ioLane])]
    intro h
    have h2 := congrArg (fun o : Option (ℕ × Priv) => (o.map Prod.fst).getD 0) h
    simp [fxSel, privTabCount] at h2

end ZK60.Lib.SegmentRun.JHonest.SelCheckJ
