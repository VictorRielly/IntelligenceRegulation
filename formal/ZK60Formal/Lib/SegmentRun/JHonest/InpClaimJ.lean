/-
Item 4 of the J8 lane record, the IN-C input claim: after J's honest IN-C loop, `claims.inp` is one claim of three parts
(the token endpoint's data row, then its reserved mask pair) with nonzero coefficients, the shape `checkTokenEp`'s
header reads (`HonestCursorJG3.hInDet`'s `inp` conjunct).

* `loop_first`: a loop of `n + 1` slots is one step, then a loop of `n`.
* **`loop_keep_ge`**: `IoClaimsJ.loop_keep` from a starting slot `s0` on (slot-wise facts only from `s0`).
* **`inpClaim_shape`**: an `inp` table with one unit slice at offset `0` and mask row `d`, built at non-degenerate
  extension challenges, gives parts of rows `(0, d)`, `(d, d + 1)`, `(d + 1, d + 2)` with nonzero coefficients (the
  argument of `HonestShield.checkTokenEp_header_ok_of_surviving`).
* `inc_noInp`: IN-C slots `1 .. 3` push no `inp` table.
* **`inc_inp`**, **`inc_inp_J`** (at `inInstanceV P`, no premise beyond an empty start): the conjunct.

Non-vacuity: at J's endpoint (`2^8` words, log `8`) the data part covers rows `(0, 1)`; failure control: a table of
log `9` would cover two rows.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.IoClaimsJ
import ZK60Formal.Lib.SegmentRun.JHonest.InAuditJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.InpClaimJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (incDefQZC_eq_of_ok incDefTZC_eq_of_ok chalVec_canon oneMinusProd_ne_zero_of_noDeg
  maskCoef_ne_zero_of_noDeg fp2_isZero_false_iff fp2_mul_ne_zero fp2_one_ne_zero canon_fp2U fp2U_ne_zero)
open ZK60.HonestOpen (chalVec_length)
open ZK60.ProtocolClassify (incDefIO_ok incDefZS_ok shdP_incPub_logs shdP_clog2_256)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (advance_claims)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs advance_audit)
open ZK60.Lib.SegmentRun.JHonest.IoClaimsJ (NoPushOk jSlotClaims_keep get_inp)
open ZK60.J.Blk (jSlotClaims)

/-! ## 1. The loop from a starting slot -/

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- A loop of `n + 1` slots is one step, then a loop of `n`. -/
theorem loop_first (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof)
    (h : proveLoop H P elog sel D prepared stage beta gamma alpha (n + 1) s cur = .ok (slots, cur1)) :
    ∃ sp next tail, advance H P elog sel D prepared stage beta gamma alpha s cur = .ok (sp, next) ∧
      proveLoop H P elog sel D prepared stage beta gamma alpha n (s + 1) next = .ok (tail, cur1) := by
  simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at heq
  obtain ⟨-, rfl⟩ := heq
  exact ⟨sp, next, tail, hf, hr⟩

/-- **The loop keeps `cm`'s list from slot `s0` on.** -/
theorem loop_keep_ge (cm : Cm) (get : Claims4 → List Block.ZClaim)
    (hget : ∀ (c : Claims4) (cm' : Cm) (z : Block.ZClaim), cm' ≠ cm → get (c.push cm' z) = get c) (s0 : ℕ)
    (hslot : ∀ s, s0 ≤ s → NoPushOk H P elog sel cm s) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof), s0 ≤ s →
      proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
      get cur1.acc.claims = get cur.acc.claims
  | 0, s, cur, cur1, slots, _, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | n + 1, s, cur, cur1, slots, hs, h => by
    obtain ⟨sp, next, tail, hf, hr⟩ := loop_first H P elog sel D prepared stage beta gamma alpha n s cur cur1 slots h
    obtain ⟨r, df, -, hdf, new, hcl⟩ := advance_claims H P elog sel D prepared stage beta gamma alpha s cur next sp hf
    have h1 := jSlotClaims_keep (atLog P (elog s)) r.rho r.es r.terms cm get hget (sel s) df.tabs 0 cur.acc.claims []
      next.acc.claims new (hslot s hs _ _ df hdf) hcl
    rw [loop_keep_ge cm get hget s0 hslot n (s + 1) next cur1 tail (by omega) hr, h1]

end Loop

/-! ## 2. The shape of a built `inp` claim -/

theorem ceil_div_one (m k : ℕ) (h : m ≤ k) : (2 ^ m + 2 ^ k - 1) / 2 ^ k = 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [show 2 ^ m + 2 ^ k - 1 = (2 ^ m - 1) + 1 * 2 ^ k by omega, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- **A built `inp` claim's shape**: three parts at rows `(0, d)`, `(d, d + 1)`, `(d + 1, d + 2)`, every coefficient
nonzero. -/
theorem inpClaim_shape (P : BlockParams) (p : Priv) (pt es : List Fp2) (val : Fp2) (d : ℕ)
    (hcm : p.cm = .inp) (hsl : p.slices = [(0, Fp2.one)]) (hmask : p.maskRow = d)
    (hd : (2 ^ p.log + 2 ^ P.endpointLogN - 1) / 2 ^ P.endpointLogN = d)
    (hcan : ∀ e ∈ es, e.Canon) (hnoDeg : ∀ e ∈ es, e ≠ Fp2.zero ∧ e ≠ Fp2.one) (hr : p.extRound < es.length) :
    ∃ p0 p1 p2, (buildClaim P p pt (oneMinusProd es) (maskCoef es p.extRound) val).parts = [p0, p1, p2] ∧
      partRows p0 (2 ^ P.endpointLogN) = (0, d) ∧ partRows p1 (2 ^ P.endpointLogN) = (d, d + 1) ∧
      partRows p2 (2 ^ P.endpointLogN) = (d + 1, d + 2) ∧
      ((buildClaim P p pt (oneMinusProd es) (maskCoef es p.extRound) val).parts.all fun q => !q.coef.isZero) = true := by
  rcases p with ⟨cm, slices, log, coords, maskRow, extRound⟩
  dsimp only at hcm hsl hmask hd hr
  subst hcm hsl hmask
  have hc0 : (if log < P.endpointLogN then 0 % 2 ^ P.endpointLogN else 0) = 0 := by
    by_cases hlt : log < P.endpointLogN
    · rw [ite_eq_left hlt, Nat.zero_mod]
    · rw [ite_eq_right hlt]
  have ⟨hcdC, hcd0⟩ := oneMinusProd_ne_zero_of_noDeg es hcan (fun e he => (hnoDeg e he).2)
  have ⟨hcmC, hcm0⟩ := maskCoef_ne_zero_of_noDeg es extRound hr hcan hnoDeg
  have hp0 : (Fp2.one.mul (oneMinusProd es)).isZero = false :=
    (fp2_isZero_false_iff _).mpr (fp2_mul_ne_zero _ _ Fp2.canon_one hcdC fp2_one_ne_zero hcd0)
  have hp1 : ((maskCoef es extRound).mul Fp2.one).isZero = false :=
    (fp2_isZero_false_iff _).mpr (fp2_mul_ne_zero _ _ hcmC Fp2.canon_one hcm0 fp2_one_ne_zero)
  have hp2 : ((maskCoef es extRound).mul fp2U).isZero = false :=
    (fp2_isZero_false_iff _).mpr (fp2_mul_ne_zero _ _ hcmC canon_fp2U hcm0 fp2U_ne_zero)
  unfold buildClaim
  dsimp only [rowLog, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.headD_cons]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · unfold partRows ZK60.Exec.partLo ZK60.Exec.partHi
    simp only [Nat.zero_div, Nat.zero_add, hd]
  · unfold partRows ZK60.Exec.partLo ZK60.Exec.partHi
    rw [hc0, Nat.add_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos P.endpointLogN),
      ceil_div_one (min log P.endpointLogN) P.endpointLogN (min_le_right _ _)]
  · unfold partRows ZK60.Exec.partLo ZK60.Exec.partHi
    rw [hc0, Nat.add_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos P.endpointLogN),
      ceil_div_one (min log P.endpointLogN) P.endpointLogN (min_le_right _ _)]
  · simp [hp0, hp1, hp2]

/-! ## 3. At IN-C -/

/-- **IN-C slots `1 .. 3` push no `inp` table.** -/
theorem inc_noInp (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (s : ℕ) (hs : 1 ≤ s) : NoPushOk H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel .inp s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  have hlen := chalVec_length H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  change incDefine V.pub V.geo cx s hist _ = .ok df at hdf
  change _ = incDraws V.pub s at hlen
  match s, hs, hdf, hlen with
  | 0, hs, _, _ => exact absurd hs (by decide)
  | 1, _, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 1)).draws 1)).1.length = 17 := by
      rw [hlen]
      show V.pub.tiLog + 4 + 1 = 17
      rw [hti]
    have h := incDefQZC_eq_of_ok V.pub V.geo cx hti _ hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 2, _, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 2)).draws 2)).1.length = 20 := by
      rw [hlen]
      show V.pub.vocLog + 2 + 1 = 20
      rw [hvoc]
    have h := incDefTZC_eq_of_ok V.pub V.geo cx hvoc _ hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 3, _, hdf, _ =>
    change incDefZS V.pub V.geo = .ok df at hdf
    have h := incDefZS_ok V.pub V.geo
    dsimp only at h
    rw [h] at hdf
    cases hdf
    rfl
  | k + 4, _, hdf, _ => cases hdf

/-- **IN-C's `inp` claim after the honest loop.** -/
theorem inc_inp (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hd : (2 ^ clog2 V.pub.inEpWords + 2 ^ V.pub.epLogN - 1) / 2 ^ V.pub.epLogN = V.geo.epDataRows)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hI0 : cur0.acc.claims.inp = [])
    (hl : proveLoop H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 =
      .ok (slots, cur1)) :
    ∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
      partRows p0 V.pub.epN = (0, V.geo.epDataRows) ∧
      partRows p1 V.pub.epN = (V.geo.epDataRows, V.geo.epDataRows + 1) ∧
      partRows p2 V.pub.epN = (V.geo.epDataRows + 1, V.geo.epDataRows + 2) ∧
      (c.parts.all fun p => !p.coef.isZero) = true := by
  obtain ⟨sp, next, tail, hf, hr⟩ := loop_first H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a
    3 0 cur0 cur1 slots hl
  have hkeep := loop_keep_ge H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a .inp Claims4.inp
    get_inp 1 (fun s hs => inc_noInp H V cx hti hvoc s hs) 3 1 next cur1 tail le_rfl hr
  obtain ⟨r, df, -, hdf, ⟨new, hcl⟩, hesC, hesL⟩ := advance_audit H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D
    prepared .inC b g a 0 cur0 next sp hf
  have hext : 0 < r.es.length := by
    rw [hesL]
    change 0 < ((incLay V.pub V.geo.bLogN).geomSlots.getD 0 (0, 0, 0)).2.1
    rw [InAuditJ.incL_ext V.pub V.geo.bLogN 0 (by decide)]
    exact Nat.one_pos
  change incDefIO V.pub V.geo _ = .ok df at hdf
  have h := incDefIO_ok V.pub V.geo
    (Tr.challengeFp2Vec H cur0.tr ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0)).draws 0)).1
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rw [show jIncSel 0 = none from rfl] at hcl
  simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at hcl
  obtain ⟨hcl, -⟩ := hcl
  have he : (atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0)).endpointLogN = V.pub.epLogN := rfl
  obtain ⟨p0, p1, p2, hp, h0, h1, h2, hz⟩ := inpClaim_shape (atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0))
    ⟨.inp, [(0, Fp2.one)], clog2 V.pub.inEpWords, rhoC 0 (clog2 V.pub.inEpWords), V.geo.epDataRows, 0⟩
    (claimPoint ⟨.inp, [(0, Fp2.one)], clog2 V.pub.inEpWords, rhoC 0 (clog2 V.pub.inEpWords), V.geo.epDataRows, 0⟩
      r.rho) r.es (r.terms.getD (0 + 1) Fp2.zero) V.geo.epDataRows rfl rfl rfl (by rw [he]; exact hd) (fun e he => (hesC e he).1)
    (fun e he => (hesC e he).2) hext
  rw [he] at h0 h1 h2
  refine ⟨_, p0, p1, p2, ?_, hp, h0, h1, h2, hz⟩
  rw [hkeep, ← hcl]
  simp only [Claims4.push, hI0, List.nil_append]

/-- **At J's IN-C instance**, no premise beyond an empty start. -/
theorem inc_inp_J (P : NativeWiring.ShieldInstance) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub
      (inInstanceV P).geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hI0 : cur0.acc.claims.inp = [])
    (hl : proveLoop P.H ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel D
      prepared .inC b g a 4 0 cur0 = .ok (slots, cur1)) :
    ∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
      partRows p0 (inInstanceV P).pub.epN = (0, (inInstanceV P).geo.epDataRows) ∧
      partRows p1 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows, (inInstanceV P).geo.epDataRows + 1) ∧
      partRows p2 (inInstanceV P).pub.epN =
        ((inInstanceV P).geo.epDataRows + 1, (inInstanceV P).geo.epDataRows + 2) ∧
      (c.parts.all fun p => !p.coef.isZero) = true := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
  have hlw : clog2 (inInstanceV P).pub.inEpWords = 8 := by
    show clog2 (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold).inEpWords = 8
    rw [hep, shdP_clog2_256]
  have hel : (inInstanceV P).pub.epLogN = 8 := rfl
  have hdr : (inInstanceV P).geo.epDataRows = 1 := rfl
  exact inc_inp P.H (inInstanceV P) cx hti hvoc (by rw [hlw, hel, hdr]; norm_num) D prepared b g a cur0 cur1 slots hI0 hl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: J's endpoint log `8` and table log `8`: the data part covers rows `(0, 1)` and each reserved
row one row. Failure control: a table of log `9` covers two rows. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (8, 8)
  honestAccepts x := (2 ^ x.1 + 2 ^ x.2 - 1) / 2 ^ x.2 = 1 ∧ (2 ^ (x.1 + 1) + 2 ^ x.2 - 1) / 2 ^ x.2 ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.InpClaimJ
