/-
Stage IN-C's `LoopArithmetic` and `mTrue` conjuncts of `CursorJG.HonestCursorJG.hInDet` with NO open input (item 1 of
the J8 lane record, session 13): `IncLoopJ.inc_cursor_arith_J` without its slot-`1` input `h1`.

* `PairsCanon`, `take_pair_mem`, `take_pair_canon`: a pair taken at a cursor that agrees with the prepared source is a
  source pair, so canonical when the source's pairs are.
* `loopMaskArith_of_edges_agree`: `LoopMaskArith` from `EdgeMaskArith` at every cursor that agrees with the source
  (the invariant `advance_pairCounts` carries).
* `inc_slot1_maskArith`: `SlotMaskArith` at slot `1` at the legacy instance `shdVi` at any mask row.
* `inc_edge_sel_J`: `EdgeMaskArith` at slot `1` on J's reader at every agreeing cursor.
* `inc_cursor_arith_J2`: the two conjuncts at every IN-C head off the `α` guard, at a sample with the legacy tables, an
  `mkMTable` mask, a source plane holding the input embedding (`IncSlot1J.PlaneIsEmb`) and canonical source pairs.
* `inC_plane_prepare`: at `ShieldSample.prepare`, the IN-C `.output` plane is the first trajectory plane, so
  `PlaneIsEmb` holds at `ShieldSample.fromAdmissible`'s source (its plane `0` is the input embedding).

Non-vacuity: `PairsCanon` of a concrete source whose pairs are all `(0, 1)`; failure control: a source whose pairs carry
the limb `2^64 - 1` fails it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.IncSlot1J
import ZK60Formal.Lib.SegmentRun.JHonest.IncLoopJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IncSelJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jInAssign inSlot_eq_loopD inc_mTrue)
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ
open ZK60.Lib.SegmentRun.JHonest.IncLoopJ (inc_loopMaskArith_J)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

/-! ## 1. Source pairs -/

/-- Every source pair's limbs are canonical. -/
def PairsCanon (src : PreparedPairSource) : Prop := ∀ q ∈ src.pairs, q.1.Canon ∧ q.2.Canon

/-- **A pair taken at an agreeing cursor is a source pair.** -/
theorem take_pair_mem (src : PreparedPairSource) (p q : LivePairs) (st : Stage) (ln : Lane) (x : Fp2)
    (ha : p.agrees src) (ht : p.take st ln = some (x, q)) : (x.c0, x.c1) ∈ src.pairs := by
  unfold LivePairs.take at ht
  cases hn : pairTake p.next st ln with
  | none => simp [hn] at ht
  | some n =>
    cases hu : p.unread with
    | nil => simp [hn, hu] at ht
    | cons ab tail =>
      simp only [hn, hu, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      have hm : ab ∈ src.pairs.drop p.next := by
        rw [← (ha : p.unread = src.pairs.drop p.next), hu]
        exact List.mem_cons_self
      exact List.mem_of_mem_drop hm

theorem take_pair_canon (src : PreparedPairSource) (hc : PairsCanon src) (p q : LivePairs) (st : Stage) (ln : Lane)
    (x : Fp2) (ha : p.agrees src) (ht : p.take st ln = some (x, q)) : x.Canon :=
  hc _ (take_pair_mem src p q st ln x ha ht)

/-! ## 2. `LoopMaskArith` along agreeing cursors -/

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **`LoopMaskArith` from the edges at the agreeing cursors** (`advance_pairCounts` keeps the cursor agreeing). -/
theorem loopMaskArith_of_edges_agree : ∀ n s before,
    before.pairs.agrees prepared → before.pairs.next = before.census.length →
    (∀ i, s ≤ i → i < s + n → ∀ cur : SlotCursor, cur.pairs.agrees prepared → cur.pairs.next = cur.census.length →
      EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts i cur) →
    LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s before
  | 0, _, _, _, _, _ => trivial
  | n + 1, s, before, hp, hc, h => by
    refine ⟨h s le_rfl (by omega) before hp hc, fun sp next hadv => ?_⟩
    obtain ⟨hp', hc', -⟩ := advance_pairCounts H P elog sel
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta gamma alpha
      s before next sp hp hc hadv
    exact loopMaskArith_of_edges_agree n (s + 1) next hp' hc' (fun i h1 h2 cur => h i (by omega) (by omega) cur)

end Loop

/-! ## 3. Slot `1` at the legacy instance -/

section Legacy

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (b : ℕ)
  (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)

theorem inc_slotShape1_atLog (cx : IncCtx) (e : ℕ) :
    slotShape (atLog ((shdVi tag Rp embDigest b).bp cx) e) 1 = (12, 1, 4) :=
  inc_slotShape1 tag Rp embDigest b cx

/-- **`SlotMaskArith` at IN-C slot `1`**, at any mask row `b`, any canonical pair, any reader agreeing with the legacy
one off `.out`, on a plane holding the input embedding. -/
theorem inc_slot1_maskArith (hP : Rp.inp.Valid) (hV : Rp.inp.V = 131072) (hx : (classifyModelP Rp).admissible x)
    (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdVi tag Rp embDigest b).pub ch) = false)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ hist c z, c ≠ .out → assign hist c z = incCsL tag Rp embDigest x epR rnd ch c z)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .output).length) (hPl : PlaneIsEmb Rp x (plane .output))
    (pair : Fp2) (hpair : pair.Canon)
    (a : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (hist : Hist) (acc : Acc) (dr : List Fp2)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest b).bp (incCtx (shdVi tag Rp embDigest b).pub ch)).draws 1)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog ((shdVi tag Rp embDigest b).bp (incCtx (shdVi tag Rp embDigest b).pub ch))
      (incElog (shdVi tag Rp embDigest b).pub 14 1)).define 1 hist dr = .ok df) (c : Fp2) :
    SlotMaskArith (atLog ((shdVi tag Rp embDigest b).bp (incCtx (shdVi tag Rp embDigest b).pub ch))
      (incElog (shdVi tag Rp embDigest b).pub 14 1)) assign jIncSel plane pair 4 a bRe bIm uRe uIm salts
      1 hist acc df c := by
  let I := (shdVi tag Rp embDigest b).pub
  let cx := incCtx I ch
  have hti : I.tiLog = 12 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).1
  have hdl : dr.length = 17 := by
    rw [hdrLen]; show incDraws I 1 = 17; simp [incDraws, hti]
  have hd : incDefQZC I (shdP_incGeo b) cx dr = .ok df := hdef
  obtain ⟨df', hd'⟩ := incDefQZC_regeo I (shdP_incGeo b) (shdP_incGeo 32) cx dr hdl hdrCan hti df hd
  obtain ⟨hdeg, hz, -, -⟩ := inc_slot1_arith (Hdr := Unit) tag Rp hP hV embDigest 32 x hx epR (ghostRnd rnd pair) ch
    hchLen hchCan hbad dr hdl hdrCan df' hd'
  obtain ⟨-, -, hh, hcan⟩ := inc_legacy_facts tag Rp embDigest b x epR rnd ch hchLen hchCan hbad 1 (by norm_num)
    (fun _ => ⟨hP, hV, hx⟩) hist dr hdrLen hdrCan df hdef
  have hfc := facts_cast _ _ (inc_slotN1 tag Rp embDigest b 32 cx) _ 4 hdeg hz
  have hd4 : slotD ((shdVi tag Rp embDigest b).bp cx) 1 = 4 := by
    unfold slotD
    rw [inc_slotShape1 tag Rp embDigest b cx]
  refine standalone_maskArith_of_fun ((shdVi tag Rp embDigest b).bp cx) (incElog I 14) assign jIncSel plane pair 4 a
    bRe bIm uRe uIm salts 1 hist acc df c _ (inc_kind tag Rp embDigest b cx _ 1 (by norm_num)) (by rw [hd4]; norm_num)
    (inc_slot1_poly_eq tag Rp embDigest b x epR rnd ch hchLen hchCan (assign hist) (fun c z hc => hcs hist c z hc)
      plane hfit hPl pair hpair dr hdl hdrCan df df' hd hd') ⟨?_, hfc.2, hh, hcan⟩
  rw [hd4]
  exact hfc.1

end Legacy

/-! ## 4. At J -/

section J

variable (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
  (smp : NativeWiring.NativeSample) (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand)
  (hA : smp.input.a = shdP_incTA x rnd) (hH : ∀ ch, smp.input.h ch = shdP_incTH P.statement P.embeddingDigest x rnd ch)
  (hT : smp.token = shdP_epTable (Hdr := Unit) P.stageTag x epR)
  (hP : P.statement.inp.Valid) (hV : P.statement.inp.V = 131072) (hx : (classifyModelP P.statement).admissible x)
  (hfit : 524288 ≤ (ConcreteSlots.scheduledPlane smp.prepared .inC .output).length)
  (hPl : PlaneIsEmb P.statement x (ConcreteSlots.scheduledPlane smp.prepared .inC .output))
  (hPC : PairsCanon smp.prepared)
  (A : Fin 4 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

include hEmb hA hH hT hP hV hx hfit hPl hPC in
/-- **`EdgeMaskArith` at IN-C slot `1`** on J's reader, at every cursor that agrees with the source. -/
theorem inc_edge_sel_J (H : HIn → Dig) (beta gamma alpha : Fp2) (ch : List Fp2)
    (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub ch) = false)
    (before : SlotCursor) (hag : before.pairs.agrees smp.prepared) :
    EdgeMaskArith H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp ch) smp.prepared .inC beta gamma
      alpha 4 A bRe bIm uRe uIm salts 1 before := by
  rw [inInstanceV_eq P hEmb] at hbad ⊢
  refine ⟨ShapeOkJ.shapeOk_of 4 _ 1 (by norm_num) ?_, ?_⟩
  · rw [inc_slotShape1_atLog]
    decide
  · show ∀ pair next, before.pairs.take .inC .output = some (pair, next) → _
    intro pair next ht df hdf
    exact inc_slot1_maskArith P.stageTag P.statement P.embeddingDigest P.inRow x epR rnd ch hP hV hx hchLen hchCan hbad
      (jInAssign P smp ch) (fun hist c z hc => jInAssign_agrees P smp ch x epR rnd hA (hH ch) hT hist c hc z)
      (ConcreteSlots.scheduledPlane smp.prepared .inC) hfit hPl pair
      (take_pair_canon smp.prepared hPC before.pairs next .inC .output pair hag ht) A bRe bIm uRe uIm salts _ _ _
      (chalVec_length H _ before.tr) (chalVec_canon H _ before.tr) df hdf _

include hEmb hA hH hT hP hV hx hfit hPl hPC in
/-- **IN-C's `LoopArithmetic` and `mTrue` conjuncts of `hInDet`** at a head off the `α` guard, with no open input. -/
theorem inc_cursor_arith_J2 (hm : smp.input.m = mkMTable 4 A bRe bIm uRe uIm salts) (head : EndpointSlotHead)
    (hchLen : head.draws.length = 15) (hchCan : ∀ a ∈ head.draws, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub head.draws) = false)
    (pairs : LivePairs) (census : Census) (hp : pairs.agrees smp.prepared) (hc : pairs.next = census.length) :
    LoopArithmetic P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
      smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
        smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 4)
            (mA shdP_U smp.input.m 4) j) := by
  have hL : LoopMaskArith P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P smp head.draws) smp.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 A bRe bIm uRe uIm salts 4 0 (slotStart head pairs census) := by
    refine loopMaskArith_of_edges_agree P.H _ _ jIncSel _ smp.prepared .inC _ _ _ 4 A bRe bIm uRe uIm salts 4 0 _ hp hc
      (fun i _ hi cur hcp _ => ?_)
    have hi4 : i < 4 := by omega
    interval_cases i
    · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT P.H smp.prepared .inC _ _ _ head.draws hchLen hchCan hbad
        A bRe bIm uRe uIm salts 0 (Or.inl rfl) cur
    · exact inc_edge_sel_J P hEmb smp x epR rnd hA hH hT hP hV hx hfit hPl hPC A bRe bIm uRe uIm salts P.H _ _ _
        head.draws hchLen hchCan hbad cur hcp
    · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT P.H smp.prepared .inC _ _ _ head.draws hchLen hchCan hbad
        A bRe bIm uRe uIm salts 2 (Or.inr (Or.inl rfl)) cur
    · exact inc_edge_unsel_J P hEmb smp x epR rnd hA hH hT P.H smp.prepared .inC _ _ _ head.draws hchLen hchCan hbad
        A bRe bIm uRe uIm salts 3 (Or.inr (Or.inr rfl)) cur
  refine ⟨?_, fun slots cur1 h => inc_mTrue P smp A bRe bIm uRe uIm salts hm head pairs census hp hc hL slots cur1 h⟩
  rw [inSlot_eq_loopD P smp head.draws A bRe bIm uRe uIm salts hm]
  exact loopArith_of_mask P.H _ _ jIncSel (jInAssign P smp head.draws) smp.prepared .inC _ _ _ 4 A bRe bIm uRe uIm
    salts 4 0 _ hL

end J

/-! ## 5. The plane at `ShieldSample.prepare` -/

/-- **The IN-C `.output` plane of a prepared source is its first trajectory plane.** -/
theorem inC_plane_prepare (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2) :
    ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .inC .output =
      List.ofFn (ShieldSample.planeWord (traj ⟨0, by decide⟩)) := by
  have hcons : (List.ofFn fun k : Fin planes => List.ofFn (ShieldSample.planeWord (traj k))) =
      List.ofFn (ShieldSample.planeWord (traj ⟨0, by decide⟩)) ::
        List.ofFn fun k : Fin blocks => List.ofFn (ShieldSample.planeWord (traj k.succ)) :=
    List.ofFn_succ
  have hlen : (List.ofFn (ShieldSample.planeWord (traj ⟨0, by decide⟩))).length = width := List.length_ofFn
  have hmsg : (ShieldSample.prepare traj pr).message =
      (List.ofFn fun k : Fin planes => List.ofFn (ShieldSample.planeWord (traj k))).flatten := by
    simp only [ShieldSample.prepare]
  simp only [ConcreteSlots.scheduledPlane, Stage.site, OwnedSlot.sourcePlane]
  rw [hmsg, hcons, List.flatten_cons, show siteRow 0 = 0 from rfl, Nat.zero_mul, List.drop_zero]
  exact List.take_left' hlen

/-- **`PlaneIsEmb` at a prepared source whose plane `0` is the input embedding.** -/
theorem planeIsEmb_prepare (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2)
    (h0 : ∀ t c, traj ⟨0, by decide⟩ (t, c) = Rp.inp.emb (x t) c) :
    PlaneIsEmb Rp x (ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .inC .output) ∧
      524288 ≤ (ConcreteSlots.scheduledPlane (ShieldSample.prepare traj pr) .inC .output).length := by
  rw [inC_plane_prepare]
  refine ⟨fun i hi => ?_, by rw [List.length_ofFn]; exact le_rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hiw : i < width := hi
  simp only [hiw, dite_true, Option.getD_some]
  unfold ShieldSample.planeWord
  dsimp only
  split_ifs with hc
  · rw [h0]
  · rfl

/-! ## Non-vacuity -/

/-- A source with every pair equal to `q` (concrete fixture; the message is all zero). -/
def constSource (q : Fp × Fp) : PreparedPairSource where
  message := List.replicate (planes * width) Fp.zero
  pairs := List.replicate sites q
  messageLength := List.length_replicate
  pairCount := List.length_replicate

/-- Witness: the source with every pair `(0, 1)` has canonical pairs; failure control: with every pair at the limb
`2^64 - 1` it does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp × Fp
  premises q := q = (Fp.zero, Fp.one)
  honestAccepts q := PairsCanon (constSource q) ∧ ¬ PairsCanon (constSource (⟨18446744073709551615⟩, Fp.zero))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(Fp.zero, Fp.one), rfl, ?_, ?_⟩
  · intro q hq
    rw [show (constSource (Fp.zero, Fp.one)).pairs = List.replicate sites (Fp.zero, Fp.one) from rfl,
      List.mem_replicate] at hq
    rw [hq.2]
    exact ⟨by decide, by decide⟩
  · intro h
    have hm : ((⟨18446744073709551615⟩ : Fp), Fp.zero) ∈ (constSource (⟨18446744073709551615⟩, Fp.zero)).pairs :=
      List.mem_replicate.mpr ⟨by decide, rfl⟩
    exact absurd (h _ hm).1 (by decide)

end ZK60.Lib.SegmentRun.JHonest.IncSelJ
