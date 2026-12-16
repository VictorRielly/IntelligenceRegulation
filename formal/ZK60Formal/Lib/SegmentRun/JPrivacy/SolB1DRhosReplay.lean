/-
Exact fixed-answer replay of the tagged PCS grouped challenge block.
The replay consumes the named scalar answers and preserves the fresh cursor
and log; grouped vectors and proximity weights retain their actual order.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.HonestOpen (Table combVec pGroups)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged (TOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (bindC ofOC ret mrun_bindC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (readPath)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (absorbVecsOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (pcsProveT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun reaskL)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC)

abbrev RhoGroup := List Fp2 × List (List Fp2 × Fp2)
abbrev RhoResult := List (List Fp2) × List Fp2 × Tr

def positions (base n : ℕ) : List ℕ := (List.range n).map (base + ·)

theorem positions_length (base n : ℕ) : (positions base n).length = n := by
  simp only [positions, List.length_map, List.length_range]

theorem positions_append (base m n : ℕ) :
    positions base (m + n) = positions base m ++ positions (base + m) n := by
  simp only [positions, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

def memberCount (gs : List RhoGroup) : ℕ := (gs.map (fun g => g.2.length)).sum

theorem memberCount_cons (g : RhoGroup) (gs : List RhoGroup) :
    memberCount (g :: gs) = g.2.length + memberCount gs := rfl

def replayRhos (v : ℕ → Dig) (rows : ℕ) : List RhoGroup → ℕ → Tr → RhoResult
  | [], base, t =>
    let p := replayFp v (positions base rows) t
    ([p.1], [], p.2)
  | g :: gs, base, t =>
    let p := replayFp v (positions base g.2.length) t
    let r := replayRhos v rows gs (base + g.2.length) p.2
    ((groupComb rows g.2 p.1).1 :: r.1, (groupComb rows g.2 p.1).2 :: r.2.1, r.2.2)

theorem consume_fp_block {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (base n : ℕ)
    (tail : List ℕ) (t : Tr) :
    consume v (positions base n ++ tail) (jcChVecOC (L := L) t n) =
      some (replayFp v (positions base n) t, tail) := by
  have h := consume_chVec hL v (positions base n) tail t
  rw [positions_length] at h
  exact h

theorem consume_rhos {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (rows : ℕ)
    (gs : List RhoGroup) (base : ℕ) (tail : List ℕ) (t : Tr) :
    consume v (positions base (memberCount gs + rows) ++ tail) (rhosOC (L := L) rows gs t) =
      some (replayRhos v rows gs base t, tail) := by
  induction gs generalizing base t with
  | nil =>
    rw [memberCount, List.map_nil, List.sum_nil, Nat.zero_add]
    rw [rhosOC, consume_bind, consume_fp_block hL]
    simp only [Option.bind_some, consume, replayRhos]
  | cons g gs ih =>
    rw [memberCount_cons, Nat.add_assoc, positions_append, List.append_assoc]
    rw [rhosOC, consume_bind, consume_fp_block hL]
    dsimp only [Option.bind_some]
    rw [consume_bind, ih]
    simp only [Option.bind_some, consume, replayRhos]

/-- The actual tagged model replays every lambda and proximity scalar without
adding fresh points, at arbitrary fixed answers and an arbitrary fresh cursor. -/
theorem mrun_rhos {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (rows : ℕ)
    (gs : List RhoGroup) (base n : ℕ) (t : Tr) (log : List (QB L)) :
    mrun v (reaskL (positions base (memberCount gs + rows)) (rhosOC rows gs t)) n log =
      (replayRhos v rows gs base t, log) :=
  consume_mrun v _ _ _ [] (by simpa only [List.append_nil] using consume_rhos hL v rows gs base [] t) n log

theorem fpVec_split (v : ℕ → Dig) (base m n : ℕ) :
    fpVec v base (m + n) = fpVec v base m ++ fpVec v (base + m) n := by
  simp only [fpVec, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

theorem replayRhos_lengths (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    (replayRhos v rows gs base t).1.length = gs.length + 1 ∧
    (replayRhos v rows gs base t).2.1.length = gs.length := by
  induction gs generalizing base t with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    have h := ih (base + g.2.length) (replayFp v (positions base g.2.length) t).2
    dsimp only [replayRhos]
    simp only [List.length_cons]
    omega

theorem fpVec_take (v : ℕ → Dig) (base m n : ℕ) :
    (fpVec v base (m + n)).take m = fpVec v base m := by
  rw [fpVec_split]
  exact List.take_left' (fpVec_length v base m)

theorem fpVec_drop (v : ℕ → Dig) (base m n : ℕ) :
    (fpVec v base (m + n)).drop m = fpVec v (base + m) n := by
  rw [fpVec_split]
  exact List.drop_left' (fpVec_length v base m)

theorem replayFp_positions_values (v : ℕ → Dig) (base count : ℕ) (t : Tr) :
    (replayFp v (positions base count) t).1 = fpVec v base count :=
  replayFp_range v base count t

/-- The entire replayed combination list is the grouped lambdas, followed by
exactly the proximity vector at its own answer block. -/
theorem replayRhos_vectors (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    (replayRhos v rows gs base t).1 =
      groupRhosAux rows gs (fpVec v base (memberCount gs)) ++
        [fpVec v (base + memberCount gs) rows] := by
  induction gs generalizing base t with
  | nil =>
    simp only [replayRhos, replayFp_positions_values, memberCount, List.map_nil, List.sum_nil,
      groupRhosAux, List.nil_append, Nat.add_zero]
  | cons g gs ih =>
    dsimp only [replayRhos]
    rw [ih, replayFp_positions_values]
    rw [memberCount_cons, groupRhosAux, fpVec_take, fpVec_drop]
    simp only [List.cons_append, Nat.add_assoc]

theorem replayRhos_groups (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    (replayRhos v rows gs base t).1.take gs.length =
      groupRhosAux rows gs (fpVec v base (memberCount gs)) := by
  rw [replayRhos_vectors]
  exact List.take_left' (groupRhosAux_length rows gs _)

private theorem append_last_getD {α : Type} (xs : List α) (a fb : α) :
    (xs ++ [a]).getD xs.length fb = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, List.getD_cons_succ, ih]

theorem replayRhos_proximity (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    (replayRhos v rows gs base t).1.getD gs.length [] =
      fpVec v (base + memberCount gs) rows := by
  rw [replayRhos_vectors]
  have h := append_last_getD (groupRhosAux rows gs (fpVec v base (memberCount gs)))
    (fpVec v (base + memberCount gs) rows) []
  rw [groupRhosAux_length] at h
  exact h

/-- The reference claims supply the exact number of lambda answers. -/
theorem memberCount_pGroups (prm : PcsPrm) (T : ZK60.HonestOpen.Table) (cl : List ZClaim) :
    memberCount (ZK60.HonestOpen.pGroups prm T cl) = cl.length := by
  rw [memberCount, ZK60.HonestOpen.pGroups, groupZclaims_count]

/-- The exact replay block used by the PCS opener, with the check-end cursor
expressed by its lambda and physical-row counts. -/
theorem mrun_pcs_rhos {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (prm : PcsPrm)
    (T : ZK60.HonestOpen.Table) (cl : List ZClaim) (base n : ℕ) (t : Tr) (log : List (QB L)) :
    mrun v (reaskL ((List.range ((base + cl.length + T.rows.length) - base)).map (base + ·))
      (rhosOC T.rows.length (ZK60.HonestOpen.pGroups prm T cl) t)) n log =
      (replayRhos v T.rows.length (ZK60.HonestOpen.pGroups prm T cl) base t, log) := by
  have h := mrun_rhos hL v T.rows.length (ZK60.HonestOpen.pGroups prm T cl) base n t log
  rw [memberCount_pGroups] at h
  have hn : base + cl.length + T.rows.length - base = cl.length + T.rows.length := by omega
  rw [hn]
  exact h

/-- Named positions for the first query followed by a contiguous suffix. -/
theorem positions_succ (base n : ℕ) : positions base (n + 1) = base :: positions (base + 1) n := by
  rw [show n + 1 = 1 + n by omega, positions_append]
  rfl

/-- A complete fresh block consumes its contiguous answer coordinates and
adds exactly that many fresh points. The query labels remain in the real log. -/
theorem fresh_mrun_of_consume {Q D α : Type} (v : ℕ → D) (A : OC Q D α)
    (n k : ℕ) (a : α) (h : consume v (positions n k) A = some (a, [])) (log : List Q) :
    (mrun v (ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC.ofOC A) n log).1 = a ∧
    (mrun v (ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC.ofOC A) n log).2.length = log.length + k := by
  induction A generalizing n k log with
  | ret a0 =>
    rw [consume] at h
    have he := Option.some.inj h
    have ha := congrArg Prod.fst he
    have hp := congrArg Prod.snd he
    have hk : k = 0 := by
      have hh := congrArg List.length hp
      rw [positions_length, List.length_nil] at hh
      exact hh
    subst k
    exact ⟨ha, rfl⟩
  | ask q f ih =>
    cases k with
    | zero => cases h
    | succ k =>
      rw [positions_succ, consume] at h
      have hx := ih (v n) (n + 1) k h (log ++ [q])
      refine ⟨hx.1, ?_⟩
      change (mrun v (ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC.ofOC (f (v n)))
        (n + 1) (log ++ [q])).2.length = log.length + (k + 1)
      have hh := hx.2
      simp only [List.length_append, List.length_singleton] at hh
      omega

theorem replayFp_append_trace (v : ℕ → Dig) (ps qs : List ℕ) (t : Tr) :
    (replayFp v (ps ++ qs) t).2 = (replayFp v qs (replayFp v ps t).2).2 := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, replayFp, ih]

/-- The state after replay depends on the scalar count, not claim values. -/
theorem replayRhos_trace (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    (replayRhos v rows gs base t).2.2 =
      (replayFp v (positions base (memberCount gs + rows)) t).2 := by
  induction gs generalizing base t with
  | nil => simp only [replayRhos, memberCount, List.map_nil, List.sum_nil, Nat.zero_add]
  | cons g gs ih =>
    dsimp only [replayRhos]
    calc
      _ = (replayFp v (positions (base + g.2.length) (memberCount gs + rows))
          (replayFp v (positions base g.2.length) t).2).2 := ih _ _
      _ = (replayFp v (positions base g.2.length ++
          positions (base + g.2.length) (memberCount gs + rows)) t).2 :=
        (replayFp_append_trace v _ _ t).symm
      _ = (replayFp v (positions base (g.2.length + (memberCount gs + rows))) t).2 :=
        congrArg (fun ps => (replayFp v ps t).2) (positions_append base g.2.length (memberCount gs + rows)).symm
      _ = _ := by rw [memberCount_cons, Nat.add_assoc]


theorem replayRhos_mapped_groups {α : Type} (f : List Fp2 → α)
    (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    ((replayRhos v rows gs base t).1.map f).take gs.length =
      (groupRhosAux rows gs (fpVec v base (memberCount gs))).map f := by
  rw [replayRhos_vectors, List.map_append]
  exact List.take_left' (by rw [List.length_map, groupRhosAux_length])

theorem replayRhos_mapped_proximity {α : Type} (f : List Fp2 → α) (fb : α)
    (v : ℕ → Dig) (rows : ℕ) (gs : List RhoGroup) (base : ℕ) (t : Tr) :
    ((replayRhos v rows gs base t).1.map f).getD gs.length fb =
      f (fpVec v (base + memberCount gs) rows) := by
  rw [replayRhos_vectors, List.map_append, List.map_cons, List.map_nil]
  have h := append_last_getD ((groupRhosAux rows gs (fpVec v base (memberCount gs))).map f)
    (f (fpVec v (base + memberCount gs) rows)) fb
  rw [List.length_map, groupRhosAux_length] at h
  exact h

/-- The unchanged fresh-query suffix of the actual tagged PCS opener. -/
def openingSuffix {L : ℕ} (lv : List (Array Dig)) (prm : PcsPrm) (T : Table)
    (vecs : List (List Fp2)) (prox : List Fp2) (t : Tr) (c : ℕ) :
    TOC (QB L) Dig (OpeningZk × Tr) :=
  bindC (ofOC (absorbVecsOC vecs t)) c fun t1 c1 =>
  bindC (ofOC (jcAbOC t1 pcsProxLabel (prox.flatMap Fp2.toBytes))) c1 fun t2 c2 =>
  bindC (ofOC (jcChIdxOC t2 prm.nQ prm.nn)) c2 fun io _ =>
    ret (⟨vecs, prox,
      (io.getD ([], t2)).1.map fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j)⟩,
      (io.getD ([], t2)).2)

theorem pcsProveT_unfold {L : ℕ} (lv : List (Array Dig)) (prm : PcsPrm) (T : Table)
    (cl : List ZClaim) (t : Tr) (cChk cEnd c : ℕ) :
    pcsProveT (L := L) lv prm T cl t cChk cEnd c =
      bindC (reaskL ((List.range (cEnd - cChk)).map (cChk + ·)) (rhosOC T.rows.length (pGroups prm T cl) t)) c
        (fun rh c1 => openingSuffix lv prm T
          ((rh.1.map (fun rho => combVec (prm.n + prm.qPad) rho T.rows)).take (pGroups prm T cl).length)
          ((rh.1.map (fun rho => combVec (prm.n + prm.qPad) rho T.rows)).getD (pGroups prm T cl).length [])
          rh.2.2 c1) := by
  unfold pcsProveT openingSuffix
  rfl

/-- Cut the actual tagged opener at the end of its reasked scalar block. -/
theorem mrun_pcsProveT_after_rhos {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig)
    (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (cl : List ZClaim)
    (t : Tr) (base c n : ℕ) (log : List (QB L)) :
    let gs := pGroups prm T cl
    let r := replayRhos v T.rows.length gs base t
    mrun v (pcsProveT lv prm T cl t base (base + cl.length + T.rows.length) c) n log =
      mrun v (openingSuffix lv prm T
        ((r.1.map (fun rho => combVec (prm.n + prm.qPad) rho T.rows)).take gs.length)
        ((r.1.map (fun rho => combVec (prm.n + prm.qPad) rho T.rows)).getD gs.length []) r.2.2 c) n log := by
  dsimp only
  rw [pcsProveT_unfold, mrun_bindC]
  have h := mrun_pcs_rhos hL v prm T cl base n t log
  simp only [h, Nat.sub_self, Nat.add_zero]

/-- The grouped vectors, proximity vector and state supplied to the real fresh
suffix, all at arbitrary fixed answers rather than an honest-oracle subset. -/
theorem mrun_pcsProveT_split {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig)
    (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (cl : List ZClaim)
    (t : Tr) (base c n : ℕ) (log : List (QB L)) :
    let gs := pGroups prm T cl
    mrun v (pcsProveT lv prm T cl t base (base + cl.length + T.rows.length) c) n log =
      mrun v (openingSuffix lv prm T
        ((groupRhosAux T.rows.length gs (fpVec v base cl.length)).map
          (fun rho => combVec (prm.n + prm.qPad) rho T.rows))
        (combVec (prm.n + prm.qPad) (fpVec v (base + cl.length) T.rows.length) T.rows)
        (replayFp v (positions base (cl.length + T.rows.length)) t).2 c) n log := by
  dsimp only
  rw [mrun_pcsProveT_after_rhos hL, replayRhos_mapped_groups, replayRhos_mapped_proximity,
    replayRhos_trace, memberCount_pGroups]

/-- One group with two independent row weights requires two lambda answers. -/
def fixtureGroup : RhoGroup :=
  ([], [([Fp2.one, Fp2.zero], Fp2.one), ([Fp2.zero, Fp2.one], Fp2.one)])

theorem fixture_replay :
    mrun fixtureAnswers (reaskL (positions 42 4) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 [] =
      (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr, []) :=
  mrun_rhos (by decide) fixtureAnswers 2 [fixtureGroup] 42 1000 fixtureTr []

theorem fixture_groups :
    (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr).1.take 1 = [[Fp2.one, Block.fp2U]] := by
  have h := replayRhos_groups fixtureAnswers 2 [fixtureGroup] 42 fixtureTr
  simp only [List.length_cons, List.length_nil] at h
  rw [h]
  decide +kernel

theorem fixture_proximity :
    (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr).1.getD 1 [] = [Fp2.one, Fp2.one] := by
  have h := replayRhos_proximity fixtureAnswers 2 [fixtureGroup] 42 fixtureTr
  simp only [List.length_cons, List.length_nil] at h
  rw [h]
  decide +kernel

theorem fixture_state_counter :
    (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr).2.2.counter = 4 := by
  rw [replayRhos_trace]
  decide +kernel

/-- Fresh scalar blocks are counted exactly, unlike replayed scalar blocks. -/
theorem fixture_fresh_count :
    (mrun fixtureAnswers (ofOC (jcChVecOC (L := 64) fixtureTr 2)) 42 []).2.length = 2 := by
  have h := consume_fp_block (L := 64) (by decide) fixtureAnswers 42 2 [] fixtureTr
  simp only [List.append_nil] at h
  exact (fresh_mrun_of_consume fixtureAnswers _ 42 2 _ h []).2

/-- Counting groups rather than group members misses one lambda answer and
incorrectly turns the final scalar query into a fresh query. -/
theorem fixture_undercount_fresh :
    (mrun fixtureAnswers (reaskL (positions 42 3) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 []).2.length = 1 := by
  decide +kernel

theorem fixture_full_no_fresh :
    (mrun fixtureAnswers (reaskL (positions 42 4) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 []).2.length = 0 := by
  rw [fixture_replay]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 47 ≤ (64 : ℕ) ∧ memberCount [fixtureGroup] = 2 ∧ fixtureGroup.2.length = 2
  honestAccepts _ :=
    (mrun fixtureAnswers (reaskL (positions 42 4) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 [] =
      (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr, [])) ∧
    (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr).1.take 1 = [[Fp2.one, Block.fp2U]] ∧
    (replayRhos fixtureAnswers 2 [fixtureGroup] 42 fixtureTr).1.getD 1 [] = [Fp2.one, Fp2.one] ∧
    (mrun fixtureAnswers (ofOC (jcChVecOC (L := 64) fixtureTr 2)) 42 []).2.length = 2 ∧
    (mrun fixtureAnswers (reaskL (positions 42 3) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 []).2.length = 1 ∧
    (mrun fixtureAnswers (reaskL (positions 42 4) (rhosOC (L := 64) 2 [fixtureGroup] fixtureTr)) 1000 []).2.length = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, rfl, rfl⟩, fixture_replay, fixture_groups, fixture_proximity,
    fixture_fresh_count, fixture_undercount_fresh, fixture_full_no_fresh⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay
