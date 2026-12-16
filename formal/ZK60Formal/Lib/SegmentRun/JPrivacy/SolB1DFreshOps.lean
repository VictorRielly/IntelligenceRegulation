/-
Exact fresh-query evaluation of retained endpoint PCS opening operations.
Absorbs preserve the transcript counter, and all message-size conditions are
proved from vector lengths before exact fresh-query counts are used.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFreshOps

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.HonestOpen (Table combVec combVec_length pGroups)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (pcsProveT)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged (TOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ofOC bindC ret mrun_bindC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (absorbVecsOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocFoldl)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (readPath)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcIdxLoopOC jcChIdxOC)
open ZK60.J.Run (jOpsOC)

/-- An absorb changes only the state digest. -/
def absorbAnswer (t : Tr) (d : Dig) : Tr := { t with state := d }

theorem absorb_size (st : Dig) (label payload : List UInt8) :
    (absorbMsg st label payload).length = 48 + label.length + payload.length := by
  simp only [absorbMsg, List.length_append, List.Vector.toList_length, le64_length]
  omega

theorem consume_absorb {L : ℕ} (v : ℕ → Dig) (p : ℕ) (tail : List ℕ)
    (t : Tr) (label payload : List UInt8) (hfit : 48 + label.length + payload.length ≤ L) :
    consume v (p :: tail) (jcAbOC (L := L) t label payload) = some (absorbAnswer t (v p), tail) := by
  have hm : (absorbMsg t.state label payload).length ≤ L := by rw [absorb_size]; exact hfit
  unfold jcAbOC
  rw [jOpsOC, dite_eq_left hm]
  simp only [consume, jOpsOC, absorbAnswer]

def absorbRun (v : ℕ → Dig) : ℕ → ℕ → Tr → Tr
  | _, 0, t => t
  | base, n + 1, t => absorbRun v (base + 1) n (absorbAnswer t (v base))

/-- One actual absorb for every serialized vector; unused answer positions
remain available to the following operation. -/
theorem consume_absorbVecs {L : ℕ} (v : ℕ → Dig) (vs : List (List Fp2))
    (hfit : ∀ x ∈ vs, 48 + pcsVecLabel.length + 16 * x.length ≤ L)
    (base : ℕ) (tail : List ℕ) (t : Tr) :
    consume v (positions base vs.length ++ tail) (absorbVecsOC (L := L) vs t) =
      some (absorbRun v base vs.length t, tail) := by
  induction vs generalizing base t with
  | nil => simp only [List.length_nil, positions, List.range_zero, List.map_nil, List.nil_append,
      absorbVecsOC, ocFoldl, consume, absorbRun]
  | cons x xs ih =>
    have hx : 48 + pcsVecLabel.length + (x.flatMap Fp2.toBytes).length ≤ L := by
      rw [flatMap_toBytes_length]; exact hfit x List.mem_cons_self
    have ht : ∀ y ∈ xs, 48 + pcsVecLabel.length + 16 * y.length ≤ L :=
      fun y hy => hfit y (List.mem_cons_of_mem x hy)
    rw [List.length_cons, positions_succ, List.cons_append, absorbVecsOC, ocFoldl, consume_bind,
      consume_absorb v base _ t pcsVecLabel _ hx]
    dsimp only [Option.bind_some]
    have h := ih ht (base + 1) (absorbAnswer t (v base))
    change _ = some (absorbRun v (base + 1) xs.length (absorbAnswer t (v base)), tail)
    exact h

theorem endpoint_vec_fit {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : List Fp2) (hx : x.length = 4096 + 256) :
    48 + pcsVecLabel.length + 16 * x.length ≤ L := by
  rw [hx]
  have hl : pcsVecLabel.length = 7 := rfl
  rw [hl]
  omega

theorem endpoint_prox_fit {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : List Fp2) (hx : x.length = 4096 + 256) :
    48 + pcsProxLabel.length + (x.flatMap Fp2.toBytes).length ≤ L := by
  rw [flatMap_toBytes_length, hx]
  have hl : pcsProxLabel.length = 8 := rfl
  rw [hl]
  omega

def sqDigests (v : ℕ → Dig) (base count : ℕ) : List Dig := (positions base count).map v

theorem sqDigests_succ (v : ℕ → Dig) (base count : ℕ) :
    sqDigests v base (count + 1) = v base :: sqDigests v (base + 1) count := by
  rw [sqDigests, positions_succ, List.map_cons]
  rfl

theorem idxOf_cons_long (bound rem : ℕ) (d : Dig) (ds : List Dig) (h : 4 ≤ rem) :
    idxOf bound rem (d :: ds) = idxVals bound d ++ idxOf bound (rem - 4) ds := by
  unfold idxOf
  rw [List.flatMap_cons, List.take_append, idxVals_length,
    List.take_of_length_le (show (idxVals bound d).length ≤ rem by rw [idxVals_length]; exact h)]

/-- Exact index-loop consumption, with enough fuel and the exact required
number of four-index squeeze answers. -/
theorem consume_idxLoop {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (bound : ℕ) :
    ∀ (m fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ) (base : ℕ) (tail : List ℕ),
    0 < rem → rem ≤ 4 * m → 4 * m < rem + 4 → m ≤ fuel →
    consume v (positions base m ++ tail) (jcIdxLoopOC (L := L) bound fuel t rem acc) =
      some ((acc ++ idxOf bound rem (sqDigests v base m),
        (replayFp v (positions base m) t).2), tail)
  | 0, _, _, rem, _, _, _, h0, h1, _, _ => by omega
  | m + 1, 0, _, _, _, _, _, _, _, _, hf => by omega
  | m + 1, fuel + 1, t, rem, acc, base, tail, h0, h1, h2, hf => by
    have hr0 : ¬ rem = 0 := by omega
    rw [jcIdxLoopOC, ite_eq_right hr0, consume_bind, positions_succ, List.cons_append, consume_sq hL]
    dsimp only [Option.bind_some]
    by_cases h4 : rem ≤ 4
    · have hm : m = 0 := by omega
      subst m
      rw [ite_eq_left h4]
      simp only [positions, List.range_zero, List.map_nil, List.nil_append, consume,
        sqDigests, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
        List.append_nil, idxOf, List.flatMap_cons, List.flatMap_nil, idxVals, replayFp, Nat.add_zero]
    · rw [ite_eq_right h4, consume_idxLoop hL v bound m fuel (advance t (v base)) (rem - 4)
        (acc ++ (chunks8 (v base)).map (fun x => leNat x &&& (bound - 1))) (base + 1) tail
        (by omega) (by omega) (by omega) (by omega)]
      rw [sqDigests_succ, idxOf_cons_long bound rem _ _ (by omega)]
      simp only [replayFp, List.append_assoc, idxVals]

/-- The retained endpoint challenge reads exactly64 digests and returns all256
original indices, including repetitions, at domain2^14. -/
theorem consume_endpoint_indices {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (base : ℕ)
    (tail : List ℕ) (t : Tr) :
    consume v (positions base 64 ++ tail) (jcChIdxOC (L := L) t 256 (2 ^ 14)) =
      some (some (indexList v base, (replayFp v (positions base 64) t).2), tail) := by
  unfold jcChIdxOC
  rw [ite_eq_left (by decide), consume_bind,
    consume_idxLoop hL v (2 ^ 14) 64 256 t 256 [] base tail (by decide) (by decide) (by decide) (by decide)]
  simp only [Option.bind_some, consume, List.nil_append]
  rfl

private theorem bind_fields {Q D α β : Type} (v : ℕ → D) (A : TOC Q D α)
    (f : α → ℕ → TOC Q D β) (c n k j : ℕ) (a : α) (b : β)
    (ha : ∀ log, (mrun v A n log).1 = a ∧ (mrun v A n log).2.length = log.length + k)
    (hf : ∀ log, (mrun v (f a (c + k)) (n + k) log).1 = b ∧
      (mrun v (f a (c + k)) (n + k) log).2.length = log.length + j) (log : List Q) :
    (mrun v (bindC A c f) n log).1 = b ∧
    (mrun v (bindC A c f) n log).2.length = log.length + (k + j) := by
  have hA := ha log
  have hF := hf (mrun v A n log).2
  have hd : (mrun v A n log).2.length - log.length = k := by omega
  rw [mrun_bindC, hA.1, hd]
  refine ⟨hF.1, hF.2.trans ?_⟩
  rw [hA.2, Nat.add_assoc]

/-- The exact retained-endpoint opening and transcript from fresh answers. -/
def endpointResult (v : ℕ → Dig) (lv : List (Array Dig)) (T : Table)
    (vecs : List (List Fp2)) (prox : List Fp2) (t : Tr) (base : ℕ) : OpeningZk × Tr :=
  let tA := absorbRun v base vecs.length t
  let tP := absorbAnswer tA (v (base + vecs.length))
  let start := base + vecs.length + 1
  (⟨vecs, prox, (indexList v start).map fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j)⟩,
    (replayFp v (positions start 64) tP).2)

/-- Compose the actual suffix before specializing its index parameters. -/
private theorem openingSuffix_fields {L : ℕ} (v : ℕ → Dig)
    (lv : List (Array Dig)) (prm : PcsPrm) (T : Table)
    (vecs : List (List Fp2)) (prox : List Fp2) (t tA tP : Tr)
    (idx : List ℕ) (tI : Tr) (c n k : ℕ)
    (ha : ∀ (l : List (QB L)), (mrun v (ofOC (absorbVecsOC vecs t)) n l).1 = tA ∧
      (mrun v (ofOC (absorbVecsOC vecs t)) n l).2.length = l.length + vecs.length)
    (hp : ∀ (l : List (QB L)), (mrun v (ofOC (jcAbOC tA pcsProxLabel (prox.flatMap Fp2.toBytes))) (n + vecs.length) l).1 = tP ∧
      (mrun v (ofOC (jcAbOC tA pcsProxLabel (prox.flatMap Fp2.toBytes))) (n + vecs.length) l).2.length = l.length + 1)
    (hi : ∀ (l : List (QB L)), (mrun v (ofOC (jcChIdxOC tP prm.nQ prm.nn)) (n + vecs.length + 1) l).1 = some (idx, tI) ∧
      (mrun v (ofOC (jcChIdxOC tP prm.nQ prm.nn)) (n + vecs.length + 1) l).2.length = l.length + k)
    (log : List (QB L)) :
    (mrun v (openingSuffix lv prm T vecs prox t c) n log).1 =
      (⟨vecs, prox, idx.map (fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j))⟩, tI) ∧
    (mrun v (openingSuffix lv prm T vecs prox t c) n log).2.length = log.length + (vecs.length + (1 + k)) := by
  let result : OpeningZk × Tr :=
    (⟨vecs, prox, idx.map (fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j))⟩, tI)
  let fidx (t2 : Tr) : Option (List ℕ × Tr) → ℕ → TOC (QB L) Dig (OpeningZk × Tr) :=
    fun io _ => ret (⟨vecs, prox, (io.getD ([], t2)).1.map
      (fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j))⟩, (io.getD ([], t2)).2)
  let fprox (t2 : Tr) (c2 : ℕ) : TOC (QB L) Dig (OpeningZk × Tr) :=
    bindC (ofOC (jcChIdxOC (L := L) t2 prm.nQ prm.nn)) c2 (fidx t2)
  let fvec (t1 : Tr) (c1 : ℕ) : TOC (QB L) Dig (OpeningZk × Tr) :=
    bindC (ofOC (jcAbOC (L := L) t1 pcsProxLabel (prox.flatMap Fp2.toBytes))) c1 fprox
  unfold openingSuffix
  refine bind_fields v (ofOC (absorbVecsOC (L := L) vecs t)) fvec c n vecs.length (1 + k) tA result ha ?_ log
  intro l1
  refine bind_fields v (ofOC (jcAbOC (L := L) tA pcsProxLabel (prox.flatMap Fp2.toBytes))) fprox
    (c + vecs.length) (n + vecs.length) 1 k tP result hp ?_ l1
  intro l2
  refine bind_fields v (ofOC (jcChIdxOC (L := L) tP prm.nQ prm.nn)) (fidx tP)
    (c + vecs.length + 1) (n + vecs.length + 1) k 0 (some (idx, tI)) result hi ?_ l2
  intro l3
  simp only [fidx, mrun, Option.getD_some, Nat.add_zero]
  exact ⟨rfl, True.intro⟩

/-- Exact result and fresh-point count of the unchanged retained-endpoint
suffix. Message fits are discharged from the actual vector dimensions. -/
theorem openingSuffix_endpoint {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig)
    (lv : List (Array Dig)) (T : Table) (vecs : List (List Fp2)) (prox : List Fp2)
    (hvec : ∀ x ∈ vecs, x.length = 4096 + 256) (hprox : prox.length = 4096 + 256)
    (t : Tr) (c n : ℕ) (log : List (QB L)) :
    (mrun v (openingSuffix lv shdP_stgPrm T vecs prox t c) n log).1 = endpointResult v lv T vecs prox t n ∧
    (mrun v (openingSuffix lv shdP_stgPrm T vecs prox t c) n log).2.length = log.length + (vecs.length + 65) := by
  have h47 : 47 ≤ L := le_trans (by decide : 47 ≤ 2 ^ 20) hL
  let tA := absorbRun v n vecs.length t
  let tP := absorbAnswer tA (v (n + vecs.length))
  let start := n + vecs.length + 1
  let tI := (replayFp v (positions start 64) tP).2
  have hfit : ∀ x ∈ vecs, 48 + pcsVecLabel.length + 16 * x.length ≤ L :=
    fun x hx => endpoint_vec_fit hL x (hvec x hx)
  have ha (l : List (QB L)) :
      (mrun v (ofOC (absorbVecsOC vecs t)) n l).1 = tA ∧
      (mrun v (ofOC (absorbVecsOC vecs t)) n l).2.length = l.length + vecs.length := by
    apply fresh_mrun_of_consume v (absorbVecsOC (L := L) vecs t) n vecs.length tA
    simpa only [List.append_nil] using consume_absorbVecs v vecs hfit n [] t
  have hp (l : List (QB L)) :
      (mrun v (ofOC (jcAbOC tA pcsProxLabel (prox.flatMap Fp2.toBytes))) (n + vecs.length) l).1 = tP ∧
      (mrun v (ofOC (jcAbOC tA pcsProxLabel (prox.flatMap Fp2.toBytes))) (n + vecs.length) l).2.length = l.length + 1 := by
    apply fresh_mrun_of_consume v (jcAbOC (L := L) tA pcsProxLabel (prox.flatMap Fp2.toBytes)) (n + vecs.length) 1 tP
    have hpos : positions (n + vecs.length) 1 = [n + vecs.length] := by
      rw [positions_succ]
      rfl
    rw [hpos]
    exact consume_absorb v _ [] tA pcsProxLabel _ (endpoint_prox_fit hL prox hprox)
  have hi (l : List (QB L)) :
      (mrun v (ofOC (jcChIdxOC tP 256 (2 ^ 14))) start l).1 = some (indexList v start, tI) ∧
      (mrun v (ofOC (jcChIdxOC tP 256 (2 ^ 14))) start l).2.length = l.length + 64 := by
    apply fresh_mrun_of_consume v (jcChIdxOC (L := L) tP 256 (2 ^ 14)) start 64 (some (indexList v start, tI))
    simpa only [List.append_nil] using consume_endpoint_indices h47 v start [] tP
  exact openingSuffix_fields v lv shdP_stgPrm T vecs prox t tA tP
    (indexList v start) tI c n 64 ha hp hi log



/-- Complete retained-endpoint PCS model output, with all message-size facts
supplied by the actual serialized combination construction. -/
theorem pcsProveT_endpoint {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig)
    (lv : List (Array Dig)) (T : Table) (cl : List ZClaim) (t : Tr)
    (base c n : ℕ) (log : List (QB L)) :
    let gs := pGroups shdP_stgPrm T cl
    let vecs := (groupRhosAux T.rows.length gs (fpVec v base cl.length)).map
      (fun rho => combVec (4096 + 256) rho T.rows)
    let prox := combVec (4096 + 256) (fpVec v (base + cl.length) T.rows.length) T.rows
    let tr := (replayFp v (positions base (cl.length + T.rows.length)) t).2
    (mrun v (pcsProveT lv shdP_stgPrm T cl t base (base + cl.length + T.rows.length) c) n log).1 =
      endpointResult v lv T vecs prox tr n ∧
    (mrun v (pcsProveT lv shdP_stgPrm T cl t base (base + cl.length + T.rows.length) c) n log).2.length =
      log.length + (gs.length + 65) := by
  intro gs vecs prox tr
  have h47 : 47 ≤ L := le_trans (by decide : 47 ≤ 2 ^ 20) hL
  have hv : ∀ x ∈ vecs, x.length = 4096 + 256 := by
    intro x hx
    obtain ⟨rho, _, rfl⟩ := List.mem_map.mp hx
    exact combVec_length _ _ _
  have hp : prox.length = 4096 + 256 := combVec_length _ _ _
  have hg : vecs.length = gs.length := by
    rw [List.length_map, groupRhosAux_length]
  have h := openingSuffix_endpoint hL v lv T vecs prox hv hp tr c n log
  rw [hg] at h
  have hs := mrun_pcsProveT_split h47 v lv shdP_stgPrm T cl t base c n log
  have hn : shdP_stgPrm.n + shdP_stgPrm.qPad = 4096 + 256 := rfl
  rw [hn] at hs
  rw [hs]
  exact h

/-- Absorbing vectors preserves the incoming squeeze counter. -/
theorem absorbRun_counter (v : ℕ → Dig) (base count : ℕ) (t : Tr) :
    (absorbRun v base count t).counter = t.counter := by
  induction count generalizing base t with
  | zero => rfl
  | succ count ih =>
    rw [absorbRun, ih]
    rfl

/-- Each replayed scalar answer advances the squeeze counter once. -/
theorem replayFp_counter (v : ℕ → Dig) (ps : List ℕ) (t : Tr) :
    (replayFp v ps t).2.counter = t.counter + UInt64.ofNat ps.length := by
  induction ps generalizing t with
  | nil => exact (UInt64.add_zero t.counter).symm
  | cons p ps ih =>
    simp only [replayFp, ih, advance, List.length_cons]
    rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
    rfl

theorem endpointResult_counter (v : ℕ → Dig) (lv : List (Array Dig)) (T : Table)
    (vecs : List (List Fp2)) (prox : List Fp2) (t : Tr) (base : ℕ) :
    (endpointResult v lv T vecs prox t base).2.counter = t.counter + 64 := by
  simp only [endpointResult, replayFp_counter, positions_length, absorbAnswer, absorbRun_counter]
  rfl

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.RunShape (classifySpecP)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (fixtureClaims fixtureInput)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows (fixtureBase fixtureCoins fixtureL2)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jIncCoinsToRand)

/-- The fixture retains a nonzero incoming squeeze counter. -/
def fixtureStart : Tr := ⟨zeroDig, 7, none⟩

/-- The concrete admitted-input table is kept opaque during model composition. -/
@[irreducible] noncomputable def fixtureTable : Table :=
  shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13

def fixtureExecClaims : List ZClaim := (fixtureClaims 33 3).map toZClaim

/-- The full actual tagged opener equation at the admitted-input fixture. -/
def fixturePcsCorrect : Prop :=
  let gs := pGroups shdP_stgPrm fixtureTable fixtureExecClaims
  let vecs := (groupRhosAux fixtureTable.rows.length gs
    (fpVec fixtureAnswers 0 fixtureExecClaims.length)).map
      (fun rho => combVec (4096 + 256) rho fixtureTable.rows)
  let prox := combVec (4096 + 256)
    (fpVec fixtureAnswers fixtureExecClaims.length fixtureTable.rows.length) fixtureTable.rows
  let tr := (replayFp fixtureAnswers
    (positions 0 (fixtureExecClaims.length + fixtureTable.rows.length)) fixtureStart).2
  (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) [] shdP_stgPrm fixtureTable fixtureExecClaims
    fixtureStart 0 (fixtureExecClaims.length + fixtureTable.rows.length) 1000) 1000 []).1 =
      endpointResult fixtureAnswers [] fixtureTable vecs prox tr 1000 ∧
  (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) [] shdP_stgPrm fixtureTable fixtureExecClaims
    fixtureStart 0 (fixtureExecClaims.length + fixtureTable.rows.length) 1000) 1000 []).2.length = gs.length + 65

theorem fixture_pcs_exact : fixturePcsCorrect := by
  have h := pcsProveT_endpoint (L := 2 ^ 20) (by decide) fixtureAnswers [] fixtureTable
    fixtureExecClaims fixtureStart 0 1000 1000 []
  simpa only [Nat.zero_add, List.length_nil, fixturePcsCorrect] using h

theorem fixture_indices_fresh_count :
    (mrun fixtureAnswers (ofOC (jcChIdxOC (L := 64) fixtureStart 256 (2 ^ 14))) 42 []).2.length = 64 := by
  have hc := consume_endpoint_indices (L := 64) (by decide) fixtureAnswers 42 [] fixtureStart
  simp only [List.append_nil] at hc
  exact (fresh_mrun_of_consume fixtureAnswers (jcChIdxOC (L := 64) fixtureStart 256 (2 ^ 14))
    42 64 _ hc []).2

theorem fixture_absorb_counter :
    (mrun fixtureAnswers (ofOC (jcAbOC (L := 64) fixtureStart [] [])) 42 []).1.counter = 7 ∧
    (mrun fixtureAnswers (ofOC (jcAbOC (L := 64) fixtureStart [] [])) 42 []).2.length = 1 := by
  have hc := consume_absorb (L := 64) fixtureAnswers 42 [] fixtureStart [] [] (by decide)
  have hp : positions 42 1 = [42] := by rw [positions_succ]; rfl
  rw [← hp] at hc
  have h := fresh_mrun_of_consume fixtureAnswers (jcAbOC (L := 64) fixtureStart [] [])
    42 1 (absorbAnswer fixtureStart (fixtureAnswers 42)) hc []
  rw [h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- Omitting the message-fit condition invalidates an exact one-query claim. -/
theorem fixture_oversize_no_query :
    (mrun fixtureAnswers (ofOC (jcAbOC (L := 47) fixtureStart [] [])) 42 []).2.length = 0 := by
  have hm : ¬ (absorbMsg fixtureStart.state [] []).length ≤ 47 := by rw [absorb_size]; decide
  unfold jcAbOC
  rw [jOpsOC, dite_eq_right hm]
  rfl

def fixtureWords : List Fp2 := List.replicate (4096 + 256) Fp2.one

theorem fixture_words_fit :
    48 + pcsVecLabel.length + 16 * fixtureWords.length ≤ 2 ^ 20 ∧
    48 + pcsProxLabel.length + (fixtureWords.flatMap Fp2.toBytes).length ≤ 2 ^ 20 := by
  have hl : fixtureWords.length = 4096 + 256 := List.length_replicate
  exact ⟨endpoint_vec_fit (by decide) fixtureWords hl, endpoint_prox_fit (by decide) fixtureWords hl⟩

/-- Shifting the fresh cursor by an omitted absorb changes the ordered sample. -/
theorem fixture_shifted_indices_wrong : indexList fixtureAnswers 42 ≠ indexList fixtureAnswers 43 := by
  decide +kernel

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    fixtureStart.counter = 7 ∧ fixtureWords.length = 4096 + 256
  honestAccepts _ := fixturePcsCorrect ∧
    (mrun fixtureAnswers (ofOC (jcChIdxOC (L := 64) fixtureStart 256 (2 ^ 14))) 42 []).2.length = 64 ∧
    ((mrun fixtureAnswers (ofOC (jcAbOC (L := 64) fixtureStart [] [])) 42 []).1.counter = 7 ∧
      (mrun fixtureAnswers (ofOC (jcAbOC (L := 64) fixtureStart [] [])) 42 []).2.length = 1) ∧
    (48 + pcsVecLabel.length + 16 * fixtureWords.length ≤ 2 ^ 20 ∧
      48 + pcsProxLabel.length + (fixtureWords.flatMap Fp2.toBytes).length ≤ 2 ^ 20) ∧
    (mrun fixtureAnswers (ofOC (jcAbOC (L := 47) fixtureStart [] [])) 42 []).2.length = 0 ∧
    indexList fixtureAnswers 42 ≠ indexList fixtureAnswers 43

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, rfl, List.length_replicate⟩, fixture_pcs_exact,
    fixture_indices_fresh_count, fixture_absorb_counter, fixture_words_fit,
    fixture_oversize_no_query, fixture_shifted_indices_wrong⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFreshOps
