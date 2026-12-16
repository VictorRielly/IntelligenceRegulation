/-
Stored-array Merkle paths and native cached-tree openings for endpoint models.
The cache reads the actual stored arrays, including their zero fallback.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFreshOps

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DPaths

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (openA openH)
open ZK60.HonestOpen (Table pGroups combVec ofOZ ofOCol)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay (positions)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFreshOps (endpointResult pcsProveT_endpoint)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (tableOpen)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (pcsProveT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (AllRet allRet_true allRet_bind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (readPath readRoot treeLevelsOC LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open private sibIdx sibIdx_lt from ZK60Formal.HonestShieldZKProg

/-- Read a native cache from the stored levels, without recomputing a hash. -/
def cache : (d : ℕ) → List (Array Dig) → MerkleLevels d
  | 0, lv => .root ((lv.headD #[])[0]?.getD zeroDig)
  | d + 1, lv => .layer (fun j => (lv.headD #[])[j.val]?.getD zeroDig) (cache d lv.tail)

/-- Path equality needs the number of levels and a bounded index, but no
array-size or oracle-consistency premise. -/
theorem cache_path : ∀ (d : ℕ) (lv : List (Array Dig)), lv.length = d + 1 →
    ∀ (j : ℕ) (hj : j < 2 ^ d), readPath zeroDig lv j = (cache d lv).path j hj
  | 0, lv, hl, j, hj => by
    cases lv with
    | nil => simp only [List.length_nil] at hl; omega
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => simp only [List.length_cons] at hl; omega
  | d + 1, [], hl, _, _ => by simp only [List.length_nil] at hl; omega
  | d + 1, [x], hl, _, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | d + 1, x :: y :: ys, hl, j, hj => by
    have ht : (y :: ys).length = d + 1 := by simp only [List.length_cons] at hl ⊢; omega
    have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ'] at hj; omega
    rw [readPath]
    change _ :: _ = _ :: (cache d (y :: ys)).path (j / 2) _
    rw [cache_path d (y :: ys) ht (j / 2) hj2]
    rfl

theorem cache_pathD (d : ℕ) (lv : List (Array Dig)) (hl : lv.length = d + 1)
    (j : ℕ) (hj : j < 2 ^ d) : readPath zeroDig lv j = (cache d lv).pathD j := by
  rw [MerkleLevels.pathD, dite_eq_left hj]
  exact cache_path d lv hl j hj

/-- The cached root is the stored root, retaining the same zero fallback. -/
theorem cache_root : ∀ (d : ℕ) (lv : List (Array Dig)), lv.length = d + 1 →
    (cache d lv).getRoot = (readRoot lv).getD zeroDig
  | 0, [], hl => by simp only [List.length_nil] at hl; omega
  | 0, [x], _ => rfl
  | 0, x :: y :: ys, hl => by simp only [List.length_cons] at hl; omega
  | d + 1, [], hl => by simp only [List.length_nil] at hl; omega
  | d + 1, [x], hl => by simp only [List.length_cons, List.length_nil] at hl; omega
  | d + 1, x :: y :: ys, hl => by
    have ht : (y :: ys).length = d + 1 := by simp only [List.length_cons] at hl ⊢; omega
    rw [cache, MerkleLevels.getRoot, List.tail_cons, cache_root d (y :: ys) ht]
    simp only [readRoot, List.getLast?_cons_cons]

/-- A structural return invariant holds under arbitrary fresh model answers. -/
theorem allRet_mrun_ofOC {Q D α : Type} (P : α → Prop) (v : ℕ → D)
    (A : OC Q D α) (h : AllRet P A) (n : ℕ) (log : List Q) :
    P (mrun v (ofOC A) n log).1 := by
  induction A generalizing n log with
  | ret a => exact h
  | ask q f ih => exact ih (v n) (h (v n)) (n + 1) (log ++ [q])

/-- The actual stored-tree program always returns exactly depth+1 levels. -/
theorem treeLevels_allRet_length {L : ℕ} (nodeQ : Dig → Dig → HIn) (fb : Dig) :
    ∀ (d : ℕ) (cur : Array Dig),
    AllRet (fun lv : List (Array Dig) => lv.length = d + 1) (treeLevelsOC (L := L) nodeQ fb d cur)
  | 0, cur => rfl
  | d + 1, cur => by
    rw [treeLevelsOC]
    apply allRet_bind (allRet_true _)
    intro up _
    apply allRet_bind (treeLevels_allRet_length nodeQ fb d up)
    intro lv hl
    show (cur :: lv).length = d + 1 + 1
    rw [List.length_cons, hl]

theorem treeLevels_mrun_length {L : ℕ} (v : ℕ → Dig) (nodeQ : Dig → Dig → HIn)
    (fb : Dig) (d : ℕ) (cur : Array Dig) (n : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (treeLevelsOC nodeQ fb d cur)) n log).1.length = d + 1 :=
  allRet_mrun_ofOC _ v _ (treeLevels_allRet_length nodeQ fb d cur) n log

/-- The full actual table-tree constructor has the same level-count invariant. -/
theorem tableTree_allRet_length {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)
    (tag : MTag) (d : ℕ) (T : Table) :
    AllRet (fun lv : List (Array Dig) => lv.length = d + 1) (tableTreeOC lo tag d T) := by
  unfold tableTreeOC
  apply allRet_bind (allRet_true _)
  intro ls _
  exact treeLevels_allRet_length _ zeroDig d ls.toArray

theorem tableTree_mrun_length {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)
    (v : ℕ → Dig) (tag : MTag) (d : ℕ) (T : Table) (n : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lo tag d T)) n log).1.length = d + 1 :=
  allRet_mrun_ofOC _ v _ (tableTree_allRet_length lo tag d T) n log

/-- Convert the exact endpoint model result to the original-order wire opening. -/
theorem endpointResult_tableOpen (v : ℕ → Dig) (lv : List (Array Dig)) (hl : lv.length = 15)
    (T : Table) (rows : ℕ) (cl : List Block.ZClaim) (lams prox : List Fp2)
    (t : Tr) (base : ℕ) :
    let vecs := (groupRhosAux rows (pGroups shdP_stgPrm T (cl.map toZClaim)) lams).map
      (fun rho => combVec (4096 + 256) rho T.rows)
    ofOZ (endpointResult v lv T vecs (combVec (4096 + 256) prox T.rows) t base).1 =
      tableOpen rows T cl lams prox (indices v (base + vecs.length + 1)) (cache 14 lv) := by
  intro vecs
  unfold endpointResult ofOZ tableOpen
  dsimp only
  apply ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen.opening_eq
  · rfl
  · rfl
  · dsimp only
    rw [List.map_map, ← indices_map v (base + vecs.length + 1)]
    apply congrArg List.ofFn
    funext j
    dsimp only [Function.comp_def]
    rw [cache_pathD 14 lv hl (indices v (base + vecs.length + 1) j).val
      (indices v (base + vecs.length + 1) j).isLt]

/-- Group counts depend on claim parts, not the private claim values. -/
theorem group_count_of_parts (rows : ℕ) (cl ref : List Block.ZClaim)
    (h : cl.map Block.ZClaim.parts = ref.map Block.ZClaim.parts) :
    (groupZclaims (cl.map toZClaim) rows 12).length =
      (groupZclaims (ref.map toZClaim) rows 12).length := by
  have hh := congrArg List.length (groupZclaims_rw_eq_of_parts rows 12 h)
  simpa only [List.length_map] using hh

/-- The whole tagged PCS model returns the wire opening read from the native
cache, with draw coordinates determined by reference metadata alone. -/
theorem pcsProveT_tableOpen {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig)
    (lv : List (Array Dig)) (hl : lv.length = 15) (T : Table) (rows : ℕ) (hr : T.rows.length = rows)
    (cl ref : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = ref.map Block.ZClaim.parts)
    (t : Tr) (base c n : ℕ) (log : List (QB L)) :
    ofOZ (mrun v (pcsProveT lv shdP_stgPrm T (cl.map toZClaim) t base
      (base + ref.length + rows) c) n log).1.1 =
    tableOpen rows T cl (fpVec v base ref.length) (fpVec v (base + ref.length) rows)
      (indices v (n + (groupZclaims (ref.map toZClaim) rows 12).length + 1)) (cache 14 lv) := by
  have hlen : cl.length = ref.length := by
    have h := congrArg List.length hparts
    simpa only [List.length_map] using h
  have hg := group_count_of_parts rows cl ref hparts
  have h := (pcsProveT_endpoint hL v lv T (cl.map toZClaim) t base c n log).1
  have hc : (cl.map toZClaim).length = ref.length := by rw [List.length_map, hlen]
  rw [hc, hr] at h
  rw [h]
  have he := endpointResult_tableOpen v lv hl T rows cl (fpVec v base ref.length)
    (fpVec v (base + ref.length) rows)
    (replayFp v (positions base (ref.length + rows)) t).2 n
  have hgs : pGroups shdP_stgPrm T (cl.map toZClaim) = groupZclaims (cl.map toZClaim) rows 12 := by
    unfold pGroups
    rw [hr]
    rfl
  have hcount : ((groupRhosAux rows (pGroups shdP_stgPrm T (cl.map toZClaim))
      (fpVec v base ref.length)).map (fun rho => combVec (4096 + 256) rho T.rows)).length =
      (groupZclaims (ref.map toZClaim) rows 12).length := by
    rw [List.length_map, groupRhosAux_length, hgs, hg]
  dsimp only at he
  rw [hcount] at he
  exact he

/-- The actual tagged opener equals the complete native input a reconstruction. -/
theorem input_a_model {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (lv : List (Array Dig)) (hl : lv.length = 15) (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (inputDraws answers clA accH aBase hBase aFresh hFresh).proxA 41 39 = true)
    (hopH : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (inputDraws answers clA accH aBase hBase aFresh hFresh).proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (t : Tr) (lex : ℕ) (log : List (QB L)) :
    ofOZ (mrun answers (pcsProveT lv shdP_stgPrm (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13) (cl.map toZClaim) t aBase
      (aBase + clA.length + 41) lex) aFresh log).1.1 =
      openA (inputDraws answers clA accH aBase hBase aFresh hFresh) clA haudA (cache 14 lv) ((inputData tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) := by
  have hm := pcsProveT_tableOpen hL answers lv hl (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13) 41 (shdP_incTA_rows_len y.val (jIncCoinsToRand base c l2).toR13)
    cl clA hparts t aBase lex aFresh log
  have hn := input_a_answers tag R emb row ch hV v answers aBase hBase aFresh hFresh clA accH hlen haudA haudH hopA hopH y base c l2 cl hparts (cache 14 lv)
  exact hm.trans hn

/-- The actual tagged opener equals the complete native input h reconstruction. -/
theorem input_h_model {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (lv : List (Array Dig)) (hl : lv.length = 15) (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (inputDraws answers clA accH aBase hBase aFresh hFresh).proxA 41 39 = true)
    (hopH : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (inputDraws answers clA accH aBase hBase aFresh hFresh).proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [inputSum]).map Block.ZClaim.parts)
    (t : Tr) (lex : ℕ) (log : List (QB L)) :
    ofOZ (mrun answers (pcsProveT lv shdP_stgPrm (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch) (cl.map toZClaim) t hBase
      (hBase + (accH ++ [inputSum]).length + 76) lex) hFresh log).1.1 =
      openH (inputDraws answers clA accH aBase hBase aFresh hFresh) (accH ++ [inputSum]) hlen haudH (cache 14 lv) ((inputData tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) := by
  have hm := pcsProveT_tableOpen hL answers lv hl (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch) 76 (shdP_incTH_rows_len (Rp := R) (embDigest := emb) y.val (jIncCoinsToRand base c l2).toR13 ch)
    cl (accH ++ [inputSum]) hparts t hBase lex hFresh log
  have hn := input_h_answers tag R emb row ch hV v answers aBase hBase aFresh hFresh clA accH hlen haudA haudH hopA hopH y base c l2 cl hparts (cache 14 lv)
  exact hm.trans hn

/-- The actual tagged opener equals the complete native output a reconstruction. -/
theorem output_a_model {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (lv : List (Array Dig)) (hl : lv.length = 15) (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (outputDraws answers clA accH aBase hBase aFresh hFresh).proxA 76 74 = true)
    (hopH : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (outputDraws answers clA accH aBase hBase aFresh hFresh).proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (t : Tr) (lex : ℕ) (log : List (QB L)) :
    ofOZ (mrun answers (pcsProveT lv shdP_stgPrm (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (cl.map toZClaim) t aBase
      (aBase + clA.length + 76) lex) aFresh log).1.1 =
      openA (outputDraws answers clA accH aBase hBase aFresh hFresh) clA haudA (cache 14 lv) ((outputData tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) := by
  have hm := pcsProveT_tableOpen hL answers lv hl (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) 76 (shdP_outcTA_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2))
    cl clA hparts t aBase lex aFresh log
  have hn := output_a_answers tag R hout wd row v gamma alpha answers aBase hBase aFresh hFresh clA accH hlen haudA haudH hopA hopH y c l2 cl hparts (cache 14 lv)
  exact hm.trans hn

/-- The actual tagged opener equals the complete native output h reconstruction. -/
theorem output_h_model {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (lv : List (Array Dig)) (hl : lv.length = 15) (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (outputDraws answers clA accH aBase hBase aFresh hFresh).proxA 76 74 = true)
    (hopH : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (outputDraws answers clA accH aBase hBase aFresh hFresh).proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [outputSum]).map Block.ZClaim.parts)
    (t : Tr) (lex : ℕ) (log : List (QB L)) :
    ofOZ (mrun answers (pcsProveT lv shdP_stgPrm (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (cl.map toZClaim) t hBase
      (hBase + (accH ++ [outputSum]).length + 38) lex) hFresh log).1.1 =
      openH (outputDraws answers clA accH aBase hBase aFresh hFresh) (accH ++ [outputSum]) hlen haudH (cache 14 lv) ((outputData tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) := by
  have hm := pcsProveT_tableOpen hL answers lv hl (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) 38 (shdP_outcTH_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha)
    cl (accH ++ [outputSum]) hparts t hBase lex hFresh log
  have hn := output_h_answers tag R hout wd row v gamma alpha answers aBase hBase aFresh hFresh clA accH hlen haudA haudH hopA hopH y c l2 cl hparts (cache 14 lv)
  exact hm.trans hn

/-- A two-leaf stored tree used to exercise distinct sibling paths. -/
def fixtureLevels : List (Array Dig) := [#[fixtureOne, fixtureU], #[fixtureOne]]

theorem fixture_paths :
    readPath zeroDig fixtureLevels 0 = (cache 1 fixtureLevels).pathD 0 ∧
    readPath zeroDig fixtureLevels 1 = (cache 1 fixtureLevels).pathD 1 ∧
    (cache 1 fixtureLevels).pathD 0 ≠ (cache 1 fixtureLevels).pathD 1 := by
  exact ⟨cache_pathD 1 fixtureLevels rfl 0 (by decide),
    cache_pathD 1 fixtureLevels rfl 1 (by decide), by decide +kernel⟩

/-- The range condition matters: the native total lookup refuses out of range. -/
theorem fixture_unbounded_path_wrong :
    readPath zeroDig fixtureLevels 2 ≠ (cache 1 fixtureLevels).pathD 2 := by decide +kernel

def fixtureNodeQ (_ _ : Dig) : HIn := ⟨none, []⟩

theorem fixture_tree_model_length :
    (mrun fixtureAnswers (ofOC (treeLevelsOC (L := 64) fixtureNodeQ zeroDig 1 #[fixtureOne, fixtureU])) 42 []).1.length = 2 :=
  treeLevels_mrun_length fixtureAnswers fixtureNodeQ zeroDig 1 _ 42 []

def fixtureEndpointLevels : List (Array Dig) := List.replicate 15 #[fixtureOne, fixtureU]

theorem fixture_endpoint_length : fixtureEndpointLevels.length = 15 := List.length_replicate

theorem fixture_input_a_model (lv : List (Array Dig)) (hl : lv.length = 15) :
    ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13)
      ((fixtureClaims 33 3).map toZClaim) SolB1DFreshOps.fixtureStart 0
      (0 + (fixtureClaims 33 3).length + 41) 1000) 1000 []).1.1 =
      openA (fixtureIn) (fixtureClaims 33 3) fixture_input_auditA (cache 14 lv) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins) :=
  input_a_model (L := 2 ^ 20) (by decide) lv hl SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureAnswers 0 100 1000 2000 (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 33 3) rfl SolB1DFreshOps.fixtureStart 1000 []

theorem fixture_input_h_model (lv : List (Array Dig)) (hl : lv.length = 15) :
    ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero))
      ((fixtureClaims 68 3 ++ [inputSum]).map toZClaim) SolB1DFreshOps.fixtureStart 100
      (100 + (fixtureClaims 68 3 ++ [inputSum]).length + 76) 1000) 2000 []).1.1 =
      openH (fixtureIn) ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH (cache 14 lv) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins) :=
  input_h_model (L := 2 ^ 20) (by decide) lv hl SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureAnswers 0 100 1000 2000 (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 68 3 ++ [inputSum]) rfl SolB1DFreshOps.fixtureStart 1000 []

theorem fixture_output_a_model (lv : List (Array Dig)) (hl : lv.length = 15) :
    ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2))
      ((fixtureClaims 16 29).map toZClaim) SolB1DFreshOps.fixtureStart 300
      (300 + (fixtureClaims 16 29).length + 76) 1000) 1000 []).1.1 =
      openA (fixtureOut) (fixtureClaims 16 29) fixture_output_auditA (cache 14 lv) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins) :=
  output_a_model (L := 2 ^ 20) (by decide) lv hl SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureAnswers 300 500 1000 2000 (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 16 29) rfl SolB1DFreshOps.fixtureStart 1000 []

theorem fixture_output_h_model (lv : List (Array Dig)) (hl : lv.length = 15) :
    ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U)
      ((fixtureClaims 18 9 ++ [outputSum]).map toZClaim) SolB1DFreshOps.fixtureStart 500
      (500 + (fixtureClaims 18 9 ++ [outputSum]).length + 38) 1000) 2000 []).1.1 =
      openH (fixtureOut) ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH (cache 14 lv) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins) :=
  output_h_model (L := 2 ^ 20) (by decide) lv hl SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureAnswers 300 500 1000 2000 (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 18 9 ++ [outputSum]) rfl SolB1DFreshOps.fixtureStart 1000 []

/- Keep concrete model programs opaque while assembling validation proofs. -/
attribute [local irreducible] mrun openA openH inputData outputData

def fixtureModels (lv : List (Array Dig)) : Prop :=
  (ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13)
      ((fixtureClaims 33 3).map toZClaim) SolB1DFreshOps.fixtureStart 0
      (0 + (fixtureClaims 33 3).length + 41) 1000) 1000 []).1.1 =
      openA (fixtureIn) (fixtureClaims 33 3) fixture_input_auditA (cache 14 lv) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins)) ∧
  (ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero))
      ((fixtureClaims 68 3 ++ [inputSum]).map toZClaim) SolB1DFreshOps.fixtureStart 100
      (100 + (fixtureClaims 68 3 ++ [inputSum]).length + 76) 1000) 2000 []).1.1 =
      openH (fixtureIn) ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH (cache 14 lv) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins)) ∧
  (ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2))
      ((fixtureClaims 16 29).map toZClaim) SolB1DFreshOps.fixtureStart 300
      (300 + (fixtureClaims 16 29).length + 76) 1000) 1000 []).1.1 =
      openA (fixtureOut) (fixtureClaims 16 29) fixture_output_auditA (cache 14 lv) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins)) ∧
  (ofOZ (mrun fixtureAnswers (pcsProveT (L := 2 ^ 20) lv shdP_stgPrm (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U)
      ((fixtureClaims 18 9 ++ [outputSum]).map toZClaim) SolB1DFreshOps.fixtureStart 500
      (500 + (fixtureClaims 18 9 ++ [outputSum]).length + 38) 1000) 2000 []).1.1 =
      openH (fixtureOut) ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH (cache 14 lv) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins))

theorem fixture_models (lv : List (Array Dig)) (hl : lv.length = 15) : fixtureModels lv := by
  unfold fixtureModels
  have ha := fixture_input_a_model lv hl
  have hh := fixture_input_h_model lv hl
  have hoa := fixture_output_a_model lv hl
  have hoh := fixture_output_h_model lv hl
  exact And.intro ha (And.intro hh (And.intro hoa hoh))

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    fixtureEndpointLevels.length = 15 ∧
    openingAuditOk fixtureIn.lamsA fixtureIn.proxA 41 39 = true ∧
    openingAuditOk fixtureIn.lamsH fixtureIn.proxH 76 74 = true ∧
    openingAuditOk fixtureOut.lamsA fixtureOut.proxA 76 74 = true ∧
    openingAuditOk fixtureOut.lamsH fixtureOut.proxH 38 36 = true
  honestAccepts _ := fixtureModels fixtureEndpointLevels ∧
    (readPath zeroDig fixtureLevels 0 = (cache 1 fixtureLevels).pathD 0 ∧
      readPath zeroDig fixtureLevels 1 = (cache 1 fixtureLevels).pathD 1 ∧
      (cache 1 fixtureLevels).pathD 0 ≠ (cache 1 fixtureLevels).pathD 1) ∧
    (mrun fixtureAnswers (ofOC (treeLevelsOC (L := 64) fixtureNodeQ zeroDig 1 #[fixtureOne, fixtureU])) 42 []).1.length = 2 ∧
    readPath zeroDig fixtureLevels 2 ≠ (cache 1 fixtureLevels).pathD 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, fixture_endpoint_length, fixture_in_guard, fixture_inh_guard,
    fixture_out_guard, fixture_outh_guard⟩, fixture_models fixtureEndpointLevels fixture_endpoint_length, fixture_paths,
    fixture_tree_model_length, fixture_unbounded_path_wrong⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DPaths
