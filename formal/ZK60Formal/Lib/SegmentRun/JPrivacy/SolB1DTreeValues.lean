/-
Fixed-answer values of the actual salted table-tree constructor.
Tree digests are read from fixed coordinates while query labels stay actual.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPaths

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTreeValues

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.HonestOpen (Table)
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (consume consume_bind fixtureAnswers fixtureOne fixtureU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay
  (positions positions_succ positions_append positions_length fresh_mrun_of_consume)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (hq ocMap)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (levelUpOC treeLevelsOC colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (nodeQ_fit)

/-- The answers at a contiguous block of fixed coordinates. -/
def answers (v : ℕ → Dig) (base count : ℕ) : List Dig := (positions base count).map v

theorem answers_length (v : ℕ → Dig) (base count : ℕ) : (answers v base count).length = count := by
  rw [answers, List.length_map, positions_length]

theorem answers_succ (v : ℕ → Dig) (base count : ℕ) :
    answers v base (count + 1) = v base :: answers v (base + 1) count := by
  rw [answers, positions_succ, List.map_cons]
  rfl

theorem consume_hq {L : ℕ} (v : ℕ → Dig) (q : HIn) (hqf : q.msg.length ≤ L)
    (p : ℕ) (tail : List ℕ) : consume v (p :: tail) (hq (L := L) q) = some (v p, tail) := by
  unfold hq liftHashOC
  rw [dite_eq_left hqf]
  simp only [consume]

/-- A map of fitting actual queries returns the fixed answer block, preserving
any unused answer positions. -/
theorem consume_hq_map {α : Type} {L : ℕ} (v : ℕ → Dig) (q : α → HIn)
    (xs : List α) (hfit : ∀ x ∈ xs, (q x).msg.length ≤ L) (base : ℕ) (tail : List ℕ) :
    consume v (positions base xs.length ++ tail) (ocMap (fun x => hq (L := L) (q x)) xs) =
      some (answers v base xs.length, tail) := by
  induction xs generalizing base with
  | nil => simp only [List.length_nil, positions, List.range_zero, List.map_nil, List.nil_append, ocMap, consume, answers]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, (q y).msg.length ≤ L := fun y hy => hfit y (List.mem_cons_of_mem x hy)
    rw [List.length_cons, positions_succ, List.cons_append, ocMap, consume_bind,
      consume_hq v (q x) (hfit x List.mem_cons_self)]
    dsimp only [Option.bind_some]
    rw [consume_bind, ih ht]
    simp only [Option.bind_some, consume, answers_succ]

theorem consume_levelUp {L : ℕ} (v : ℕ → Dig) (nodeQ : Dig → Dig → HIn)
    (hfit : ∀ a b, (nodeQ a b).msg.length ≤ L) (fb : Dig) (cur : Array Dig)
    (base : ℕ) (tail : List ℕ) :
    consume v (positions base (cur.size / 2) ++ tail) (levelUpOC (L := L) nodeQ fb cur) =
      some ((answers v base (cur.size / 2)).toArray, tail) := by
  unfold levelUpOC
  rw [consume_bind]
  have h := consume_hq_map v (fun i => nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))
    (List.range (cur.size / 2)) (fun _ _ => hfit _ _) base tail
  rw [List.length_range] at h
  rw [h]
  simp only [Option.bind_some, consume]

/-- Number of queried parents in the actual level-by-level constructor. -/
def parentCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, size => size / 2 + parentCount d (size / 2)

/-- Stored levels read from the actual answer order. -/
def levelValues (v : ℕ → Dig) : ℕ → ℕ → Array Dig → List (Array Dig)
  | _, 0, cur => [cur]
  | base, d + 1, cur => cur :: levelValues v (base + cur.size / 2) d
      (answers v base (cur.size / 2)).toArray

theorem consume_treeLevels {L : ℕ} (v : ℕ → Dig) (nodeQ : Dig → Dig → HIn)
    (hfit : ∀ a b, (nodeQ a b).msg.length ≤ L) (fb : Dig) :
    ∀ (d : ℕ) (cur : Array Dig) (base : ℕ) (tail : List ℕ),
    consume v (positions base (parentCount d cur.size) ++ tail) (treeLevelsOC (L := L) nodeQ fb d cur) =
      some (levelValues v base d cur, tail)
  | 0, cur, base, tail => by simp only [parentCount, positions, List.range_zero, List.map_nil, List.nil_append, treeLevelsOC, consume, levelValues]
  | d + 1, cur, base, tail => by
    rw [treeLevelsOC, consume_bind, parentCount, positions_append, List.append_assoc,
      consume_levelUp v nodeQ hfit fb cur base]
    dsimp only [Option.bind_some]
    rw [consume_bind]
    have h := consume_treeLevels v nodeQ hfit fb d (answers v base (cur.size / 2)).toArray
      (base + cur.size / 2) tail
    rw [@List.size_toArray Dig (answers v base (cur.size / 2)), answers_length] at h
    rw [h]
    simp only [Option.bind_some, consume, levelValues]

theorem parentCount_pow (d : ℕ) : parentCount d (2 ^ d) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ']; omega
    rw [parentCount, hd, ih, Nat.pow_succ']
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    omega

/-- The complete tree is a function of fixed answers, start and depth only. -/
def storedTree (v : ℕ → Dig) (base d : ℕ) : List (Array Dig) :=
  levelValues v (base + 2 ^ d) d (answers v base (2 ^ d)).toArray

theorem consume_tableTree {L : ℕ} (h64 : 64 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (d : ℕ) (T : Table) (hfit : ∀ j < 2 ^ d, 32 + 8 * (T.cols j).length ≤ L)
    (base : ℕ) (tail : List ℕ) :
    consume v (positions base (2 ^ d + parentCount d (2 ^ d)) ++ tail)
      (tableTreeOC (lrV2OC (L := L)) tag d T) = some (storedTree v base d, tail) := by
  have hf : ∀ j ∈ List.range (2 ^ d),
      (⟨tag.leaf, (T.salts j).toList ++ colBytes (T.cols j)⟩ : HIn).msg.length ≤ L := by
    intro j hj
    change ((T.salts j).toList ++ colBytes (T.cols j)).length ≤ L
    rw [List.length_append, List.Vector.toList_length, colBytes_length]
    exact hfit j (List.mem_range.mp hj)
  unfold tableTreeOC
  simp only [colLeafOC, lrV2OC]
  rw [consume_bind, positions_append, List.append_assoc]
  have hm := consume_hq_map v (fun j => (⟨tag.leaf, (T.salts j).toList ++ colBytes (T.cols j)⟩ : HIn))
    (List.range (2 ^ d)) hf base (positions (base + 2 ^ d) (parentCount d (2 ^ d)) ++ tail)
  rw [List.length_range] at hm
  rw [hm]
  dsimp only [Option.bind_some]
  have ht := consume_treeLevels v (merkleEnc tag).nodeQ (nodeQ_fit tag h64) zeroDig d
    (answers v base (2 ^ d)).toArray (base + 2 ^ d) tail
  rw [@List.size_toArray Dig (answers v base (2 ^ d)), answers_length] at ht
  exact ht

/-- Exact values and exact fresh count, at arbitrary fixed answers and log. -/
theorem tableTree_mrun {L : ℕ} (h64 : 64 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (d : ℕ) (T : Table) (hfit : ∀ j < 2 ^ d, 32 + 8 * (T.cols j).length ≤ L)
    (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag d T)) base log).1 = storedTree v base d ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag d T)) base log).2.length = log.length + (2 ^ d + (2 ^ d - 1)) := by
  have h := consume_tableTree h64 v tag d T hfit base []
  rw [List.append_nil, parentCount_pow] at h
  exact fresh_mrun_of_consume v (tableTreeOC (lrV2OC (L := L)) tag d T) base
    (2 ^ d + (2 ^ d - 1)) (storedTree v base d) h log

theorem levelValues_length (v : ℕ → Dig) (base d : ℕ) (cur : Array Dig) :
    (levelValues v base d cur).length = d + 1 := by
  induction d generalizing base cur with
  | zero => rfl
  | succ d ih => rw [levelValues, List.length_cons, ih]

theorem storedTree_length (v : ℕ → Dig) (base d : ℕ) :
    (storedTree v base d).length = d + 1 := levelValues_length v _ d _

/-- Discharge every salted-leaf fit from the actual fixed column length. -/
theorem tableTree_of_column_length {L : ℕ} (h64 : 64 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (d rows : ℕ) (T : Table) (hs : 32 + 8 * rows ≤ L)
    (hc : ∀ j < 2 ^ d, (T.cols j).length = rows) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag d T)) base log).1 = storedTree v base d ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag d T)) base log).2.length = log.length + (2 ^ d + (2 ^ d - 1)) :=
  tableTree_mrun h64 v tag d T (fun j hj => by rw [hc j hj]; exact hs) base log

/-- The actual installed token table returns only fixed-answer tree values. -/
theorem token_tree_model {Hdr : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (x : shieldS0.Tok → ℕ) (c : PcsStdCoins GF shdP_teSpec) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag 11 (shdP_epTable (Hdr := Hdr) tag x (jTeCoinsToEpx c)))) base log).1 = storedTree v base 11 ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag 11 (shdP_epTable (Hdr := Hdr) tag x (jTeCoinsToEpx c)))) base log).2.length = log.length + 4095 := by
  apply tableTree_of_column_length (by omega) v tag 11 6 (shdP_epTable (Hdr := Hdr) tag x (jTeCoinsToEpx c)) (by omega)
  intro j _
  exact (shdP_epTable_cols_length (Hdr := Hdr) tag x (jTeCoinsToEpx c) j).trans
    (shdP_epTable_rows_length (Hdr := Hdr) tag x (jTeCoinsToEpx c))

/-- The actual installed input A tree is independent of private data and coins. -/
theorem input_a_tree_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (x : shieldS0.Tok → ℕ) (rnd : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_incTA x (jIncCoinsToRand rnd c l2).toR13))) base log).1 = storedTree v base 14 ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_incTA x (jIncCoinsToRand rnd c l2).toR13))) base log).2.length = log.length + 32767 := by
  apply tableTree_of_column_length (by omega) v tag 14 41 (shdP_incTA x (jIncCoinsToRand rnd c l2).toR13) (by omega)
  intro j hj
  exact ((shdP_incTA_colsHonest x (jIncCoinsToRand rnd c l2).toR13) j (by exact hj)).1.trans
    (shdP_incTA_rows_len x (jIncCoinsToRand rnd c l2).toR13)

/-- The actual installed input H tree is independent of private data and coins. -/
theorem input_h_tree_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (wd : Dig) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (rnd : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_incTH R wd x (jIncCoinsToRand rnd c l2).toR13 ch))) base log).1 = storedTree v base 14 ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_incTH R wd x (jIncCoinsToRand rnd c l2).toR13 ch))) base log).2.length = log.length + 32767 := by
  apply tableTree_of_column_length (by omega) v tag 14 76 (shdP_incTH R wd x (jIncCoinsToRand rnd c l2).toR13 ch) (by omega)
  intro j hj
  exact ((shdP_incTH_colsHonest (Rp := R) (embDigest := wd) x (jIncCoinsToRand rnd c l2).toR13 ch) j (by exact hj)).1.trans
    (shdP_incTH_rows_len (Rp := R) (embDigest := wd) x (jIncCoinsToRand rnd c l2).toR13 ch)

/-- The actual installed output A tree is independent of private data and coins. -/
theorem output_a_tree_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (x : {x // (classifyModelP R).admissible x})
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_outcTA R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2)))) base log).1 = storedTree v base 14 ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_outcTA R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2)))) base log).2.length = log.length + 32767 := by
  apply tableTree_of_column_length (by omega) v tag 14 76 (shdP_outcTA R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2)) (by omega)
  intro j hj
  exact ((shdP_outcTA_colsHonest (Rp := R) (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2)) j (by exact hj)).1.trans
    (shdP_outcTA_rows_len (Rp := R) (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2))

/-- The actual installed output H tree is independent of private data and coins. -/
theorem output_h_tree_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (v : ℕ → Dig) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid) (gamma alpha : Fp2)
    (x : {x // (classifyModelP R).admissible x})
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_outcTH R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha))) base log).1 = storedTree v base 14 ∧
    (mrun v (ofOC (tableTreeOC lrV2OC tag 14 (shdP_outcTH R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha))) base log).2.length = log.length + 32767 := by
  apply tableTree_of_column_length (by omega) v tag 14 38 (shdP_outcTH R (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha) (by omega)
  intro j hj
  exact ((shdP_outcTH_colsHonest (Rp := R) (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha) j (by exact hj)).1.trans
    (shdP_outcTH_rows_len (Rp := R) (outcWitness_of_adm R hout x.val x.property) (jOutcCoinsToRand c l2) gamma alpha)

def fixtureTag : MTag := ⟨some zeroDig, some zeroDig, some zeroDig⟩

/-- Different private columns and salts, with the same public dimensions. -/
def fixtureTable (b : Bool) : Table :=
  ⟨[], fun _ => [if b then Fp.new 1 else Fp.zero], fun _ => if b then fixtureU else fixtureOne⟩

theorem fixture_tree_model (b : Bool) :
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable b))) 42 []).1 = storedTree fixtureAnswers 42 2 ∧
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable b))) 42 []).2.length = 7 := by
  apply tableTree_of_column_length (by decide) fixtureAnswers fixtureTag 2 1 (fixtureTable b) (by decide)
  intro j _
  rfl

/-- Equal fixed-answer values do not assert equal private query labels. -/
theorem fixture_actual_labels_differ :
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable false))) 42 []).2.head? ≠
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable true))) 42 []).2.head? := by
  decide +kernel

/-- If nodes do not fit, the real program asks only the four leaves, not seven
queries. Thus exact counts require the proved size conditions. -/
theorem fixture_node_fit_failure :
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 40)) fixtureTag 2 (fixtureTable false))) 42 []).2.length = 4 ∧
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 40)) fixtureTag 2 (fixtureTable false))) 42 []).1 ≠ storedTree fixtureAnswers 42 2 := by
  decide +kernel

theorem fixture_start_shift_wrong : storedTree fixtureAnswers 42 2 ≠ storedTree fixtureAnswers 43 2 := by
  decide +kernel

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (fixtureInput admissibleInput)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows (fixtureBase fixtureCoins fixtureL2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead (fixtureOutputCoins fixtureOutputL2)

def fixtureTokenCoins : PcsStdCoins GF shdP_teSpec :=
  ((fun _ _ => 0, fun _ _ => 0, fun _ _ => 0), fun _ => zeroDig)

/- Keep the large installed model programs opaque while combining fixtures. -/
attribute [local irreducible] mrun tableTreeOC

def fixtureNativeTrees : Prop :=
  (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 2 ^ 20)) fixtureTag 11
    (shdP_epTable (Hdr := Unit) fixtureTag admTokS (jTeCoinsToEpx fixtureTokenCoins)))) 1000 []).1 = storedTree fixtureAnswers 1000 11 ∧
  (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 2 ^ 20)) fixtureTag 14
    (shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13))) 1000 []).1 = storedTree fixtureAnswers 1000 14 ∧
  (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 2 ^ 20)) fixtureTag 14
    (shdP_incTH admRunS zeroDig admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13
      ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)))) 1000 []).1 = storedTree fixtureAnswers 1000 14 ∧
  (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 2 ^ 20)) fixtureTag 14
    (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property)
      (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)))) 1000 []).1 = storedTree fixtureAnswers 1000 14 ∧
  (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 2 ^ 20)) fixtureTag 14
    (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property)
      (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U))) 1000 []).1 = storedTree fixtureAnswers 1000 14

theorem fixture_native_trees : fixtureNativeTrees := by
  unfold fixtureNativeTrees
  have ht := (token_tree_model (Hdr := Unit) (L := 2 ^ 20) (by decide) fixtureAnswers fixtureTag admTokS fixtureTokenCoins 1000 []).1
  have ha := (input_a_tree_model (L := 2 ^ 20) (by decide) fixtureAnswers fixtureTag admTokS fixtureBase fixtureCoins fixtureL2 1000 []).1
  have hh := (input_h_tree_model (L := 2 ^ 20) (by decide) fixtureAnswers fixtureTag admRunS zeroDig
    ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admTokS fixtureBase fixtureCoins fixtureL2 1000 []).1
  have hoa := (output_a_tree_model (L := 2 ^ 20) (by decide) fixtureAnswers fixtureTag admRunS admRunS_outValid
    (admissibleInput fixtureInput) fixtureOutputCoins fixtureOutputL2 1000 []).1
  have hoh := (output_h_tree_model (L := 2 ^ 20) (by decide) fixtureAnswers fixtureTag admRunS admRunS_outValid Fp2.one Block.fp2U
    (admissibleInput fixtureInput) fixtureOutputCoins fixtureOutputL2 1000 []).1
  exact ⟨ht, ha, hh, hoa, hoh⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧ 32 + 8 * 1 ≤ (64 : ℕ) ∧ 64 ≤ (64 : ℕ)
  honestAccepts _ := fixtureNativeTrees ∧
    ((mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable false))) 42 []).1 = storedTree fixtureAnswers 42 2 ∧
      (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable false))) 42 []).2.length = 7) ∧
    ((mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable true))) 42 []).1 = storedTree fixtureAnswers 42 2 ∧
      (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable true))) 42 []).2.length = 7) ∧
    (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable false))) 42 []).2.head? ≠
      (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 64)) fixtureTag 2 (fixtureTable true))) 42 []).2.head? ∧
    ((mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 40)) fixtureTag 2 (fixtureTable false))) 42 []).2.length = 4 ∧
      (mrun fixtureAnswers (ofOC (tableTreeOC (lrV2OC (L := 40)) fixtureTag 2 (fixtureTable false))) 42 []).1 ≠ storedTree fixtureAnswers 42 2) ∧
    storedTree fixtureAnswers 42 2 ≠ storedTree fixtureAnswers 43 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, by decide, by decide⟩, fixture_native_trees,
    fixture_tree_model false, fixture_tree_model true, fixture_actual_labels_differ,
    fixture_node_fit_failure, fixture_start_shift_wrong⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTreeValues
