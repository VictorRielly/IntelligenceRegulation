/-
Route (b1), piece [D], the block census (`ZkSDTow.BlkCensus`) from a block's source claims, at the parameter
library's block draw record `ZkSDRead.blkDrawsAt`.

A block's selection `BlkSel` is its `A` site claims, its `H` site claims and its LogUp balance claim (the arguments
of `mapShieldClaims`, as the deployed block reads them after its slot loop). From it:

* `srcOf S`, `tA S`, `tH S`: the block source (`mapShieldClaims`) and its two term lists (the `tA` / `tH` arguments of
  `blkDrawsAt`, so the record's weight table `w` is `initialWeights` of their batch);
* `wordsA` / `wordsH`: the packed `A` / `H` source words of an input's data, the census's 155 compact pairs (each at
  its site's ordinal, `ZkSDBSite.pairsOf`) and the filler; `buildU` the union as the first rung's base data;
* `evalOf S dA dH d i` (the data reading of site `i` on input `d`'s data), `cmOf S i` (the site's mask coefficient);
* **`blk_claim`**: the block tower's claim on `buildU ..` is `Σ_i batW_i · compactTerminal U 1 (cm i) (eval d i) (m i)`
  at EVERY input data, mask-pair vector and filler, given the balance's point-free reading on the input's `H` data is
  `0` (`hBal`; the balance claim is weighted by the 156th draw and adds nothing);
* **`blkCensusOf k u b S hS dA dH hBal : BlkCensus Dt (astBlkRung (blkDrawsAt k u b (tA S) (tH S))) (astBlkTail ..)`**,
  with `cd := 1` and `hcm` from the code's `oneSite` guard `re.coef ≠ 0` (no premise).

The premises are `BlkSelOk S` (the block's source map accepted: a code check of the deployed block, `jBlkAssemble`'s
`srcOk`) and `hBal` at every input (the LogUp balance of the input's `H` table at the block's challenges).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the per-claim list of a two-group batch puts claim `111` in the second
group at row base `gB.a.rows`; failure control: claim `110` is in the first group at row base `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBSite

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen

open Finset
open ZK60 ZK60.Exec ZK60.J
open ZK60.Circuit (GF)
open ZK60.B6b (rowClaim firstRungV2)
open ZK60.B6b.TowerExec (WTerm TermJ claimTerms BlockSrc)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.BlkReadJ (partVal)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (balSum mapShield_facts)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView (compactTerminals blkTowerSites)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jBlkAFiller jBlkHFiller)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JBlkBaseData liftB)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkTowerClaims)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (BlkTowerDraws astBlkRung astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow (BlkCensus)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (chAt fpAt blkBatPos blkDrawsAt tableOf termsWList batchTerms gB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (fpAt_ofFn zip_ofFn claim_cons_eq chAt_eq)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. The block's selection -/

/-- **A block's selection**: its `A` site claims, `H` site claims and LogUp balance claim. -/
structure BlkSel where
  ac : List Block.ZClaim
  hc : List Block.ZClaim
  bal : Block.ZClaim

/-- The block's source (`mapShieldClaims`; the empty source where it refuses). -/
def srcOf (S : BlkSel) : BlockSrc := (mapShieldClaims S.ac S.hc S.bal).getD ⟨[], [], false⟩

/-- The `A` claims' terms (`blkDrawsAt`'s `tA`). -/
def tA (S : BlkSel) : List (List TermJ) := (srcOf S).a.map Prod.fst

/-- The `H` claims' terms, the balance last (`blkDrawsAt`'s `tH`). -/
def tH (S : BlkSel) : List (List TermJ) := (srcOf S).h.map Prod.fst

/-- **The block's source map accepts** (the deployed block's `srcOk`). -/
def BlkSelOk (S : BlkSel) : Prop := (mapShieldClaims S.ac S.hc S.bal).isSome = true

theorem sel_facts {S : BlkSel} (hS : BlkSelOk S) :
    ∃ sa sh terms, siteClaims shieldA S.ac = some sa ∧ siteClaims shieldH S.hc = some sh ∧
      S.bal.parts.mapM (fun p => dataPart shieldH p false) = some terms ∧
      srcOf S = ⟨sa, sh ++ [(terms.flatten, Fp2.zero)], true⟩ := by
  obtain ⟨src, hsrc⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨sa, sh, terms, ha, hh, -, ht, rfl⟩ := mapShield_facts hsrc
  refine ⟨sa, sh, terms, ha, hh, ht, ?_⟩
  unfold srcOf
  rw [hsrc]
  rfl

/-! ## 2. Sites -/

/-- Site `i`'s claim (`A` sites `0 .. 110`, `H` sites `111 .. 154`). -/
def siteZ (S : BlkSel) (i : ℕ) : Block.ZClaim := if i < 111 then S.ac.getD i zcD else S.hc.getD (i - 111) zcD

/-- Site `i`'s mask coefficient. -/
noncomputable def cmOf (S : BlkSel) (i : Fin blkTowerSites) : shdP_K := (reCoef (siteZ S i.val)).toK shdP_U

/-- **Site `i`'s data reading on input data** `lA` / `lH`. -/
noncomputable def evalOf (S : BlkSel) (lA lH : List Fp) (i : Fin blkTowerSites) : shdP_K :=
  if i.val < 111 then dataSum shieldA ⟨dataC shieldA lA, [], []⟩ (siteZ S i.val)
  else dataSum shieldH ⟨dataC shieldH lH, [], []⟩ (siteZ S i.val)

theorem cntA : shieldA.count = 111 := rfl
theorem cntH : shieldH.count = 44 := rfl
theorem capA : shieldA.capacity = 36 * 2 ^ 20 := by decide
theorem capH : shieldH.capacity = 40 * 2 ^ 20 := by decide
theorem rowsA : shieldA.rows = 36 := by decide
theorem rowsH : shieldH.rows = 40 := by decide
theorem widA : shieldA.width = 2 ^ 20 := rfl
theorem widH : shieldH.width = 2 ^ 20 := rfl
theorem gBa : gB.a.rows = 36 := rfl
theorem uRows : (unionShape gB).rows = 76 := rfl
theorem uWid : (unionShape gB).width = 2 ^ 20 := rfl
theorem fillA : jBlkAFiller = shieldA.capacity - shieldA.used := by decide
theorem fillH : jBlkHFiller = shieldH.capacity - shieldH.used := by decide

theorem getD_fst {β : Type} (l : List (List TermJ × β)) (i : ℕ) (h : i < l.length) :
    (l.map Prod.fst).getD i [] = l[i].1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem getD_fst_app {β : Type} (l r : List (List TermJ × β)) (i : ℕ) (h : i < l.length) :
    ((l ++ r).map Prod.fst).getD i [] = l[i].1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left h, List.getElem?_eq_getElem h]
  rfl

/-- Every site's claim is accepted by `oneSite` with the source's terms. -/
theorem site_ok {S : BlkSel} (hS : BlkSelOk S) (i : Fin blkTowerSites) :
    ∃ o x, (i.val < 111 → oneSite shieldA (siteZ S i.val) = some (o, (tA S).getD i.val [], x) ∧
        o = ordOf shieldA (siteZ S i.val)) ∧
      (¬ i.val < 111 → oneSite shieldH (siteZ S i.val) = some (o, (tH S).getD (i.val - 111) [], x) ∧
        o = ordOf shieldH (siteZ S i.val)) := by
  obtain ⟨sa, sh, terms, ha, hh, -, hsrc⟩ := sel_facts hS
  obtain ⟨-, hla, -, hA⟩ := siteClaims_at ha
  obtain ⟨-, hlh, -, hH⟩ := siteClaims_at hh
  have hi := i.isLt
  change i.val < 111 + 44 at hi
  by_cases h1 : i.val < 111
  · obtain ⟨hL, hq⟩ := hA i.val (by rw [cntA]; exact h1)
    refine ⟨ordOf shieldA (siteZ S i.val), sa[i.val].2, fun _ => ⟨?_, rfl⟩, fun h => absurd h1 h⟩
    unfold siteZ tA
    rw [if_pos h1, hq, hsrc]
    dsimp only
    rw [getD_fst sa i.val hL]
  · have hj : i.val - 111 < shieldH.count := by rw [cntH]; omega
    obtain ⟨hL, hq⟩ := hH (i.val - 111) hj
    refine ⟨ordOf shieldH (siteZ S i.val), sh[i.val - 111].2, fun h => absurd h h1, fun _ => ⟨?_, rfl⟩⟩
    unfold siteZ tH
    rw [if_neg h1, hq, hsrc]
    dsimp only
    rw [getD_fst_app sh _ (i.val - 111) hL]

/-- **The census's `hcm`**: every site's mask coefficient is nonzero (the code's `oneSite` guard). -/
theorem cmOf_ne {S : BlkSel} (hS : BlkSelOk S) (i : Fin blkTowerSites) : cmOf S i ≠ 0 := by
  obtain ⟨o, x, hA, hH⟩ := site_ok hS i
  have hr : (reCoef (siteZ S i.val)).Canon ∧ reCoef (siteZ S i.val) ≠ Fp2.zero := by
    by_cases h1 : i.val < 111
    · exact oneSite_reCoef shieldA (hA h1).1
    · exact oneSite_reCoef shieldH (hH h1).1
  intro hz
  exact hr.2 (Fp2.toK_injective shdP_U shdP_hU hr.1 Fp2.canon_zero (hz.trans (Fp2.toK_zero shdP_U).symm))

/-! ## 3. The source words -/

/-- A mask-pair vector read at a natural index (`(0, 0)` past the sites). -/
def mAt (m : Fin blkTowerSites → GF × GF) (i : ℕ) : GF × GF := if h : i < blkTowerSites then m ⟨i, h⟩ else (0, 0)

/-- **The packed `A` words** of input data `lA`, the mask pairs (`A` site `i`'s pair at its ordinal) and the filler. -/
def wordsA (S : BlkSel) (lA : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkAFiller → GF) : SourceWords :=
  ⟨dataC shieldA lA, pairsOf shieldA (ords shieldA S.ac) (mAt m), List.ofFn fun i => Fp.ofGF (f i)⟩

/-- **The packed `H` words** (`H` site `j`'s pair, census site `111 + j`, at its ordinal). -/
def wordsH (S : BlkSel) (lH : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkHFiller → GF) : SourceWords :=
  ⟨dataC shieldH lH, pairsOf shieldH (ords shieldH S.hc) (fun j => mAt m (111 + j)), List.ofFn fun i => Fp.ofGF (f i)⟩

/-- The union of the two packed sources. -/
def unionW (vA vH : SourceWords) : List Fp := packedWords vA ++ packedWords vH

/-- **The union as the first rung's base data.** -/
def buildU (vA vH : SourceWords) : JBlkBaseData :=
  fun r c => ((unionW vA vH).getD (r.val * firstRungV2.width + c.val) Fp.zero).toGF

/-- The union's field reading. -/
noncomputable def yU (vA vH : SourceWords) (n : ℕ) : shdP_K :=
  algebraMap GF shdP_K ((unionW vA vH).getD n Fp.zero).toGF

theorem words_canon (g : SourceLayout) (l : List Fp) (ps : List Fp2)
    (hps : ∀ p ∈ ps, p.c0.v < P64 ∧ p.c1.v < P64) (f : List Fp) (hf : ∀ w ∈ f, w.v < P64) :
    ∀ w ∈ packedWords ⟨dataC g l, ps, f⟩, w.v < P64 := by
  intro w hw
  unfold packedWords at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (hw | ⟨p, hp, hw | hw⟩) | hw
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact ofGF_lt _
  · rw [hw]; exact (hps p hp).1
  · rw [hw]; exact (hps p hp).2
  · exact hf w hw

theorem pairsOf_canon (g : SourceLayout) (os : List ℕ) (f : ℕ → GF × GF) :
    ∀ p ∈ pairsOf g os f, p.c0.v < P64 ∧ p.c1.v < P64 := by
  intro p hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨ofGF_lt _, ofGF_lt _⟩

theorem fill_canon {n : ℕ} (f : Fin n → GF) : ∀ w ∈ List.ofFn (fun i => Fp.ofGF (f i)), w.v < P64 := by
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact ofGF_lt _

theorem hgA : 0 < shieldA.legacyLog ∧ shieldA.legacyLog < 64 ∧ 0 < shieldA.packedLog ∧ shieldA.packedLog < 64 ∧
    0 < shieldA.dataRows := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem hgH : 0 < shieldH.legacyLog ∧ shieldH.legacyLog < 64 ∧ 0 < shieldH.packedLog ∧ shieldH.packedLog < 64 ∧
    0 < shieldH.dataRows := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem fill_length {n : ℕ} (f : Fin n → GF) : (List.ofFn fun i => Fp.ofGF (f i)).length = n := List.length_ofFn

theorem dataC_length (g : SourceLayout) (l : List Fp) : (dataC g l).length = g.messageWords := List.length_ofFn

theorem wordsA_eq (S : BlkSel) (lA : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkAFiller → GF) :
    wordsA S lA m f = ⟨dataC shieldA lA, pairsOf shieldA (ords shieldA S.ac) (mAt m),
      List.ofFn fun i => Fp.ofGF (f i)⟩ := by
  unfold wordsA
  rfl

theorem wordsH_eq (S : BlkSel) (lH : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkHFiller → GF) :
    wordsH S lH m f = ⟨dataC shieldH lH, pairsOf shieldH (ords shieldH S.hc) (fun j => mAt m (111 + j)),
      List.ofFn fun i => Fp.ofGF (f i)⟩ := by
  unfold wordsH
  rfl

theorem packA (S : BlkSel) (lA : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkAFiller → GF) :
    packSource shieldA (wordsA S lA m f) = some (packedWords (wordsA S lA m f)) := by
  rw [wordsA_eq]
  refine packSource_some shieldA _ hgA ?_ ?_ ?_ ?_ <;> try dsimp only
  · exact dataC_length shieldA lA
  · exact pairsOf_length _ _ _
  · exact (fill_length f).trans fillA
  · exact words_canon shieldA lA _ (pairsOf_canon _ _ _) _ (fill_canon f)

theorem packH (S : BlkSel) (lH : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkHFiller → GF) :
    packSource shieldH (wordsH S lH m f) = some (packedWords (wordsH S lH m f)) := by
  rw [wordsH_eq]
  refine packSource_some shieldH _ hgH ?_ ?_ ?_ ?_ <;> try dsimp only
  · exact dataC_length shieldH lH
  · exact pairsOf_length _ _ _
  · exact (fill_length f).trans fillH
  · exact words_canon shieldH lH _ (pairsOf_canon _ _ _) _ (fill_canon f)

theorem packedA_length (S : BlkSel) (lA : List Fp) (m : Fin blkTowerSites → GF × GF) (f : Fin jBlkAFiller → GF) :
    (packedWords (wordsA S lA m f)).length = 36 * 2 ^ 20 := by
  rw [(BlkDotJ.packSource_ok (packA S lA m f)).2.2.2.1, capA]

theorem hyA (S : BlkSel) (lA lH : List Fp) (m : Fin blkTowerSites → GF × GF) (fB : OneBlkSourceFill) :
    ∀ φ < shieldA.capacity, yU (wordsA S lA m fB.1) (wordsH S lH m fB.2) (0 * shieldA.width + φ) =
      algebraMap GF shdP_K ((packedWords (wordsA S lA m fB.1)).getD φ Fp.zero).toGF := by
  intro φ hφ
  unfold yU unionW
  rw [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (by rw [packedA_length]; rw [capA] at hφ; exact hφ), ← List.getD_eq_getElem?_getD]

theorem hyH (S : BlkSel) (lA lH : List Fp) (m : Fin blkTowerSites → GF × GF) (fB : OneBlkSourceFill) :
    ∀ φ < shieldH.capacity, yU (wordsA S lA m fB.1) (wordsH S lH m fB.2) (gB.a.rows * shieldH.width + φ) =
      algebraMap GF shdP_K ((packedWords (wordsH S lH m fB.2)).getD φ Fp.zero).toGF := by
  intro φ _
  unfold yU unionW
  have hl : gB.a.rows * shieldH.width = (packedWords (wordsA S lA m fB.1)).length := by
    rw [packedA_length, gBa, widH]
  rw [hl, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

/-! ## 4. The batch, one entry per claim -/

/-- Claim `i`'s row base and terms (`A` claims `0 .. 110`, then the `H` claims, the balance last). -/
def flatAt (tA tH : List (List TermJ)) (i : ℕ) : ℕ × List TermJ :=
  if i < 111 then (0, tA.getD i []) else (gB.a.rows, tH.getD (i - 111) [])

theorem lengths {S : BlkSel} (hS : BlkSelOk S) : (tA S).length = 111 ∧ (tH S).length = 45 := by
  obtain ⟨sa, sh, terms, ha, hh, -, hsrc⟩ := sel_facts hS
  obtain ⟨-, hla, -, -⟩ := siteClaims_at ha
  obtain ⟨-, hlh, -, -⟩ := siteClaims_at hh
  unfold tA tH
  rw [hsrc]
  simp [hla, hlh, cntA, cntH]

theorem flat_eq (tA tH : List (List TermJ)) (hA : tA.length = 111) (hH : tH.length = 45) :
    ([(0, tA), (gB.a.rows, tH)].flatMap fun g => g.2.map fun ts => (g.1, ts)) =
      List.ofFn fun i : Fin blkTowerClaims => flatAt tA tH i.val := by
  have e : ([(0, tA), (gB.a.rows, tH)].flatMap fun g => g.2.map fun ts => (g.1, ts)) =
      tA.map (fun ts => (0, ts)) ++ tH.map (fun ts => (gB.a.rows, ts)) := by simp
  rw [e]
  apply List.ext_getElem
  · simp [hA, hH, blkTowerClaims]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    unfold flatAt
    by_cases hi : i < 111
    · rw [List.getElem_append_left (by rw [List.length_map, hA]; exact hi), List.getElem_map, if_pos hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < tA.length by omega), Option.getD_some]
    · have hl : (tA.map fun ts => ((0 : ℕ), ts)).length ≤ i := by rw [List.length_map, hA]; omega
      have h2' : i - 111 < tH.length := by
        rw [List.length_append, List.length_map, List.length_map, hA, hH] at h1
        omega
      rw [List.getElem_append_right hl, List.getElem_map, if_neg hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2', Option.getD_some]
      simp only [List.length_map, hA]

theorem bsum_flatMap {α β M : Type} [AddCommMonoid M] (f : α → List β) (h : β → M) :
    ∀ ps : List α, ((ps.flatMap f).map h).sum = (ps.map fun p => ((f p).map h).sum).sum
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, bsum_flatMap f h ps, List.map_cons, List.sum_cons]

theorem batch_eq {S : BlkSel} (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) :
    batchTerms [(0, tA S), (gB.a.rows, tH S)] (fpAt u p blkTowerClaims) =
      (List.ofFn fun i : Fin blkTowerClaims => (flatAt (tA S) (tH S) i.val, challengeFp2Of (u (p + i.val)))).flatMap
        fun q => claimTerms q.1.1 q.2 q.1.2 := by
  obtain ⟨hA, hH⟩ := lengths hS
  unfold batchTerms
  rw [flat_eq _ _ hA hH, fpAt_ofFn, zip_ofFn]

theorem batch_mem {S : BlkSel} (hS : BlkSelOk S) {u : ℕ → Dig} {p : ℕ} {t : WTerm}
    (ht : t ∈ batchTerms [(0, tA S), (gB.a.rows, tH S)] (fpAt u p blkTowerClaims)) :
    ∃ i : Fin blkTowerClaims, ∃ m ∈ (flatAt (tA S) (tH S) i.val).2,
      t = ((flatAt (tA S) (tH S) i.val).1 + m.row, m.column, m.log, m.point,
        (challengeFp2Of (u (p + i.val))).mul m.coef) := by
  rw [batch_eq hS] at ht
  obtain ⟨q, hq, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  unfold claimTerms at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  exact ⟨i, m, hm, rfl⟩

theorem batch_sum {S : BlkSel} (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) (F : WTerm → shdP_K) :
    ((batchTerms [(0, tA S), (gB.a.rows, tH S)] (fpAt u p blkTowerClaims)).map F).sum =
      ∑ i : Fin blkTowerClaims, ((claimTerms (flatAt (tA S) (tH S) i.val).1 (challengeFp2Of (u (p + i.val)))
        (flatAt (tA S) (tH S) i.val).2).map F).sum := by
  rw [batch_eq hS, bsum_flatMap, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The balance claim (the last `H` claim). -/
theorem bal_at {S : BlkSel} (hS : BlkSelOk S) :
    ∃ terms, S.bal.parts.mapM (fun p => dataPart shieldH p false) = some terms ∧
      flatAt (tA S) (tH S) blkTowerSites = (gB.a.rows, terms.flatten) := by
  obtain ⟨sa, sh, terms, ha, hh, ht, hsrc⟩ := sel_facts hS
  obtain ⟨-, hlh, -, -⟩ := siteClaims_at hh
  refine ⟨terms, ht, ?_⟩
  show flatAt (tA S) (tH S) 155 = _
  unfold flatAt tH
  rw [if_neg (by decide), hsrc]
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by rw [hlh, cntH])]
  rw [hlh, cntH]
  rfl

/-- **Every batched term fits the union shape.** -/
theorem batch_fit {S : BlkSel} (hS : BlkSelOk S) (u : ℕ → Dig) (p : ℕ) :
    ∀ t ∈ batchTerms [(0, tA S), (gB.a.rows, tH S)] (fpAt u p blkTowerClaims),
      t.1 < (unionShape gB).rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ (unionShape gB).width := by
  intro t ht
  obtain ⟨i, m, hm, rfl⟩ := batch_mem hS ht
  rw [uRows, uWid]
  dsimp only
  by_cases h155 : i.val < blkTowerSites
  · obtain ⟨o, x, hA, hH⟩ := site_ok hS ⟨i.val, h155⟩
    by_cases h1 : i.val < 111
    · have hq := (hA h1).1
      have hf : flatAt (tA S) (tH S) i.val = (0, (tA S).getD i.val []) := by unfold flatAt; rw [if_pos h1]
      rw [hf] at hm ⊢
      obtain ⟨hr, hc, -⟩ := BlkDotJ.site_terms_ok shieldA hq m hm
      rw [rowsA] at hr
      rw [widA] at hc
      exact ⟨by dsimp only; omega, hc⟩
    · have hq := (hH h1).1
      have hf : flatAt (tA S) (tH S) i.val = (gB.a.rows, (tH S).getD (i.val - 111) []) := by
        unfold flatAt; rw [if_neg h1]
      rw [hf] at hm ⊢
      obtain ⟨hr, hc, -⟩ := BlkDotJ.site_terms_ok shieldH hq m hm
      rw [rowsH] at hr
      rw [widH] at hc
      exact ⟨by dsimp only; rw [gBa]; omega, hc⟩
  · have hi : i.val = blkTowerSites := by
      have := i.isLt; change i.val < 156 at this; change ¬ i.val < 155 at h155; change i.val = 155; omega
    obtain ⟨terms, ht, hf⟩ := bal_at hS
    rw [hi, hf] at hm ⊢
    obtain ⟨pp, -, tp, hpt, hmt⟩ := BlkDotJ.mapM_flatten_mem _ S.bal.parts terms ht m hm
    obtain ⟨hr, hc, -⟩ := BlkDotJ.dataTerms_ok hpt m hmt
    rw [rowsH] at hr
    rw [widH] at hc
    exact ⟨by dsimp only; rw [gBa]; omega, hc⟩

/-! ## 5. Each claim's value -/

/-- A site claim's data reading depends only on the data words. -/
theorem dataSum_data {g : SourceLayout} {v v' : SourceWords} (hd : v.data = v'.data) {z : Block.ZClaim} {o : ℕ}
    {ts : List TermJ} {x : Fp2} (h : oneSite g z = some (o, ts, x)) : dataSum g v z = dataSum g v' z := by
  obtain ⟨data, re, im, tss, -, hparts, hmap, -⟩ := BlkDotJ.oneSite_facts g h
  unfold dataSum
  rw [(parts_split hparts).1]
  exact sum_partVal_data g hd true data tss hmap

theorem pairsOf_at' (g : SourceLayout) {os : List ℕ} (hnd : os.Nodup) (f : ℕ → GF × GF) (i : ℕ) (hi : i < os.length)
    {o : ℕ} (hoi : os[i] = o) (ho : o < (pairsOf g os f).length) : (pairsOf g os f)[o] = pairToFp2 (f i) := by
  subst hoi
  exact pairsOf_at g hnd f i hi ho

/-- **A site's batched terms collect its compact terminal** on the union of any input data, mask pairs and fill. -/
theorem site_val {S : BlkSel} (hS : BlkSelOk S) (lA lH : List Fp) (m : Fin blkTowerSites → GF × GF)
    (fB : OneBlkSourceFill) (i : Fin blkTowerSites) :
    ((rawTerms (flatAt (tA S) (tH S) i.val).1 (flatAt (tA S) (tH S) i.val).2).map
        (TowerDense.termSum shdP_U (2 ^ 20) (yU (wordsA S lA m fB.1) (wordsH S lH m fB.2)))).sum =
      compactTerminals shdP_U (fun _ => 1) (cmOf S) (evalOf S lA lH) m i := by
  obtain ⟨sa, sh, terms, ha, hh, -, -⟩ := sel_facts hS
  obtain ⟨hcA, -, hndA, -⟩ := siteClaims_at ha
  obtain ⟨hcH, -, hndH, -⟩ := siteClaims_at hh
  obtain ⟨o, x, hA, hH⟩ := site_ok hS i
  have hmi : mAt m i.val = m i := by unfold mAt; rw [dif_pos i.isLt]
  have hit := i.isLt
  change i.val < 111 + 44 at hit
  unfold compactTerminals ZK60.J.compactTerminal
  by_cases h1 : i.val < 111
  · obtain ⟨hq, ho⟩ := hA h1
    have hf : flatAt (tA S) (tH S) i.val = (0, (tA S).getD i.val []) := by unfold flatAt; rw [if_pos h1]
    have hic : i.val < S.ac.length := by rw [hcA, cntA]; exact h1
    have hz : siteZ S i.val = S.ac[i.val] := by
      unfold siteZ
      rw [if_pos h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic, Option.getD_some]
    have hos : (ords shieldA S.ac)[i.val]'(by unfold ords; rw [List.length_map]; exact hic) = o := by
      unfold ords
      rw [List.getElem_map, ho, hz]
    have hpo : ∀ hlt : o < (wordsA S lA m fB.1).pairs.length,
        (wordsA S lA m fB.1).pairs[o] = pairToFp2 (m i) := by
      intro hlt
      rw [← hmi]
      exact pairsOf_at' shieldA hndA (mAt m) i.val _ hos hlt
    have hv := site_compact shieldA (wordsA S lA m fB.1) _ (packA S lA m fB.1) 0 _ (hyA S lA lH m fB) hq (m i) hpo
    rw [hf]
    dsimp only
    rw [← widA, hv]
    unfold evalOf cmOf
    rw [if_pos h1, dataSum_data (v := wordsA S lA m fB.1) (v' := ⟨dataC shieldA lA, [], []⟩) rfl hq, one_mul]
  · obtain ⟨hq, ho⟩ := hH h1
    have hf : flatAt (tA S) (tH S) i.val = (gB.a.rows, (tH S).getD (i.val - 111) []) := by
      unfold flatAt; rw [if_neg h1]
    have hjc : i.val - 111 < S.hc.length := by rw [hcH, cntH]; omega
    have hz : siteZ S i.val = S.hc[i.val - 111] := by
      unfold siteZ
      rw [if_neg h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]
    have hos : (ords shieldH S.hc)[i.val - 111]'(by unfold ords; rw [List.length_map]; exact hjc) = o := by
      unfold ords
      rw [List.getElem_map, ho, hz]
    have hpo : ∀ hlt : o < (wordsH S lH m fB.2).pairs.length,
        (wordsH S lH m fB.2).pairs[o] = pairToFp2 (m i) := by
      intro hlt
      have e : 111 + (i.val - 111) = i.val := by omega
      have := pairsOf_at' shieldH hndH (fun j => mAt m (111 + j)) (i.val - 111) _ hos hlt
      rw [e, hmi] at this
      exact this
    have hv := site_compact shieldH (wordsH S lH m fB.2) _ (packH S lH m fB.2) gB.a.rows _ (hyH S lA lH m fB) hq
      (m i) hpo
    rw [hf]
    dsimp only
    rw [← widH, hv]
    unfold evalOf cmOf
    rw [if_neg h1, dataSum_data (v := wordsH S lH m fB.2) (v' := ⟨dataC shieldH lH, [], []⟩) rfl hq, one_mul]

/-- **The balance claim adds nothing**: its terms read its point-free value on the `H` data, `0` by `hBal`. -/
theorem bal_val {S : BlkSel} (hS : BlkSelOk S) (lA lH : List Fp)
    (hBal : balSum shdP_U shieldH ⟨dataC shieldH lH, [], []⟩ S.bal.parts = 0) (m : Fin blkTowerSites → GF × GF)
    (fB : OneBlkSourceFill) :
    ((rawTerms (flatAt (tA S) (tH S) blkTowerSites).1 (flatAt (tA S) (tH S) blkTowerSites).2).map
        (TowerDense.termSum shdP_U (2 ^ 20) (yU (wordsA S lA m fB.1) (wordsH S lH m fB.2)))).sum = 0 := by
  obtain ⟨terms, ht, hf⟩ := bal_at hS
  rw [hf]
  dsimp only
  rw [← widH, BlkTowerTrueJ.bal_termSum shdP_U shdP_hU shieldH (wordsH S lH m fB.2) _ (packH S lH m fB.2) gB.a.rows _
    (hyH S lA lH m fB) S.bal.parts terms ht,
    balSum_data shieldH (v := wordsH S lH m fB.2) (v' := ⟨dataC shieldH lH, [], []⟩) rfl S.bal.parts terms ht, hBal]

/-! ## 6. The block claim and the census -/

theorem astBlkRung_w (d : BlkTowerDraws) : (astBlkRung d).P.w = d.w := rfl

theorem blkDrawsAt_w (k : Fin blocks) (u : ℕ → Dig) (b : ℕ) (tA tH : List (List TermJ)) :
    (blkDrawsAt k u b tA tH).w =
      tableOf (termsWList (unionShape gB) [(0, tA), (gB.a.rows, tH)] (fpAt u (blkBatPos b 0) blkTowerClaims))
        firstRungV2.rows firstRungV2.width := rfl

/-- **The block row claim is the dot product of `w` with the union.** -/
theorem rowClaim_dotK_blk (L : List Fp2) (hL : L.length = firstRungV2.rows * firstRungV2.width)
    (vA vH : SourceWords) :
    rowClaim (tableOf L firstRungV2.rows firstRungV2.width) (liftB (buildU vA vH)) = dotK shdP_U L (yU vA vH) := by
  unfold dotK
  rw [hL, ← TowerDense.sum_rows_cols firstRungV2.width _ firstRungV2.rows, Finset.sum_range]
  unfold rowClaim
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  rfl

/-- **The block claim identity** at the block draw record of a selection: for EVERY input data, mask-pair vector and
filler (with the balance zero on the `H` data), the tower's claim on the union is the batched compact terminals. -/
theorem blk_claim (k : Fin blocks) (u : ℕ → Dig) (b : ℕ) (S : BlkSel) (hS : BlkSelOk S) (lA lH : List Fp)
    (hBal : balSum shdP_U shieldH ⟨dataC shieldH lH, [], []⟩ S.bal.parts = 0)
    (m : Fin blkTowerSites → GF × GF) (fB : OneBlkSourceFill) :
    (ZK60.B6b.ChainAt.cons (astBlkRung (blkDrawsAt k u b (tA S) (tH S)))
        (astBlkTail (blkDrawsAt k u b (tA S) (tH S)))).claim
        (liftB (buildU (wordsA S lA m fB.1) (wordsH S lH m fB.2))) =
      ∑ i : Fin blkTowerSites, chAt u (blkBatPos b i.val) *
        compactTerminals shdP_U (fun _ => 1) (cmOf S) (evalOf S lA lH) m i := by
  set y := yU (wordsA S lA m fB.1) (wordsH S lH m fB.2) with hy
  set ts := batchTerms [(0, tA S), (gB.a.rows, tH S)] (fpAt u (blkBatPos b 0) blkTowerClaims) with hts
  have hcan : ∀ t ∈ ts, t.2.2.2.2.Canon := by
    intro t ht
    obtain ⟨i, mt, -, rfl⟩ := batch_mem hS ht
    exact Fp2.canon_mul _ _
  obtain ⟨L, hL⟩ := BlkDotJ.initialWeights_some (unionShape gB) ts (batch_fit hS u _)
  have hWL : termsWList (unionShape gB) [(0, tA S), (gB.a.rows, tH S)] (fpAt u (blkBatPos b 0) blkTowerClaims) =
      L := by
    unfold termsWList
    rw [← hts, hL, Option.getD_some]
  obtain ⟨hlen, -, hdot⟩ := TowerDense.dotK_initialWeights shdP_U (unionShape gB) ts L hL hcan y
  have hlen' : L.length = firstRungV2.rows * firstRungV2.width := hlen
  have hfun : (TowerDense.termSum shdP_U (2 ^ 20) y ∘
      ZK60.Lib.SegmentRun.JTowerSound.TermTab.scaleT Fp2.one) = TowerDense.termSum shdP_U (2 ^ 20) y :=
    funext fun t => BlkDotJ.termSum_scaleOne shdP_U shdP_hU (2 ^ 20) _ t
  rw [claim_cons_eq, astBlkRung_w, blkDrawsAt_w, hWL]
  refine (rowClaim_dotK_blk L hlen' _ _).trans ?_
  rw [hdot, hts, batch_sum hS, uWid, show blkTowerClaims = blkTowerSites + 1 from rfl, Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last]
  rw [TowerFirstK.claimTerms_sum shdP_U shdP_hU _ _ _ _ _, BlkDotJ.claimTerms_one, List.map_map, hfun,
    bal_val hS lA lH hBal m fB, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TowerFirstK.claimTerms_sum shdP_U shdP_hU _ _ _ _ _, BlkDotJ.claimTerms_one, List.map_map, hfun,
    site_val hS lA lH m fB i, ← chAt_eq]
  have hp : blkBatPos b 0 + i.val = blkBatPos b i.val := by unfold blkBatPos; omega
  rw [hp]

/-- **The block census of a selection** at the block draw record `blkDrawsAt k u b (tA S) (tH S)`, over inputs `Dt`
with `A` / `H` data `dA` / `dH`: `cd := 1`, `cm` the sites' mask coefficients, `eval` the sites' data readings, `build`
the union, `batW` the record's batching draws. -/
noncomputable def blkCensusOf {Dt : Type} (k : Fin blocks) (u : ℕ → Dig) (b : ℕ) (S : BlkSel) (hS : BlkSelOk S)
    (dA dH : Dt → List Fp) (hBal : ∀ d, balSum shdP_U shieldH ⟨dataC shieldH (dH d), [], []⟩ S.bal.parts = 0) :
    BlkCensus Dt (astBlkRung (blkDrawsAt k u b (tA S) (tH S))) (astBlkTail (blkDrawsAt k u b (tA S) (tH S))) where
  cd _ := 1
  cm := cmOf S
  hcm := cmOf_ne hS
  eval d := evalOf S (dA d) (dH d)
  build d m fB := buildU (wordsA S (dA d) m fB.1) (wordsH S (dH d) m fB.2)
  batW i := chAt u (blkBatPos b i.val)
  hclaim fB d m := blk_claim k u b S hS (dA d) (dH d) (hBal d) m fB

/-- The census's batching weights are the block draw record's. -/
theorem blkCensusOf_batW {Dt : Type} (k : Fin blocks) (u : ℕ → Dig) (b : ℕ) (S : BlkSel) (hS : BlkSelOk S)
    (dA dH : Dt → List Fp) (hBal : ∀ d, balSum shdP_U shieldH ⟨dataC shieldH (dH d), [], []⟩ S.bal.parts = 0) :
    (blkCensusOf k u b S hS dA dH hBal).batW = (blkDrawsAt k u b (tA S) (tH S)).batW := rfl

/-! ## 7. Non-vacuity -/

/-- Fixture term lists of the deployed lengths. -/
def nvTA : List (List TermJ) := List.replicate 111 []
def nvTH : List (List TermJ) := List.replicate 45 []

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvTA.length = 111 ∧ nvTH.length = 45
  honestAccepts _ := (flatAt nvTA nvTH 111).1 = gB.a.rows ∧ (flatAt nvTA nvTH 110).1 = 0 ∧ gB.a.rows ≠ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨List.length_replicate, List.length_replicate⟩, rfl, rfl, by rw [gBa]; decide⟩

/-- **Failure control**: claim `110` is not at the `H` row base. -/
theorem nonVacuity_discriminates : (flatAt nvTA nvTH 110).1 ≠ (flatAt nvTA nvTH 111).1 := by
  show (0 : ℕ) ≠ gB.a.rows
  rw [gBa]
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen
