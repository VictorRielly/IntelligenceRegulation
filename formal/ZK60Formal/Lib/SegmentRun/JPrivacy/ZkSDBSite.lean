/-
Route (b1), piece [D], the block census (`ZkSDTow.BlkCensus`), site part: one `/2` compact block site claim read on a
packed source with any compact pairs and any filler.

* `dataParts z`, `reCoef z`, `dataSum g v z`: a site claim's data parts, its real mask coefficient and its data reading;
  `partVal_data`, `dataSum_data`, `balSum_data`: the data parts (and the balance's point-free parts) read only the
  data words (`dataPart`'s guard `offset + 2 ^ log ≤ messageWords`);
* `oneSite_reCoef`: an accepted site claim's mask coefficient is canonical and NOT zero (the code's `oneSite` guard
  `re.coef ≠ 0`; this is the census's `hcm`);
* **`site_compact`**: an accepted site claim's terms, read on a packed source whose pair at the claim's ordinal is
  `pairToFp2 mm`, give `dataSum + reCoef · fp2 U mm` (the compact terminal at `cd = 1`);
* `canonW`, `dataC g l` (the canonical data words of a list, exactly `messageWords` long), `pairsOf g os f` (the
  layout's compact pairs: the pair at ordinal `j` is `f` of the index of `j` in `os`), `pairsOf_at` (with `os`
  duplicate-free, the pair at `os[i]` is `f i`), **`packSource_some`** (canonical words of the layout's lengths pack);
* `mapM_getElem`, `ordOf`, `ords`, **`siteClaims_at`** (an accepted site map: one claim per ordinal, the ordinals
  duplicate-free, and claim `i` accepted by `oneSite` with the map's terms).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): with ordinals `[1, 0]`, `pairsOf` puts site `1`'s pair at ordinal `0`;
failure control: the identity placement does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDJCen
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTowerTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite

open Finset
open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (WTerm TermJ claimTerms BlockSrc canon canon_iff guard_some_iff)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.BlkReadJ (wAt partVal)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (balSum)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (dataPart_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcUsed_le_cap)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2)
open private oneSite dataPart termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. A site claim's parts -/

/-- The default part. -/
def zpD : Block.ZPart := ⟨0, 0, Fp2.zero, []⟩

/-- The default claim. -/
def zcD : Block.ZClaim := ⟨[], Fp2.zero⟩

/-- A site claim's data parts (all but its two compact-mask parts). -/
def dataParts (z : Block.ZClaim) : List Block.ZPart := z.parts.take (z.parts.length - 2)

/-- A site claim's compact-mask coefficient (its real mask part's coefficient, `cm`). -/
def reCoef (z : Block.ZClaim) : Fp2 := (z.parts.getD (z.parts.length - 2) zpD).coef

/-- **A site claim's data reading** on source words. -/
noncomputable def dataSum (g : SourceLayout) (v : SourceWords) (z : Block.ZClaim) : shdP_K :=
  ((dataParts z).map fun p => (partVal g v p).toK shdP_U).sum

theorem parts_split {z : Block.ZClaim} {data : List Block.ZPart} {re im : Block.ZPart}
    (h : z.parts = data ++ [re, im]) : dataParts z = data ∧ reCoef z = re.coef := by
  unfold dataParts reCoef
  rw [h]
  have hl : (data ++ [re, im]).length - 2 = data.length := by simp
  rw [hl]
  refine ⟨by simp, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

/-! ## 2. Data parts read only the data words -/

theorem wAt_data (g : SourceLayout) {v v' : SourceWords} (hd : v.data = v'.data) {i : ℕ} (hi : i < g.messageWords) :
    wAt g v i = wAt g v' i := by
  unfold wAt legacyWord
  simp only [hi, ↓reduceIte, hd]

theorem partVal_data (g : SourceLayout) {v v' : SourceWords} (hd : v.data = v'.data) (p : Block.ZPart)
    (hp : p.offset + 2 ^ p.logSize ≤ g.messageWords) : partVal g v p = partVal g v' p := by
  unfold partVal
  have hB : ((List.range (2 ^ p.logSize)).map fun i => Fp2.fromBase (wAt g v (p.offset + i))) =
      (List.range (2 ^ p.logSize)).map fun i => Fp2.fromBase (wAt g v' (p.offset + i)) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [wAt_data g hd (by omega)]
  rw [hB]

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', -⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨t, ht⟩
    · exact mapM_isSome f l r' hr' a ha

/-- Data parts accepted by `dataPart` read the same on two word sets with the same data. -/
theorem sum_partVal_data (g : SourceLayout) {v v' : SourceWords} (hd : v.data = v'.data) (ev : Bool)
    (data : List Block.ZPart) (tss : List (List TermJ)) (hmap : data.mapM (fun p => dataPart g p ev) = some tss) :
    (data.map fun p => (partVal g v p).toK shdP_U).sum = (data.map fun p => (partVal g v' p).toK shdP_U).sum := by
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨t, ht⟩ := mapM_isSome _ data tss hmap p hp
  rw [partVal_data g hd p (dataPart_ok ht).1]

/-- The balance's point-free parts read only the data words. -/
theorem balSum_data (g : SourceLayout) {v v' : SourceWords} (hd : v.data = v'.data) (ps : List Block.ZPart)
    (terms : List (List TermJ)) (hmap : ps.mapM (fun p => dataPart g p false) = some terms) :
    balSum shdP_U g v ps = balSum shdP_U g v' ps := by
  unfold balSum
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨t, ht⟩ := mapM_isSome _ ps terms hmap p hp
  have hb := (dataPart_ok ht).1
  refine congrArg _ (Finset.sum_congr rfl fun d hdm => ?_)
  have := Finset.mem_range.mp hdm
  rw [wAt_data g hd (by omega)]

/-! ## 3. An accepted site claim -/

/-- **An accepted site claim's mask coefficient is canonical and nonzero** (`oneSite`'s guard `re.coef ≠ 0`). -/
theorem oneSite_reCoef (g : SourceLayout) {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2}
    (h : oneSite g z = some (o, ts, x)) : (reCoef z).Canon ∧ reCoef z ≠ Fp2.zero := by
  have hf := BlkDotJ.oneSite_facts g h
  obtain ⟨data, re, im, -, -, hparts, -, -, -, -, -, -, -, -, -, -, -, -, -, hca⟩ := hf
  have hrc : reCoef z = re.coef := (parts_split hparts).2
  refine ⟨hrc ▸ hca, ?_⟩
  rw [hrc]
  unfold oneSite at h
  rcases hm : (z.parts.take (z.parts.length - 2)).head? with _ | main
  · simp [hm] at h
  rcases hd : z.parts.drop (z.parts.length - 2) with _ | ⟨re', _ | ⟨im', _ | ⟨x', rest⟩⟩⟩
  · simp [hm, hd] at h
  · simp [hm, hd] at h
  rotate_left
  · simp [hm, hd] at h
  simp only [hm, hd, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, hne, -⟩, -⟩ := h
  have hre : re' = re := by
    rw [hparts] at hd
    have hl : (data ++ [re, im]).length - 2 = data.length := by simp
    rw [hl, List.drop_left] at hd
    exact (List.cons.inj hd).1.symm
  rw [← hre]
  exact hne

/-- **An accepted site claim read on a packed source** whose pair at the claim's ordinal is `pairToFp2 mm`: its terms
give the data reading plus `cm · fp2 U mm` (the compact terminal at `cd = 1`). -/
theorem site_compact (g : SourceLayout) (v : SourceWords) (packed : List Fp) (hpk : packSource g v = some packed)
    (base : ℕ) (y : ℕ → shdP_K)
    (hy : ∀ φ < g.capacity, y (base * g.width + φ) = algebraMap GF shdP_K (packed.getD φ Fp.zero).toGF)
    {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2} (h : oneSite g z = some (o, ts, x))
    (mm : GF × GF) (hpo : ∀ ho : o < v.pairs.length, v.pairs[o] = pairToFp2 mm) :
    ((rawTerms base ts).map (TowerDense.termSum shdP_U g.width y)).sum =
      dataSum g v z + (reCoef z).toK shdP_U * ZK60.Hiding.fp2 shdP_U mm := by
  obtain ⟨data, re, im, tss, col, hparts, hmap, rfl, -, -, hord, -, -, -, -, -, -, -, hic, -⟩ :=
    BlkDotJ.oneSite_facts g h
  obtain ⟨-, -, hpl, -, -⟩ := BlkDotJ.packSource_ok hpk
  obtain ⟨hd1, -⟩ := BlkDotJ.data_termSum shdP_U shdP_hU g v packed hpk base y hy data tss hmap
  have ho : o < v.pairs.length := by rw [hpl]; exact hord
  have hm2 : ((rawTerms base [termOf g (g.messageWords + 2 * o) 0 re.coef none,
      termOf g (g.messageWords + 2 * o + 1) 0 im.coef none]).map (TowerDense.termSum shdP_U g.width y)).sum =
      re.coef.toK shdP_U * y (base * g.width + (g.messageWords + 2 * o)) +
        im.coef.toK shdP_U * y (base * g.width + (g.messageWords + 2 * o + 1)) := by
    simp only [rawTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [BlkDotJ.mask_termSum shdP_U g base _ re.coef y, BlkDotJ.mask_termSum shdP_U g base _ im.coef y]
  have hused : g.messageWords + 2 * o + 1 < g.capacity := by
    have := jcUsed_le_cap g
    unfold SourceLayout.used at this
    omega
  obtain ⟨hdp, hrc⟩ := parts_split hparts
  have hP := hpo ho
  rw [BlkDotJ.rawTerms_append, List.map_append, List.sum_append, hd1, hm2, hy _ (by omega), hy _ hused,
    (BlkDotJ.packed_pair hpk o ho).1, (BlkDotJ.packed_pair hpk o ho).2, hP]
  unfold dataSum
  rw [hdp, hrc, hic, Fp2.toK_mul shdP_U shdP_hU, Block.toK_fp2U shdP_U]
  simp only [pairToFp2, Fp.toGF_ofGF, ZK60.Hiding.fp2]
  ring

/-! ## 4. Canonical words, placed pairs, packing -/

/-- A word's canonical form (same field value). -/
def canonW (w : Fp) : Fp := Fp.ofGF w.toGF

/-- **The canonical data words** of a list, exactly the layout's `messageWords` long. -/
def dataC (g : SourceLayout) (l : List Fp) : List Fp :=
  List.ofFn fun i : Fin g.messageWords => canonW (l.getD i.val Fp.zero)

/-- **The layout's compact pairs**: the pair at ordinal `j` is `f` at the index of `j` in the ordinal list `os`. -/
def pairsOf (g : SourceLayout) (os : List ℕ) (f : ℕ → GF × GF) : List Fp2 :=
  List.ofFn fun j : Fin g.count => pairToFp2 (f (os.idxOf j.val))

theorem pairsOf_length (g : SourceLayout) (os : List ℕ) (f : ℕ → GF × GF) : (pairsOf g os f).length = g.count :=
  List.length_ofFn

/-- With duplicate-free ordinals, the pair at ordinal `os[i]` is `f i`. -/
theorem pairsOf_at (g : SourceLayout) {os : List ℕ} (hnd : os.Nodup) (f : ℕ → GF × GF) (i : ℕ) (hi : i < os.length)
    (ho : os[i] < (pairsOf g os f).length) : (pairsOf g os f)[os[i]] = pairToFp2 (f i) := by
  simp only [pairsOf, List.getElem_ofFn]
  rw [hnd.idxOf_getElem i hi]

theorem ofGF_lt (x : GF) : (Fp.ofGF x).v < P64 := HonestSampleData.ofGF_lt x

/-- **Canonical words of the layout's lengths pack.** -/
theorem packSource_some (g : SourceLayout) (v : SourceWords)
    (hg : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧ 0 < g.dataRows)
    (hd : v.data.length = g.messageWords) (hp : v.pairs.length = g.count) (hu : v.unused.length = g.capacity - g.used)
    (hc : ∀ w ∈ packedWords v, w.v < P64) : packSource g v = some (packedWords v) := by
  have hlen : (packedWords v).length = g.capacity := by
    have hcap := jcUsed_le_cap g
    have hfl : (v.pairs.flatMap fun p => [p.c0, p.c1]).length = 2 * v.pairs.length := by
      induction v.pairs with
      | nil => rfl
      | cons p ps ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    unfold packedWords
    rw [List.length_append, List.length_append, hfl, hd, hp, hu]
    unfold SourceLayout.used at hcap ⊢
    omega
  have hall : (packedWords v).all (fun w => decide (w.v < P64)) = true :=
    List.all_eq_true.mpr fun w hw => decide_eq_true (hc w hw)
  unfold packSource
  simp only [Option.bind_eq_bind, guard, hg, hd, hp, hu, hlen, hall, and_self, ite_true, Option.pure_def,
    Option.bind_some]

/-! ## 5. An accepted site map -/

theorem mapM_getElem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i (h1 : i < l.length) (h2 : i < r.length), f l[i] = some r[i]
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    obtain ⟨hl, hg⟩ := mapM_getElem f l r' hr'
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    rcases i with _ | i
    · exact ht
    · exact hg i (by simp at h1; omega) (by simp at h2; omega)

/-- A claim's ordinal (`0` where `oneSite` refuses). -/
def ordOf (g : SourceLayout) (z : Block.ZClaim) : ℕ := ((oneSite g z).map Prod.fst).getD 0

/-- The ordinals of a claim list. -/
def ords (g : SourceLayout) (cs : List Block.ZClaim) : List ℕ := cs.map (ordOf g)

/-- **An accepted site map**: one claim per layout site, the ordinals duplicate-free, and claim `i` accepted by
`oneSite` at its ordinal with the map's terms and value. -/
theorem siteClaims_at {g : SourceLayout} {cs : List Block.ZClaim} {L : List (List TermJ × Fp2)}
    (h : siteClaims g cs = some L) :
    cs.length = g.count ∧ L.length = g.count ∧ (ords g cs).Nodup ∧
      ∀ i, i < g.count → ∃ (hL : i < L.length),
        oneSite g (cs.getD i zcD) = some (ordOf g (cs.getD i zcD), L[i].1, L[i].2) := by
  unfold siteClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, hlen, mapped, hm, -, hnd, rfl⟩ := h
  obtain ⟨hml, hget⟩ := mapM_getElem (oneSite g) cs mapped hm
  have hfst : mapped.map Prod.fst = ords g cs :=
    BlkTowerTrueJ.mapM_map_eq (oneSite g) Prod.fst (ordOf g) (fun a b hb => by unfold ordOf; rw [hb]; rfl)
      cs mapped hm
  refine ⟨hlen, by rw [List.length_map, hml, hlen], hfst ▸ hnd, fun i hi => ?_⟩
  have hic : i < cs.length := by rw [hlen]; exact hi
  have him : i < mapped.length := by rw [hml]; exact hic
  refine ⟨by rw [List.length_map]; exact him, ?_⟩
  have hz : cs.getD i zcD = cs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic]; rfl
  have hq := hget i hic him
  have ho : ordOf g cs[i] = mapped[i].1 := by unfold ordOf; rw [hq]; rfl
  rw [hz, hq, ho]
  simp

/-! ## 6. Non-vacuity -/

/-- A two-site layout. -/
def nvG : SourceLayout := ⟨3, 1, 2, 2⟩

def nvF (i : ℕ) : GF × GF := ((i : GF), 0)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([1, 0] : List ℕ).Nodup
  honestAccepts _ := (pairsOf nvG [1, 0] nvF).getD 0 (pairToFp2 (0, 0)) = pairToFp2 (nvF 1) ∧
    (pairsOf nvG [0, 1] nvF).getD 0 (pairToFp2 (0, 0)) ≠ pairToFp2 (nvF 1)

theorem nv_ne : pairToFp2 (nvF 0) ≠ pairToFp2 (nvF 1) := by
  intro h
  have h1 := congrArg (fun p : Fp2 => p.c0.toGF) h
  simp [pairToFp2, nvF, Fp.toGF_ofGF] at h1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), show ([1, 0] : List ℕ).Nodup by decide, ?_, ?_⟩
  · rfl
  · exact nv_ne

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite
