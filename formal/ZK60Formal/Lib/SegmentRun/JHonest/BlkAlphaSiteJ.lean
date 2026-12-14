/-
FINDING 7, the block half: the block LogUp `α` bad event as a refusal site, in the 28-cursor site family.

J's block prover draws `β`, `γ`, `α` in sequence (`J.Blk.jBga`) and does not refuse on an `α` that hits a folded
`SC_TAB` entry; the honest slot arithmetic then fails (the legacy arithmetic carries `blkU1AlphaBad = false`).
Completeness counts the event as a failure, so it gets a site:

* `blkAlphaBadJ P k β γ`: the legacy bad set `blkU1AlphaBadSet` at block `k`'s layer and public data
  (`≤ 127,736 ≤ 2^17` values; empty off `ShieldU1Run`, where no honest run exists).
* `blkAlphaGoodAt P s k tr`: at the block entered from transcript `tr`, `α ∉ blkAlphaBadJ P k β γ` (the guard of the
  guarded cursor clauses).
* `blkAlphaExtractor P t0 k`: the site; the squeeze point is the transcript after `γ`, the context `(β, γ)`.
* `siteExtractorA`: `InstalledCover28Sealed.siteExtractor` with block `k`'s kind-5 site `0` replaced by
  `blkAlphaExtractor` (that site was the reserved `zeroExtractor (2^17)`, which never fires). Same site counts and
  per-kind bounds (`siteExtractorA_bound_le`), so the 28-cursor budget, and with it the total refusal bound
  `≤ εcTarget = 2^-40`, is unchanged: the event takes a kind-5 slot already charged `2^17 · fibC / |Dig|`.
* `firesA_of_fires`: every site of the old family that fires fires in the new one (`siteExtractorA` agrees off the
  replaced sites, and those never fired); `blkAlpha_fires`: off the guard, the new site fires.

Non-vacuity: the bad set's bound `127,736 ≤ 2^17`; failure fixture: a replaced site's old extractor never fires.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Sealed

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShieldU1
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open private siteExtractor_bound_le from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Sealed

/-! ## 1. The bad set and the guard -/

open Classical in
/-- Block `k`'s bad `α` values given `(β, γ)`: the legacy W16R2 set (empty off `ShieldU1Run`). -/
noncomputable def blkAlphaBadJ (P : NativeWiring.ShieldInstance) (k : Fin blocks) (b g : Fp2) : Finset shdP_K :=
  if hR : ShieldU1Run P.statement then
    blkU1AlphaBadSet (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt) [b, g]
  else ∅

theorem blkAlphaBadJ_card (P : NativeWiring.ShieldInstance) (k : Fin blocks) (b g : Fp2) :
    (blkAlphaBadJ P k b g).card ≤ 2 ^ 17 := by
  unfold blkAlphaBadJ
  split
  · exact (blkU1AlphaBadSet_card _ _ _).trans (by norm_num)
  · simp

/-- The transcript block `k`'s header squeezes `β` from, at the block entered from `tr`. -/
noncomputable def blkPreA (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (tr : Tr) : Tr :=
  let v := (cfgAlgs P).middle k
  let ro := (cfgAlgs P).blockRoots s k
  jPreA P.H v (InstalledCover28.blockCore ro.a ro.a ro.m) (jStageAbsC P.H P.blockDigest k.val tr)

/-- The squeeze point of `α` (the transcript after `γ`) and the context `(β, γ)`. -/
noncomputable def blkAlphaAt (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (tr : Tr) : Tr × (Fp2 × Fp2) :=
  let b := (blkPreA P s k tr).challengeFp2 P.H
  let g := b.2.challengeFp2 P.H
  (g.2, (b.1, g.1))

/-- `jBga`'s draws are the three sequential squeezes. -/
theorem blkJBga_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) (tr : Tr) :
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    (jBga P.H v (InstalledCover28.blockCore ro.a ro.a ro.m) (jStageAbsC P.H P.blockDigest k.val tr)).1 =
      ((blkAlphaAt P s k tr).2.1, (blkAlphaAt P s k tr).2.2,
        challengeFp2Of (P.H (squeezeIn (blkAlphaAt P s k tr).1))) := rfl

/-- **The guard**: at the block entered from `tr`, `α` misses the bad set. -/
def blkAlphaGoodAt (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) (tr : Tr) :
    Prop :=
  let v := (cfgAlgs P).middle k
  let ro := (cfgAlgs P).blockRoots s k
  let bga := (jBga P.H v (InstalledCover28.blockCore ro.a ro.a ro.m) (jStageAbsC P.H P.blockDigest k.val tr)).1
  bga.2.2.toK shdP_U ∉ blkAlphaBadJ P k bga.1 bga.2.1

/-! ## 2. The site -/

/-- **Block `k`'s `α` site.** -/
noncomputable def blkAlphaExtractor (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) : SiteExtractor where
  PreCtx := Fp2 × Fp2
  trOf s := (traceStateAt P s t0 (.block k)).map fun st => (blkAlphaAt P s k st.transcript).1
  prevOf s := (traceStateAt P s t0 (.block k)).map fun st => (blkAlphaAt P s k st.transcript).2
  bad x := blkAlphaBadJ P k x.1 x.2
  boundK := 2 ^ 17
  card_le x := blkAlphaBadJ_card P k x.1 x.2

/-- **Off the guard the site fires** (at the block's reachable state). -/
theorem blkAlpha_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 (.block k) = some st)
    (hbad : ¬ blkAlphaGoodAt P s k st.transcript) :
    extractorFires P (blkAlphaExtractor P t0 k) s := by
  refine ⟨(blkAlphaAt P s k st.transcript).1, (blkAlphaAt P s k st.transcript).2, ?_, ?_, ?_⟩
  · simp only [blkAlphaExtractor, htrace, Option.map_some]
  · simp only [blkAlphaExtractor, htrace, Option.map_some]
  · by_contra hc
    exact hbad hc

/-! ## 3. The new site family -/

/-- The replaced sites: block `k`'s kind-5 site `0`. -/
def alphaSlot : Cursor → Fin 7 → ℕ → Option (Fin blocks)
  | .block k, ⟨5, _⟩, 0 => some k
  | _, _, _ => none

theorem alphaSlot_some {c : Cursor} {kind : Fin 7} {n : ℕ} {k : Fin blocks} (h : alphaSlot c kind n = some k) :
    c = .block k ∧ kind = 5 ∧ n = 0 := by
  match c, kind, n, h with
  | .block k', ⟨5, _⟩, 0, h => exact ⟨by cases h; rfl, rfl, rfl⟩

/-- **The 28-cursor site family with the block `α` sites.** -/
noncomputable def siteExtractorA (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) : SiteExtractor :=
  match alphaSlot c kind idx.val with
  | some k => blkAlphaExtractor P t0 k
  | none => siteExtractor P t0 c kind idx

/-- Same per-kind bounds as the old family. -/
theorem siteExtractorA_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    (siteExtractorA P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold siteExtractorA
  cases h : alphaSlot c kind idx.val with
  | none => exact siteExtractor_bound_le P t0 c kind idx
  | some k =>
    obtain ⟨-, rfl, -⟩ := alphaSlot_some h
    exact le_refl _

/-- A replaced site's old extractor never fires. -/
theorem old_not_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 5)) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (siteExtractor P t0 (.block k) 5 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change (zeroExtractor (2 ^ 17)).trOf s = some tr at htr
  cases htr

/-- **Old firings are new firings.** -/
theorem firesA_of_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (siteExtractor P t0 c kind idx) s) :
    extractorFires P (siteExtractorA P t0 c kind idx) s := by
  unfold siteExtractorA
  cases ha : alphaSlot c kind idx.val with
  | none => exact h
  | some k =>
    obtain ⟨rfl, rfl, -⟩ := alphaSlot_some ha
    exact absurd h (old_not_fires P t0 k idx s)

/-- The block `α` site's index. -/
def alphaIdx (k : Fin blocks) : Fin (cursorSiteCounts (.block k) 5) := ⟨0, by simp [cursorSiteCounts]⟩

theorem siteExtractorA_alpha (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) :
    siteExtractorA P t0 (.block k) 5 (alphaIdx k) = blkAlphaExtractor P t0 k := rfl

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the block slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (10, 2, 3),
    (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5), (19, 1, 4), (17, 1, 4), (19, 1, 4),
    (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
  honestAccepts L := ((∀ (P : NativeWiring.ShieldInstance) (k : Fin blocks) (b g : Fp2),
        (blkAlphaBadJ P k b g).card ≤ 2 ^ 17) ∧
      ∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 5))
        (s : NativeWiring.NativeSample), ¬ extractorFires P (siteExtractor P t0 (.block k) 5 idx) s) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨blkAlphaBadJ_card, old_not_fires⟩, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ
