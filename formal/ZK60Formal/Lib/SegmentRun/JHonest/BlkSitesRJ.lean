/-
Order b3 of the J8 lane record (FINDING 12 ruling (a)): **the block site family at any leaf rule, with the `α` site
and the corrected block refusal on it.**

Twins of `InstalledCover28Blk.blkSiteExtractor` and of `BlkAlphaSiteJ`'s block `α` site at the corrected plan's
canonical state (`TraceStateRJ.traceStateAtRC lr`) and algorithms (`cfgAlgsRC lr`):
* `blkSlotCurR`, **`blkSiteExtractorR`**, `blkSiteExtractorR_bound_le` (each site within v1's `kPer`, v1's counts);
* `blkPreAR`, `blkAlphaAtR`, `blkAlphaGoodAtR`, `blkAlphaExtractorR` (bad set `BlkAlphaSiteJ.blkAlphaBadJ`, leaf-free,
  `≤ 2^17` values), `blkAlpha_firesR`;
* **`blkSiteAR`**: `blkSiteExtractorR` with kind-5 site `0` (the reserved `zeroExtractor (2^17)`, which never fires)
  replaced by the `α` site; `blkSiteAR_bound_le`, `firesAR_of_fires`;
* **`tabBad_not_goodR`**: the corrected block refusal (`LeafRuleRunC.jBlkTabBad`, the deployed zero-denominator test)
  firing at the block's `(β, γ, α)` puts `α` in the counted bad set (`BlkTabBridgeJ.jBlkTabBad_eq`,
  `BlkTabBadJ.foldWd_mem_badJ`), so the `α` site fires (`tabBad_firesR`): the refusal is charged on the existing block
  `α` site, with no new term; the completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance, start and block the `α` site's bound is the
kind-5 charge; failure control: the replaced site's old extractor never fires.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
import ZK60Formal.Lib.SegmentRun.JHonest.BlkAlphaSiteJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTabBadJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTabBridgeJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSitesRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShieldU1 (blkU1NzList shdU1_layer shdU1_blkPub)
open ZK60.Exec.Block.Join.W16.Tab (foldWd)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupU1)
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ blkAlphaBadJ_card)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (jBlkTabBad tabBadAt_iff)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. The block slot cursor and sites at rule `lr` -/

/-- The block `k` state entered from `st` (the stage-absorbed transcript). -/
def inBlockOf (P : NativeWiring.ShieldInstance) (k : Fin blocks) (st : WireRun.RunState ProverTower.Committed) :
    WireRun.RunState ProverTower.Committed :=
  { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
    binding := st.binding, root := st.root, joint := st.joint, owner := st.owner }

/-- Block `k`'s `(β, γ, α)` at rule `lr`, at the block entered from `st`. -/
noncomputable def blkBgaR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) : Fp2 × Fp2 × Fp2 :=
  let v := (cfgAlgsRC lr P).middle k
  let ro := (cfgAlgsRC lr P).blockRoots s k
  (jBga P.H v (InstalledCover28.blockCore ro.a ro.a ro.m) (inBlockOf P k st).transcript).1

/-- Block `k`'s first slot cursor at rule `lr`. -/
noncomputable def blkStartR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) : OwnedSchedule.SlotCursor :=
  let v := (cfgAlgsRC lr P).middle k
  let ro := (cfgAlgsRC lr P).blockRoots s k
  let core := InstalledCover28.blockCore ro.a (ro.h (blkBgaR lr P s k st)) ro.m
  { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core (inBlockOf P k st).transcript,
    pairs := st.owner.pairs, census := st.joint.census }

noncomputable def blkSlotCurR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (k : Fin blocks) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAtRC lr P s t0 (.block k)
  let v := (cfgAlgsRC lr P).middle k
  let bga := blkBgaR lr P s k st
  proveSlotCursor P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgsRC lr P).blockSlot s k)
    st.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 (blkStartR lr P s k st)

/-- **Block `k`'s sites at rule `lr`** (twin of `InstalledCover28Blk.blkSiteExtractor`). -/
noncomputable def blkSiteExtractorR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ => idx.elim0
  | ⟨1, _⟩ => idx.elim0
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let cur ← blkSlotCurR lr P s t0 k idx.val
      let v := (cfgAlgsRC lr P).middle k
      let Q := StageV.atLog v.P v.P.endpointLogN
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 6
      let j := idx.val % 6
      if hi : i < 23 then do
        let st ← traceStateAtRC lr P s t0 (.block k)
        let v := (cfgAlgsRC lr P).middle k
        let bga := blkBgaR lr P s k st
        let cur ← blkSlotCurR lr P s t0 k i
        let Q := StageV.atLog v.P v.P.endpointLogN
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf bga.1 bga.2.1 bga.2.2 cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match Blk.selected k.val i with
            | none => (cfgAlgsRC lr P).blockSlot s k i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).blockSlot s k i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < blkU1NzList.length then
      let p := blkU1NzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← blkSlotCurR lr P s t0 k p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ => zeroExtractor (2 ^ 17)
  | ⟨6, _⟩ => zeroExtractor (2 ^ 20 * 2 ^ 40)

theorem blkSiteExtractorR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) :
    (blkSiteExtractorR lr P t0 k kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · exact idx.elim0
  · exact idx.elim0
  · simp [blkSiteExtractorR, unitZeroExtractor, kPer]
  · simp [blkSiteExtractorR, unitDegExtractor, kPer]
  · dsimp only [blkSiteExtractorR]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [blkSiteExtractorR, zeroExtractor, kPer]
  · simp [blkSiteExtractorR, zeroExtractor, kPer]

/-! ## 2. The block `α` site at rule `lr` -/

/-- The transcript block `k`'s header squeezes `β` from, at rule `lr`. -/
noncomputable def blkPreAR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) : Tr :=
  let v := (cfgAlgsRC lr P).middle k
  let ro := (cfgAlgsRC lr P).blockRoots s k
  jPreA P.H v (InstalledCover28.blockCore ro.a ro.a ro.m) (inBlockOf P k st).transcript

/-- The squeeze point of `α` (the transcript after `γ`) and the context `(β, γ)`, at rule `lr`. -/
noncomputable def blkAlphaAtR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) : Tr × (Fp2 × Fp2) :=
  let b := (blkPreAR lr P s k st).challengeFp2 P.H
  let g := b.2.challengeFp2 P.H
  (g.2, (b.1, g.1))

theorem blkBgaR_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) :
    blkBgaR lr P s k st =
      ((blkAlphaAtR lr P s k st).2.1, (blkAlphaAtR lr P s k st).2.2,
        challengeFp2Of (P.H (squeezeIn (blkAlphaAtR lr P s k st).1))) := rfl

/-- **The guard at rule `lr`**: at the block entered from `st`, `α` misses the counted bad set. -/
def blkAlphaGoodAtR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) : Prop :=
  (blkBgaR lr P s k st).2.2.toK shdP_U ∉ blkAlphaBadJ P k (blkBgaR lr P s k st).1 (blkBgaR lr P s k st).2.1

/-- **Block `k`'s `α` site at rule `lr`.** -/
noncomputable def blkAlphaExtractorR (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) :
    SiteExtractor where
  PreCtx := Fp2 × Fp2
  trOf s := (traceStateAtRC lr P s t0 (.block k)).map fun st => (blkAlphaAtR lr P s k st).1
  prevOf s := (traceStateAtRC lr P s t0 (.block k)).map fun st => (blkAlphaAtR lr P s k st).2
  bad x := blkAlphaBadJ P k x.1 x.2
  boundK := 2 ^ 17
  card_le x := blkAlphaBadJ_card P k x.1 x.2

/-- **Off the guard the site fires** (at the block's canonical state). -/
theorem blkAlpha_firesR (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 (.block k) = some st)
    (hbad : ¬ blkAlphaGoodAtR lr P s k st) :
    extractorFires P (blkAlphaExtractorR lr P t0 k) s := by
  refine ⟨(blkAlphaAtR lr P s k st).1, (blkAlphaAtR lr P s k st).2, ?_, ?_, ?_⟩
  · simp only [blkAlphaExtractorR, htrace, Option.map_some]
  · simp only [blkAlphaExtractorR, htrace, Option.map_some]
  · by_contra hc
    exact hbad hc

/-- **The corrected block refusal is on the `α` site**: `jBlkTabBad` firing at the block's `(β, γ, α)` puts `α` in
the counted bad set. -/
theorem tabBad_not_goodR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (s : NativeWiring.NativeSample) (k : Fin blocks) (st : WireRun.RunState ProverTower.Committed)
    (hbad : jBlkTabBad P.statement k.val (blkBgaR lr P s k st) = true) :
    ¬ blkAlphaGoodAtR lr P s k st := by
  intro hgood
  rw [BlkTabBridgeJ.jBlkTabBad_eq P.statement hR k.val k.isLt, tabBadAt_iff] at hbad
  obtain ⟨t, i, heq⟩ := hbad
  have hm := BlkTabBadJ.foldWd_mem_badJ P hR k (blkBgaR lr P s k st).1 (blkBgaR lr P s k st).2.1 t i.val i.isLt
  rw [heq] at hm
  exact hgood hm

theorem tabBad_firesR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 (.block k) = some st)
    (hbad : jBlkTabBad P.statement k.val (blkBgaR lr P s k st) = true) :
    extractorFires P (blkAlphaExtractorR lr P t0 k) s :=
  blkAlpha_firesR lr P t0 k s st htrace (tabBad_not_goodR lr P hR s k st hbad)

/-! ## 3. The block family with the `α` site -/

/-- **Block `k`'s sites at rule `lr` with the `α` site** (kind-5 site `0`). -/
noncomputable def blkSiteAR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) : SiteExtractor :=
  match BlkAlphaSiteJ.alphaSlot (.block k) kind idx.val with
  | some _ => blkAlphaExtractorR lr P t0 k
  | none => blkSiteExtractorR lr P t0 k kind idx

theorem blkSiteAR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) :
    (blkSiteAR lr P t0 k kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold blkSiteAR
  cases h : BlkAlphaSiteJ.alphaSlot (.block k) kind idx.val with
  | none => exact blkSiteExtractorR_bound_le lr P t0 k kind idx
  | some k' =>
    obtain ⟨-, rfl, -⟩ := BlkAlphaSiteJ.alphaSlot_some h
    exact le_refl _

/-- A replaced site's old extractor never fires. -/
theorem oldR_not_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 5)) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (blkSiteExtractorR lr P t0 k 5 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change (zeroExtractor (2 ^ 17)).trOf s = some tr at htr
  cases htr

/-- **Old firings are new firings.** -/
theorem firesAR_of_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts (.block k) kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (blkSiteExtractorR lr P t0 k kind idx) s) :
    extractorFires P (blkSiteAR lr P t0 k kind idx) s := by
  unfold blkSiteAR
  cases ha : BlkAlphaSiteJ.alphaSlot (.block k) kind idx.val with
  | none => exact h
  | some k' =>
    obtain ⟨-, rfl, -⟩ := BlkAlphaSiteJ.alphaSlot_some ha
    exact absurd h (oldR_not_fires lr P t0 k idx s)

theorem blkSiteAR_alpha (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks) :
    blkSiteAR lr P t0 k 5 (BlkAlphaSiteJ.alphaIdx k) = blkAlphaExtractorR lr P t0 k := rfl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block; premise: it is block `0`; conclusion: at every rule, instance and start the
block's `α` site at rule `lr` has the kind-5 charge `2^17`, and (failure control) the replaced site's old extractor
never fires. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k := ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr),
    (blkSiteAR lr P t0 k 5 (BlkAlphaSiteJ.alphaIdx k)).boundK = kPer gP (2 ^ 17) (2 ^ 20) 5 ∧
    ∀ s, ¬ extractorFires P (blkSiteExtractorR lr P t0 k 5 (BlkAlphaSiteJ.alphaIdx k)) s

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, fun lr P t0 => ⟨rfl, oldR_not_fires lr P t0 _ _⟩⟩

end ZK60.Lib.SegmentRun.JHonest.BlkSitesRJ
