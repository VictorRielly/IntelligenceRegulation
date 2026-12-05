/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER, part 3: **the slots' sumcheck term (`hSc`) at the four-cut
instance**: slot polynomials `F4` that read the fourth cut (slots 21 and 22 read J's planes through `csX4`).

As for the define draws (`FourCut/Def.lean`), the fourth cut is fixed POINTWISE at the sub-protocol level: a slot's
statement reads the log `Lg` and the trace before its rounds, so the fourth cut `cutO absOf (absAt τ jpos) Lg` and J's
root bytes `absAt τ jpos` are functions of the statement's own arguments, and at those values the statement IS
`blockSlotXR`'s:
* `F4At`; `blockSlotXR4`, `blockSchedXR4` (the slot schedule whose statements read the fourth cut; the same counts);
* `slotsWin_congr`: the slots' win is invariant under changing statements on traces the run does not produce;
* `slotPre_blockOpsR_hdr`: every slot's prefix starts with the block's header (so the trace's entry `jpos < hdrLen` is the
  header's operation `jpos`, the J root the fourth cut is taken at);
* `blockWinXR4_slotsWin` (the event), **`block_sumchecks_fs_knowledge_posR4`** (`exec_sumchecks_fs_knowledge_pos` on
  the four-cut schedule; stability by `cut4_stable` and the root cuts' `cutO_stable`), **`block_terminal_knowledge_posR4`**
  (with the claims' and `M`'s truth), **`jblock_terminal_knowledge_pos4`** (J's header), **`jsc_bound4`**: the run's
  `hSc` at the four-cut instance (`evSc` at `atG`) within `(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T +
  collBound (T + 1)`, `T = q + blockLen … (hdrLen + 6) + 1`: `jc_evSc_bound`'s term.
One added premise, a deterministic fact of the instance: `hjpos : jpos < hdrLen`. Fixture `jsc4_oneSlot_lt_one`
(`nonVacuity`): the four-cut slot theorem on a one-slot schedule, bound `≤ 2^-61 < 1` for every `q ≤ 2^64` prover.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open scoped ENNReal

/-! ## 1. The four-cut slot schedule -/

section Sched

variable {K : Type} [Field K] {L : ℕ}

/-- A four-cut slot polynomial at a FIXED fourth cut and root bytes: a three-cut one. -/
def F4At {P : BlockParams}
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) :
    Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K :=
  fun cu rt => F4 cu c4 jr rt

/-- **Slot `k` of the block's schedule, its polynomial reading the fourth cut**: `blockSlotXR`'s counts; its statement
is `blockSlotXR`'s at the fourth cut and J's root bytes read off the statement's own log and trace (entry `jpos`). -/
def blockSlotXR4 (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (k : ℕ) : SlotX K L where
  s := (if k = 0 then hdrLen + R.len else 1) + (P.draws k + 3)
  d := (slotShape P k).2.2
  n := (slotShape P k).1 + (slotShape P k).2.1
  stmt Lg τ :=
    (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt τ jpos) Lg) (absAt τ jpos)) k).stmt Lg τ

/-- The block's four-cut slot schedule. -/
def blockSchedXR4 (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) : List (SlotX K L) :=
  (List.range P.geom.slots.length).map (blockSlotXR4 R P hdrLen jpos absOf F4)

theorem slotsLenX_blockSchedXR4 (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdrLen jpos : ℕ)
    (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    slotsLenX (blockSchedXR4 R P hdrLen jpos absOf F4) = blockLenR R.len P.draws P.geom.slots hdrLen := by
  simp only [slotsLenX, blockSchedXR4, blockLenR, List.map_map]
  rfl

theorem slotsND_blockSchedXR4 (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdrLen jpos : ℕ)
    (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    slotsND (blockSchedXR4 R P hdrLen jpos absOf F4) = blockND P.geom.slots := by
  simp only [slotsND, blockSchedXR4, blockND, List.map_map]
  rfl

end Sched

/-! ## 2. The slots' win under statements that agree on the run -/

section Congr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The slots' win only reads each statement on the run's own prefixes**: if every slot of `s2` is a slot of `s1`
with the same counts whose statement agrees with `s1`'s on the trace of the run's prefix before its rounds, a win
against `s1` is a win against `s2`. -/
theorem slotsWin_congr (U : K) (key : Option Dig) (domain : List UInt8) (G : QB L → Dig)
    (o : List (List Op × List (List Fp2))) (s1 s2 : List (Slot K)) (hlen : s1.length = s2.length)
    (h : ∀ (k : ℕ) (sl2 : Slot K), s2[k]? = some sl2 → ∃ f : List (TItem × Dig) → ((Fin sl2.n → K) → K) × Fp2,
      s1[k]? = some (Slot.mk sl2.s sl2.d sl2.n f) ∧ ∀ ok, o[k]? = some ok →
      f (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre o k ok))
        = sl2.stmt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre o k ok)))
    (hw : SlotsWin U key domain L s1 G o) : SlotsWin U key domain L s2 G o := by
  obtain ⟨hl, hall, k, sl, ok, hsl, hok, hdeg, hne⟩ := hw
  refine ⟨hl.trans hlen, fun k' sl2 ok' h2 hok' => ?_, ?_⟩
  · obtain ⟨f, h1, hf⟩ := h k' sl2 h2
    have := hall k' _ ok' h1 hok'
    dsimp only at this
    rw [hf ok' hok'] at this
    exact this
  · have hk : k < s2.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsl).1
    obtain ⟨f, h1, hf⟩ := h k _ (List.getElem?_eq_getElem hk)
    rw [hsl, Option.some.injEq] at h1
    subst h1
    refine ⟨k, s2[k], ok, List.getElem?_eq_getElem hk, hok, ?_, ?_⟩
    · have := hdeg
      dsimp only at this
      rw [hf ok hok] at this
      exact this
    · have := hne
      dsimp only at this
      rw [hf ok hok] at this
      exact this

/-- **Every slot's prefix starts with the block's header**: on the block's run of slots, the operations before slot
`k`'s rounds are the header followed by the rest. -/
theorem slotPre_blockOpsR_hdr (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdr : List Op) (core : Core) (k : ℕ)
    (ok : List Op × List (List Fp2)) (h : (blockOpsR R P hdr core)[k]? = some ok) :
    ∃ rest, slotPre (blockOpsR R P hdr core) k ok = hdr ++ rest := by
  unfold blockOpsR at h ⊢
  rcases hsl : core.slots with _ | ⟨sp, sps⟩
  · rw [hsl] at h
    simp [slotOpsFrom] at h
  · rw [hsl] at h
    rcases k with _ | k
    · simp only [slotOpsFrom, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨R.ops core ++ slotPreOps P 0 sp, by simp [slotPre, slotsOps]⟩
    · refine ⟨R.ops core ++ slotPreOps P 0 sp ++ scOps sp.rounds
        ++ slotsOps ((slotOpsFrom P [termOp sp] (0 + 1) sps).take k) ++ ok.1, ?_⟩
      simp [slotPre, slotOpsFrom, slotsOps, List.take_succ_cons, List.append_assoc]

end Congr

/-! ## 3. The four-cut slots under Fiat–Shamir -/

section Pos

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **L9's win with the four-cut polynomial is the slots' win against the four-cut schedule** (`blockWinXR_slotsWin`
at the fourth cut read off the outcome's own header, then `slotsWin_congr`). -/
theorem blockWinXR4_slotsWin (R : ZK60.Lib.RootHdr) (U : K) (key : Option Dig) (domain : List UInt8)
    (P : BlockParams) (hdrLen jpos : ℕ) (hjpos : jpos < hdrLen) (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hL : 81 ≤ L)
    (hRL : ∀ c, ∀ op ∈ R.ops c, op.len ≤ L) (G : QB L → Dig) (Lg : List (QB L × Dig)) (out : List Op × Core)
    (hwin : BlockWinR R U key domain L P hdrLen (fun k sn => F4 (cuts3 absOf Lg (rootsOf out.2))
      (cutO absOf (opAbs out.1 jpos) Lg) (opAbs out.1 jpos) (rootsOf out.2) k sn) G out) :
    SlotsWin U key domain L (slotsAt (blockSchedXR4 R P hdrLen jpos absOf F4) Lg) G (blockOpsR R P out.1 out.2) := by
  have hhl : out.1.length = hdrLen := hwin.1
  set jr := opAbs out.1 jpos with hjr
  set c4 := cutO absOf jr Lg with hc4
  have h3 := blockWinXR_slotsWin R U key domain P hdrLen absOf (F4At F4 c4 jr) hgeom hgt hL hRL G Lg out hwin
  refine slotsWin_congr U key domain G _ _ _ (by simp [slotsAt, blockSchedXR, blockSchedXR4]) ?_ h3
  intro k sl2 h2
  simp only [slotsAt, blockSchedXR4, List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨k', hk', rfl⟩ := h2
  obtain ⟨j, hj, rfl⟩ := hk'
  refine ⟨(blockSlotXR R P hdrLen absOf (F4At F4 c4 jr) j).stmt Lg, ?_, fun ok hok => ?_⟩
  · simp only [slotsAt, blockSchedXR, List.getElem?_map, hj, Option.map_some]
    rfl
  · obtain ⟨rest, hrest⟩ := slotPre_blockOpsR_hdr R P out.1 out.2 k ok hok
    have hab : absAt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre (blockOpsR R P out.1 out.2) k ok))
        jpos = jr := by
      rw [absAt_opTrace_eq, hrest, opAbs_append_left _ _ _ (by rw [hhl]; exact hjpos)]
    show _ = (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt _ jpos) Lg) (absAt _ jpos)) j).stmt Lg _
    rw [hab]

variable [Fintype K] [DecidableEq K]

/-- **For any root header, the slots with four-cut polynomials under Fiat–Shamir, per position**
(`block_sumchecks_fs_knowledge_posR` with the fourth cut): the same bound,
`(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`. -/
theorem block_sumchecks_fs_knowledge_posR4 (R : ZK60.Lib.RootHdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (hdrLen jpos : ℕ)
    (hjpos : jpos < hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hRL : ∀ c, ∀ op ∈ R.ops c, op.len ≤ L)
    (q : ℕ) (A : OC (QB L) Dig (List Op × Core)) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinR R U key domain L P hdrLen
        (fun k sn => F4 (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
          (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1 jpos) (A.runLog G).2)
          (opAbs (A.run G).1 jpos) (rootsOf (A.run G).2) k sn) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLenR R.len P.draws P.geom.slots hdrLen + 1) Dig
        + collBound (q + blockLenR R.len P.draws P.geom.slots hdrLen + 1 + 1) Dig := by
  set absOf := absOfC (chainEncB key domain hs L hL) with habs
  let A' : OC (QB L) Dig (List (List Op × List (List Fp2))) := A.bind (fun out => .ret (blockOpsR R P out.1 out.2))
  have hA' : A'.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (blockOpsR R P out.1 out.2) : OC (QB L) Dig (List (List Op × List (List Fp2)))).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A'.run G = blockOpsR R P (A.run G).1 (A.run G).2 := fun G => by
    simp only [A', OC.run_bind]
    rfl
  have hlog : ∀ G, (A'.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A']
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hsl : ∀ sl ∈ blockSchedXR4 R P hdrLen jpos absOf F4,
      1 ≤ sl.d ∧ sl.d < gP ∧ sl.d ≤ dmax ∧ 56 + 16 * (sl.d + 1) ≤ L := by
    intro sl hsl
    simp only [blockSchedXR4, List.mem_map, List.mem_range] at hsl
    obtain ⟨k, hk, rfl⟩ := hsl
    obtain ⟨h1, h2, h3, -⟩ := hgeom k hk
    exact ⟨h1, lt_of_le_of_lt h2 hdp, h2, h3⟩
  have hwin : ∀ k sl, (blockSchedXR4 R P hdrLen jpos absOf F4)[k]? = some sl →
      hdrLen + R.posH + 1 < slotsLenX ((blockSchedXR4 R P hdrLen jpos absOf F4).take k) + sl.s := by
    intro k sl h
    have hHl := R.posH_lt_len ZK60.Lib.core0
    have h0 : (blockSlotXR4 (K := K) R P hdrLen jpos absOf F4 0).s = hdrLen + R.len + (P.draws 0 + 3) := by
      simp [blockSlotXR4]
    simp only [blockSchedXR4, List.getElem?_map] at h
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk'
    rw [List.getElem_range] at hget
    subst k'
    rw [List.length_range] at hlt
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      rw [List.take_zero, h0]
      show hdrLen + R.posH + 1 < 0 + (hdrLen + R.len + (P.draws 0 + 3))
      omega
    · obtain ⟨m, hm⟩ : ∃ m, P.geom.slots.length = m + 1 := ⟨P.geom.slots.length - 1, by omega⟩
      obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
      rw [blockSchedXR4, hm, List.range_succ_eq_map, List.map_cons, List.take_succ_cons]
      simp only [slotsLenX, List.map_cons, List.sum_cons]
      rw [h0]
      omega
  have hstab : ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + R.posH + 1 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sl ∈ blockSchedXR4 R P hdrLen jpos absOf F4, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A' P1) (τ.map entB ++ ext) = sl.stmt (proverLog A' P1') (τ.map entB ++ ext) := by
    intro G P1 P1' τ qs hc hl hq hpre _ sl hsl ext
    simp only [blockSchedXR4, List.mem_map, List.mem_range] at hsl
    obtain ⟨k, -, rfl⟩ := hsl
    have hrt : rootsAtR R hdrLen (τ.map entB ++ ext) = rootsAtR R hdrLen (τ.map entB) :=
      rootsAtR_append R ZK60.Lib.core0 hdrLen _ ext (by rw [List.length_map, hl])
    have hcut : cuts3 absOf (proverLog A' P1) (rootsAtR R hdrLen (τ.map entB))
        = cuts3 absOf (proverLog A' P1') (rootsAtR R hdrLen (τ.map entB)) := by
      unfold cuts3 rootsAtR
      simp only
      rw [cutO_stable _ G τ qs hc P1 P1' hq hpre A' (hdrLen + R.posA),
        cutO_stable _ G τ qs hc P1 P1' hq hpre A' (hdrLen + R.posM),
        cutO_stable _ G τ qs hc P1 P1' hq hpre A' (hdrLen + R.posH)]
    have h4 := cut4_stable (chainEncB key domain hs L hL) G τ qs hc P1 P1' hq hpre A' jpos (by omega) ext
    show (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt (τ.map entB ++ ext) jpos) (proverLog A' P1))
        (absAt (τ.map entB ++ ext) jpos)) k).stmt (proverLog A' P1) (τ.map entB ++ ext)
      = (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt (τ.map entB ++ ext) jpos) (proverLog A' P1'))
        (absAt (τ.map entB ++ ext) jpos)) k).stmt (proverLog A' P1') (τ.map entB ++ ext)
    rw [h4]
    simp only [blockSlotXR]
    rw [hrt, hcut]
  have hmain := exec_sumchecks_fs_knowledge_pos U hU hK2 key domain hs L hL hL64
    (blockSchedXR4 R P hdrLen jpos absOf F4) dmax hsl (hdrLen + R.posH + 1) hwin q A' hA' hstab
  rw [slotsLenX_blockSchedXR4, slotsND_blockSchedXR4] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro G hwinG
  rw [Set.mem_ofPred_eq] at hwinG ⊢
  rw [hlog G, hrun G]
  exact blockWinXR4_slotsWin R U key domain P hdrLen jpos hjpos absOf F4
    (fun k hk => ⟨(hgeom k hk).1, (hgeom k hk).2.2.2⟩) hgt hL81 hRL G (A.runLog G).2 (A.run G) hwinG

/-- **J's slots with four-cut polynomials and the claims' and `M`'s truth, per position** (`jblock_terminal_knowledge_pos`
with the fourth cut): the same bound. -/
theorem jblock_terminal_knowledge_pos4 (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen jpos : ℕ) (hjpos : jpos < hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (csX4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu c4 jr rt, SlotEval U P (csX4 cu c4 jr rt) (msX cu rt) (F4 cu c4 jr rt)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinTJ U key domain P sA sH hdrLen
        (F4 (cutsOf key domain hs hL A G) (cut4 key domain hs hL jpos A G) (jr4 jpos A G) (rootsOf (A.run G).2))
        (csX4 (cutsOf key domain hs hL A G) (cut4 key domain hs hL jpos A G) (jr4 jpos A G) (rootsOf (A.run G).2))
        (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1) Dig
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1 + 1) Dig := by
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hA₀ : A₀.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (out.1.1, out.2) : OC (QB L) Dig (List Op × Core)).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have h := block_sumchecks_fs_knowledge_posR4 (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen jpos
    hjpos F4 dmax hdp hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop))
    q A₀ hA₀
  rw [blockLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hlog G, hrun G]
  rw [blockWinTJ_eqR] at hG
  exact blockWinTR_blockWinR (jRootHdr sA sH) U hU key domain P hdrLen _ _ _ hpolyC (hEval _ _ _ _)
    (fun k hk => (hgeom k hk).1) G _ hG

end Pos

/-! ## 4. The run's `hSc` at the four-cut instance -/

section Run

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The run's `hSc` at block `k`'s four-cut instance, a theorem** (`jc_evSc_bound` with the fourth cut): `evSc` at
`atG` is at most `(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`,
`T = q + blockLen … (hdrLen + 6) + 1`, given the slot polynomials' facts at every fourth cut. -/
theorem jsc_bound4 (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (hjpos : bi.jpos < bi.hdrLen) (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu c4 jr rt, SlotEval U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn))
    (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) :
    prH (fun G : QB L → Dig => evSc U key domain hs hL k (bi.atG key domain hs hL G) G)
      ≤ (((q * dmax + blockND bi.jp.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1) Dig
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_terminal_knowledge_pos4 U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen
      bi.jpos hjpos bi.F4 bi.csX4 bi.msX hpolyC hEval dmax hdp hgeom hgt q bi.A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hG
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hcan, hsh⟩ := hdec G hacc
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  exact ⟨_, rs, acc, ⟨hl, hfit, hcan, hsh, t4, blockSlotsJ_of (liftH G) bi.jp (bi.A.run G).2 _ rs acc t4 hWl⟩,
    ho.1, ho.mfs, j, r, hr, hdeg _ _ _ _ _ _, hne⟩

end Run

/-! ## 5. Fixtures -/

section Fix

/-- **The four-cut slot theorem applied to a non-empty schedule, bound evaluated below `1`** (failure fixture):
`block_sumchecks_fs_knowledge_posR4` at J's header with `oneSlotP` (one slot), header length `1`, J's root at header
position `0`, ANY four-cut slot polynomial: for every prover of at most `q ≤ 2^64` queries, the four-cut slot win has
probability at most `(q + 1)/p²·(1 + p/2^128)² + collBound (q + 23) + collBound (q + 24) ≤ 2^-61 < 1`. -/
theorem jsc4_oneSlot_lt_one {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) {L : ℕ} (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL20 : 2 ^ 20 ≤ L)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape oneSlotP k).1 + (slotShape oneSlotP k).2.1) → K) → K)
    (q : ℕ) (hq : q ≤ 2 ^ 64) (A : OC (QB L) Dig (List Op × Core)) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) U key domain L oneSlotP 1
        (fun k sn => F4 (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
          (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1 0) (A.runLog G).2)
          (opAbs (A.run G).1 0) (rootsOf (A.run G).2) k sn) G (A.run G)) < 1 := by
  have h81 : 81 ≤ L := le_trans (by norm_num) hL20
  have h := block_sumchecks_fs_knowledge_posR4 (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) U hU hK2 key domain hs hL
    hL64 h81 oneSlotP 1 0 Nat.one_pos F4 1 (by norm_num [gP])
    (fun k hk => by
      have hk0 : k = 0 := by simpa [oneSlotP] using hk
      subst hk0
      show 1 ≤ 1 ∧ 1 ≤ 1 ∧ 56 + 16 * (1 + 1) ≤ L ∧ 55 + 16 * 1 ≤ L
      exact ⟨le_rfl, le_rfl, le_trans (by norm_num) hL20, le_trans (by norm_num) hL20⟩)
    rfl (fun c op hop => jRootOps_len _ _ c L h81 op (by rw [jRootOps_eq]; exact hop)) q A hA
  have hF : Fintype.card K = gP ^ 2 :=
    card_of_pairs gP (Equiv.ofBijective _ (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square))
  have hnd : blockND oneSlotP.geom.slots = 1 := rfl
  have hlen : blockLen oneSlotP.draws oneSlotP.geom.slots (1 + 6) = 22 := rfl
  rw [blockLenR_jRootHdr, hF, hnd, hlen] at h
  have hT : q + 22 + 1 ≤ 2 ^ 64 + 2 ^ 20 := by
    norm_num at hq ⊢
    omega
  refine lt_of_le_of_lt h (lt_of_le_of_lt (le_trans ?_ (block_bound_le gP (q + 22 + 1) 1 (by norm_num [gP])
    (by norm_num [gP]) hT (by norm_num))) (pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num))
    (by norm_num)))
  refine add_le_add (add_le_add (mul_le_mul' (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl)
    le_rfl) le_rfl

/-- The component's non-vacuity (gate convention): at the fixture query budget `q = 2^64`, the four-cut slot theorem
on the one-slot schedule bounds the four-cut slot win strictly below `1` for every field `K` of the protocol's kind,
every hash domain, every four-cut slot polynomial and every `q`-bounded prover (`jsc4_oneSlot_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q ≤ 2 ^ 64
  honestAccepts q := ∀ (K : Type) [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K),
    U ^ 2 = algebraMap GF K 7 → Module.finrank GF K = 2 → ∀ (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L), L < 2 ^ 64 →
    2 ^ 20 ≤ L → ∀ (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape oneSlotP k).1 + (slotShape oneSlotP k).2.1) → K) → K)
    (A : OC (QB L) Dig (List Op × Core)), A.Bounded q →
    prH (fun G : QB L → Dig => BlockWinR (jRootHdr ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩) U key domain L oneSlotP 1
        (fun k sn => F4 (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
          (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1 0) (A.runLog G).2)
          (opAbs (A.run G).1 0) (rootsOf (A.run G).2) k sn) G (A.run G)) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 64 : ℕ), (le_rfl : (2 ^ 64 : ℕ) ≤ 2 ^ 64), by
    intro K _ _ _ _ U hU hK2 key domain hs L hL hL64 hL20 F4 A hA
    exact jsc4_oneSlot_lt_one U hU hK2 key domain hs hL hL64 hL20 F4 (2 ^ 64) le_rfl A hA⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
