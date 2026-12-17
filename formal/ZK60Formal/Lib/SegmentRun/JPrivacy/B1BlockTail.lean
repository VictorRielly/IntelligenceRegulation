/-
Route (b1), D110, item 2c, step 3 (part 1): the suffix the block prover encodes is the suffix the verifier re-run
decodes, and the tower verifier's three chain parts re-ask the prover's suffix.

The block prover (`QLTowerB.produceBlockTowerOC`) hands the verifier re-run the bytes `blockBytes b tail` (the tower
magic, the first rung's length and bytes, `encodeSuffix tail`). The re-run's decode returns the prover's first rung
(`B1Enc.firstDecodeOC_enc`) and, when the suffix is one the wire reader reads back (`TowerWire.TailOk`), the prover's
suffix (`TowerBlockTower.decodeTower_encode`). The prover's own suffix is such a suffix: each of its rungs passed the
prover's re-run of its verifier. Here:

* `colOk_of_authR`, **`laterOk_of_replayR`**, **`baseOk_of_verifyBaseR`** (a later rung or a BASE line the
  leaf-generic verifier accepts is read back; twins of `TowerWire.laterOk_of_replay` / `baseOk_of_verifyBase`);
* **`suffixT_tail`**: after an honest successful suffix twin (`B1Suffix.proveSuffixT`), its tail is `TailOk`, and at
  every log extending the log after it the tower verifier's three chain parts re-ask the prover's suffix by the lists
  `B1SuffixChain.chainL` of the three infos (the premises `h₁`, `h₂`, `h₃` of `B1TOCBlock.honest_towerVerifyT`, at the
  prover's batch);
* **`decodeTower_blockBytes`**: the re-run's decode of `blockBytes b tail` returns the prover's first rung and suffix.

Fixture: a later rung with no round and no column is read back at zero rounds; failure control: not at one round.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1SuffixChain
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Enc

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (LaterOk BaseOk TailOk WColOk challengeIndices_length
  exists_mem_zip_right foldRounds_canon)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule authenticateR laterColsR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC replayOC_run verifyBaseOC verifyBaseOC_run replayB baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstDecodeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (blockBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (proveSuffixT SInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (proveLaterT_some b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain (chainL proveLaterT_replayOk proveLaterT_chainOk
  proveBaseLineT_baseOk proveBaseLineT_chainOk honest_obindC_some b1_pfx1 b1_pfx2 b1_pfx3)

/-! ## 1. Accepted rungs are read back (leaf-generic) -/

section Read

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- An authenticated column is in the domain and has the reader's sizes. -/
theorem colOk_of_authR (s : Shp) (root : Dig) (q : ℕ) (c : Col) (h : authenticateR lr H tags s root q c = true) :
    q < 2 ^ s.codeLog ∧ WColOk s.cols c := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- **A later rung the leaf-generic verifier accepts is read back.** -/
theorem laterOk_of_replayR (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch)
    (h : replayR lr H tags nttLog T root b p = some b') : LaterOk T.src.cols T.src.rowVars p := by
  unfold replayR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨h1, -, h3, eps, t1, -, -, point, ptarget, t2, coeff, hfr, pos, t3, hidx, hpl, gens, hlc, -⟩ := h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos p.cols, x.1 = x.2.pos ∧ authenticateR lr H tags T.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hlc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  dsimp only at hqo ha
  rw [hqo] at ha
  exact colOk_of_authR lr H tags T.src root o.pos o.col ha

/-- **A BASE line the leaf-generic verifier accepts is read back.** -/
theorem baseOk_of_verifyBaseR (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr)
    (h : verifyBaseR lr H tags s root b p = some t) : BaseOk s.cols s.width s.pads p := by
  unfold verifyBaseR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.pure_def, Option.some.injEq, exists_and_right] at h
  obtain ⟨hg, hc, lam, t1, -, hl, hcan, pos, t2, hidx, hpl, -, ⟨ys, hys⟩, -⟩ := h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hlanes : (s.withRole .baseMask).cols = s.cols := by
    simp [Shp.cols, Shp.withRole, Shp.lanes, hg.1]
  refine ⟨hc, hl.1, hl.2, List.all_eq_true.mp hcan, by rw [← hpl, hposl]; rfl, fun c hc' => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl c hc'
  obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨ys, hys⟩ _ hq
  simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
  obtain ⟨hqc, had, ham, -⟩ := hy
  rw [hqc] at had ham
  obtain ⟨hp, hd⟩ := colOk_of_authR lr H tags s root c.pos c.data had
  obtain ⟨-, hm⟩ := colOk_of_authR lr H tags (s.withRole .baseMask) p.maskRoot c.pos c.mask ham
  rw [hlanes] at hm
  exact ⟨hp, hd, hm⟩

end Read

/-! ## 2. The prover's suffix: read back, and re-asked by the chain -/

section Suffix

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The prover's suffix** (an honest successful `proveSuffixT`): the wire reader reads it back, and at every log
extending the log after it the tower verifier's three chain parts re-ask it by the lists `chainL` of the three infos
at the part budgets. -/
theorem suffixT_tail (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (offD cL c : ℕ) (sx : (LaterTail × Tr) × SInfo)
    (log : List (QB L)) (hc : log.length = c)
    (hH : Honest G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) log)
    (h : (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c).run G = some sx) (logF : List (QB L))
    (hpre : log ++ rlog G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) <+: logF) :
    TailOk Gm sx.1.1 ∧
      ReaskOk G (chainL sx.2.1 (replayB lo.bd ⟨Gm.w2, Gm.w3⟩))
        (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2.oracle.root b2 sx.1.1.second) logF ∧
      (∀ b3, (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2.oracle.root b2 sx.1.1.second).run G = some b3 →
        ReaskOk G (chainL sx.2.2.1 (replayB lo.bd ⟨Gm.w3, Gm.w4⟩))
          (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ sx.1.1.second.nextRoot b3 sx.1.1.third) logF) ∧
      (∀ b3 b4, (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2.oracle.root b2 sx.1.1.second).run G = some b3 →
        (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ sx.1.1.second.nextRoot b3 sx.1.1.third).run G = some b4 →
        ReaskOk G (chainL sx.2.2.2 (baseB lo.bd Gm.w4))
          (verifyBaseOC lo tags Gm.w4 sx.1.1.third.nextRoot b4 sx.1.1.base) logF) := by
  unfold proveSuffixT at hH h hpre
  rw [run_obindC] at h
  obtain ⟨x2, hx2, h⟩ := Option.bind_eq_some_iff.mp h
  have hH2 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨hH, e1⟩ := honest_obindC_some G _ c _ log x2 hx2 hH
  rw [e1] at hpre
  rw [run_obindC] at h
  obtain ⟨x3, hx3, h⟩ := Option.bind_eq_some_iff.mp h
  have hH3 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨hH, e2⟩ := honest_obindC_some G _ _ _ _ x3 hx3 hH
  rw [e2] at hpre
  rw [run_obindC] at h
  obtain ⟨x4, hx4, h⟩ := Option.bind_eq_some_iff.mp h
  have hH4 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨-, e3⟩ := honest_obindC_some G _ _ _ _ x4 hx4 hH
  rw [e3] at hpre
  rw [b1_run_ret] at h
  have hx := Option.some.inj h
  subst hx
  obtain ⟨_, _, _, _, -, -, -, -, -, hb3⟩ :=
    proveLaterT_some lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 hx2
  have hr2 := (proveLaterT_replayOk lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 log hH2
    hx2).2
  obtain ⟨_, _, _, _, -, -, -, -, -, hb4⟩ := proveLaterT_some lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2
    coins.thirdSwitch x2.2.1 cL _ x3 hx3
  have hr3 := (proveLaterT_replayOk lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2 coins.thirdSwitch x2.2.1 cL _
    x3 _ hH3 hx3).2
  obtain ⟨-, -, -, -, hvb⟩ := proveBaseLineT_baseOk lo G tags Gm.w4 x3.1.2.1 x3.1.2.2 coins.base x3.2.1 cL _ x4 _
    hH4 hx4
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [replayOC_run] at hb3
    exact laterOk_of_replayR lr _ tags nttLog _ _ _ _ _ hb3
  · rw [replayOC_run] at hb4
    exact laterOk_of_replayR lr _ tags nttLog _ _ _ _ _ hb4
  · rw [verifyBaseOC_run] at hvb
    exact baseOk_of_verifyBaseR lr _ tags _ _ _ _ _ hvb
  · exact proveLaterT_chainOk lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 log hc hH2 hx2 _
      logF ((b1_pfx1 _ _ _ _ _).trans hpre)
  · intro b3 hb
    obtain rfl : x2.1.2.2 = b3 := Option.some.inj (hb3.symm.trans hb)
    have := proveLaterT_chainOk lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2 coins.thirdSwitch x2.2.1 cL _ x3 _
      (by rw [List.length_append, hc]) hH3 hx3 (replayB lo.bd ⟨Gm.w3, Gm.w4⟩) logF ((b1_pfx2 _ _ _ _ _).trans hpre)
    rw [← hr2] at this
    exact this
  · intro b3 b4 hb hb'
    obtain rfl : x2.1.2.2 = b3 := Option.some.inj (hb3.symm.trans hb)
    have hb'' : (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1.oracle.root x2.1.2.2 x3.1.1).run G = some b4 := by
      rw [← hr2]
      exact hb'
    obtain rfl : x3.1.2.2 = b4 := Option.some.inj (hb4.symm.trans hb'')
    have := proveBaseLineT_chainOk lo G tags Gm.w4 x3.1.2.1 x3.1.2.2 coins.base x3.2.1 cL _ x4 _
      (by simp only [List.length_append, hc]) hH4 hx4 (baseB lo.bd Gm.w4) logF ((b1_pfx3 _ _ _ _ _).trans hpre)
    rw [← hr3] at this
    exact this

/-- **The verifier re-run decodes the prover's first rung and suffix** from `blockBytes b tail`, when the encoder
returned `b` on honest openings of the A and H trees, `b` fits its `u32` length, and the suffix is read back. -/
theorem decodeTower_blockBytes (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (Gm : LaterGeo)
    (hd : Gm.w2.codeLog ≤ 64 ∧ Gm.w3.codeLog ≤ 64 ∧ Gm.w4.codeLog ≤ 64) (aRoot hRoot : Dig) (p : FirstRungP)
    (b : List UInt8) (henc : (firstEncodeOC lo tags Gf aRoot hRoot p).run G = some b) (hb : b.length < 2 ^ 32)
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (lvA lvH : List (Array Dig))
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes)
    (hok : ∀ o ∈ p.cols, OpenOk encA saltsA Gf.a lvA o.pos o.a ∧ OpenOk encH saltsH Gf.h lvH o.pos o.h)
    (tail : LaterTail) (ht : TailOk Gm tail) :
    (jcDecTowerOC Gm (firstDecodeOC lo tags Gf aRoot hRoot) (blockBytes b tail)).run G = some (p, tail) := by
  rw [jcDecTowerOC_run]
  exact TowerBlockTower.decodeTower_encode Gm hd _ b hb p
    (B1Enc.firstDecodeOC_enc lo G tags Gf aRoot hRoot p b henc encA encH saltsA saltsH lvA lvH hrA hrH hok) tail ht

end Suffix

/-! ## 3. Fixture and failure fixture -/

section NonVac

/-- The fixture's columns: no column, one row, depth zero. -/
def b1btG : Cols := ⟨0, 1, 0⟩

/-- A later rung with no round and no column. -/
def b1btP : LaterP := ⟨zeroDig, ⟨⟨Fp.new 0, Fp.new 0⟩, []⟩, []⟩

/-- **Fixture**: it is read back at zero rounds. -/
theorem b1bt_ok : LaterOk b1btG 0 b1btP :=
  ⟨rfl, by decide, fun _ h => by simp [b1btP] at h, rfl, fun _ h => by simp [b1btP] at h⟩

/-- **Failure control**: not at one round. -/
theorem b1bt_fails : ¬ LaterOk b1btG 1 b1btP := fun h => absurd h.1 (by decide)

/-- **Non-vacuity**: the reader's premise on a later rung holds at its round count and fails at another. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := LaterOk b1btG n b1btP ∧ ¬ LaterOk b1btG (n + 1) b1btP

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, b1bt_ok, b1bt_fails⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail
