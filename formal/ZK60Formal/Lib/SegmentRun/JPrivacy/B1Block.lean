/-
Route (b1), D110, item 2c, step 3 (part 3): the tagged twin of the block tower prover
(`QLTowerB.produceBlockTowerOC`).

The prover binds, reads the anchor, folds (prefix `blockStartOC`, the rounds, its re-read), commits W2, absorbs the W2
root, draws the positions, reads the old columns from the stored A and H trees, re-runs its first-rung replay, builds
the suffix, encodes the first rung and re-runs the whole block verifier on its own bytes. In the twin every query the
prover asks first is a fresh point; the replay, the encoder and the verifier re-run are re-asks:

* `encL` (the A then H expansion list: the encoder's and the decode's), `BInfo` (the verifier re-run's decode, bind,
  context and replay lists, the suffix's infos, the start of the re-run's fresh tail);
* **`produceBlockTowerT`**, **`fgt_produceBlockTowerT`** (it forgets to `produceBlockTowerOC`, no premise),
  **`honest_produceBlockTowerT`** (honest at every oracle, given the A and H trees' facts at their log offsets, the
  leaf count over at most `N` rows, the shapes' row counts at most `N` and the later geometry's depths at most 64),
  **`rlog_produceBlockTowerT_le`** (fresh points at most `QLTowerB.blockPB`).

Fixture: the replay list of a block with a one-entry fold block, the W2 commitment next, a two-entry absorb-and-positions
block and no old column fits; failure control: one contiguous block does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BlockPre

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Block

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins initialWeights)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitSourceOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayB baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (makeRoundsOC foldInit)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstBlockReplayOC firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstDecodeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (TailOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (blockStartOC blockCols blockBytes produceBlockTowerOC
  produceBlockTowerOC_bounded blockPB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0OC jcFirstStartOps)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock (fbFold fbAb towerVerifyT toOC_towerVerifyT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCFold (foldRounds_eq_makeRounds)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (expPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackWire (decode_reaskOk_enc)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (maskedFoldT toOC_maskedFoldT honest_maskedFoldT maskedFoldT_some
  rlog_length_le_fgt b1_getElem?_off b1_rlog_ret b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt leafCnt_tree commitSourceOC_some proveSuffixT SInfo
  fgt_proveSuffixT honest_proveSuffixT)
open ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain (chainL chainOk_of)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail (suffixT_tail decodeTower_blockBytes)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockPre (jcFoldRoundsOC_coeff blockStartOC_queries blockStartOC_some
  firstEncodeOC_reaskOk blockCols_some zip_map_pos blockList blockReplay_reaskOk reaskOk_fresh_block
  honest_towerVerifyT_path)

/-! ## 1. Lists -/

section Lists

variable {Q : Type}

theorem b1_get_pfx {l l' : List Q} (hp : l <+: l') {i : ℕ} {q : Q} (h : l[i]? = some q) : l'[i]? = some q := by
  obtain ⟨u, rfl⟩ := hp
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem b1_pfx_app {l m : List Q} (k : List Q) (h : l <+: m) : l <+: m ++ k := h.trans (List.prefix_append _ _)

theorem b1_get_mid (pre m post : List Q) (o : ℕ) (ho : pre.length = o) (x : ℕ) (q : Q) (h : m[x]? = some q) :
    (pre ++ m ++ post)[o + x]? = some q :=
  b1_get_pfx (List.prefix_append (pre ++ m) post) (by rw [b1_getElem?_off _ _ _ _ ho]; exact h)

end Lists

/-- The rounds' twin without the coefficient list: same log, same transcript. -/
theorem fold_noCoeff {L : ℕ} (G : QB L → Dig) (words : List (Fp2 × Fp2)) (s0 : Fp2) (tr : Tr) (cf : List Fp2)
    (r : List Fp2 × Fp2 × Tr × List Fp2) (h : (jcFoldRoundsOC (L := L) words [] s0 tr cf).run G = some r) :
    ∃ r2 : List Fp2 × Fp2 × Tr × List Fp2, (jcFoldRoundsOC (L := L) words [] s0 tr []).run G = some r2 ∧
      r2.2.2.1 = r.2.2.1 ∧
      OC.queries G (jcFoldRoundsOC (L := L) words [] s0 tr []) = OC.queries G (jcFoldRoundsOC (L := L) words [] s0 tr cf) := by
  obtain ⟨hq, hr⟩ := jcFoldRoundsOC_coeff G words [] s0 tr [] cf
  rw [h] at hr
  cases hx : (jcFoldRoundsOC (L := L) words [] s0 tr []).run G with
  | none =>
    rw [hx] at hr
    exact absurd hr (by simp)
  | some r2 =>
    rw [hx] at hr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨r2, rfl, hr.2.2, hq⟩

/-! ## 2. The block tower prover's twin -/

section Block

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The expansion list** (the encoder's and the decode's): the A tree's leaves and nodes at `offA`, then the H tree's
at `offH`, at the old columns' positions. -/
def encL (cL : ℕ) (G : FirstGeo) (offA offH : ℕ) (lvA lvH : List (Array Dig)) (cols : List OldCol) : List ℕ :=
  expPs cL G.a.domain offA lvA (cols.map (·.pos)) G.a.codeLog ++
    expPs cL G.h.domain offH lvH (cols.map (·.pos)) G.h.codeLog

/-- The block prover's position information: the verifier re-run's decode, bind, context and replay lists, the
suffix's infos, and the count where the re-run's fresh tail (the terminal absorb) starts. -/
abbrev BInfo := (List ℕ × List ℕ × List ℕ × List ℕ) × SInfo × ℕ

/-- **The tail of the block twin**: the first-rung replay re-asked, the suffix twin, the encoder re-asked, then the
verifier re-run re-asking every part. -/
def blockTailT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed) (claims : BlockSrc) (outer : Tr)
    (coins : TowerCoins) (offA offH cL : ℕ) (p : FirstRungP) (w2 : Committed) (anchor : Dig) (ws : List Fp2)
    (BL : List ℕ) (c m1 m2 m3 m6 : ℕ) : TOC (QB L) Dig (Option ((List UInt8 × Tr) × BInfo)) :=
  obindC (reaskL BL (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims anchor ws a.oracle.root
    h.oracle.root p)) m6 fun b2 m7 =>
  obindC (proveSuffixT lo tags C.nttLog C.later w2 b2 coins m3 cL m7) m7 fun sfx m8 =>
  obindC (reaskL (encL cL G offA offH a.oracle.tree h.oracle.tree p.cols)
    (firstEncodeOC lo tags G a.oracle.root h.oracle.root p)) m8 fun b m9 =>
  if b.length < 2 ^ 32 then
    obindC (towerVerifyT lo tags G C claims outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
      (claims.h.map Prod.snd) (blockBytes b sfx.1.1) (encL cL G offA offH a.oracle.tree h.oracle.tree p.cols)
      ((List.range (m1 - c)).map (c + ·)) ((List.range (m2 - m1)).map (m1 + ·))
      (BL ++ (List.range (firstRepB lo.bd G)).map (m6 + ·))
      (fun _ => chainL sfx.2.1 (replayB lo.bd ⟨C.later.w2, C.later.w3⟩))
      (fun _ => chainL sfx.2.2.1 (replayB lo.bd ⟨C.later.w3, C.later.w4⟩))
      (fun _ => chainL sfx.2.2.2 (baseB lo.bd C.later.w4))) m9 fun endTr _ =>
      ret (some ((blockBytes b sfx.1.1, endTr),
        ((encL cL G offA offH a.oracle.tree h.oracle.tree p.cols, (List.range (m1 - c)).map (c + ·),
          (List.range (m2 - m1)).map (m1 + ·), BL ++ (List.range (firstRepB lo.bd G)).map (m6 + ·)), sfx.2, m9)))
  else ret none

/-- **The block tower prover's twin**: the bind, the anchor, the fold, the W2 commitment, the absorb and the positions
fresh; then `blockTailT` with the replay's list `blockList`. -/
def produceBlockTowerT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed) (claims : BlockSrc)
    (outer : Tr) (coins : TowerCoins) (offA offH cL c : ℕ) :
    TOC (QB L) Dig (Option ((List UInt8 × Tr) × BInfo)) :=
  if (a.oracle.shape = G.a ∧ h.oracle.shape = G.h ∧ C.later.w2 = G.w2 ∧ claims.auditOk = true) then
  if (claims.a ≠ [] ∧ claims.h ≠ []) then
  obindC (ret (unionWitness G a.source h.source)) c fun source _ =>
  obindC (ofOC (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
    (claims.h.map Prod.snd) C.allowZero)) c fun r m1 =>
  bindC (ofOC (jcContextOC C.kOpen C.later r.2.1)) m1 fun anchor m2 =>
  obindC (ret (claimBatch G.k G.a.width C.allowZero [(0, claims.a), (G.a.rows, claims.h)] r.2.2)) m2 fun tt _ =>
  obindC (ret (initialWeights (unionShape G) tt.2)) m2 fun coeff _ =>
  obindC (maskedFoldT (unionShape G) coeff source.data source.pads (source.u.take G.uWords)
    (blockStartOC C.kOpen G anchor a.oracle.root h.oracle.root tt.1 C.allowZero) m2) m2 fun fs m3 =>
  obindC (ret (ProverCommit.switchPack (unionShape G) G.w2 fs.2 source.u coins.firstSwitch)) m3 fun w2data _ =>
  obindC (ofOC (commitSourceOC lo tags G.w2 w2data coins.firstSwitch.salts)) m3 fun w2 m4 =>
  bindC (ofOC (jcAbOC fs.2.tr (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList)) m4 fun t m5 =>
  obindC (ofOC (jcChIdxOC t G.a.checks G.a.domain)) m5 fun pr m6 =>
  obindC (ret (blockCols a h pr.1)) m6 fun cols _ =>
  blockTailT lo tags G C a h claims outer coins offA offH cL ⟨w2.oracle.root, fs.1, cols⟩ w2 anchor r.2.2
    (blockList cL G offA offH a.oracle.tree h.oracle.tree m2 m3 m4 m6 pr.1 cols) c m1 m2 m3 m6
  else ret none
  else ret none

theorem fgt_blockTailT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed) (claims : BlockSrc)
    (outer : Tr) (coins : TowerCoins) (offA offH cL : ℕ) (p : FirstRungP) (w2 : Committed) (anchor : Dig)
    (ws : List Fp2) (BL : List ℕ) (c m1 m2 m3 m6 : ℕ) :
    fgt (Option.map Prod.fst) (blockTailT lo tags G C a h claims outer coins offA offH cL p w2 anchor ws BL c m1 m2 m3 m6)
      = obind (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims anchor ws a.oracle.root
          h.oracle.root p) fun b2 =>
        obind (QLTowerP.proveSuffixOC lo tags C.nttLog C.later w2 b2 coins) fun sfx =>
        obind (firstEncodeOC lo tags G a.oracle.root h.oracle.root p) fun b =>
        if b.length < 2 ^ 32 then
          obind (QLFirstW.towerVerifyOC lo tags G C claims outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
            (claims.h.map Prod.snd) (blockBytes b sfx.1)) fun endTr =>
          .ret (some (blockBytes b sfx.1, endTr))
        else .ret none := by
  unfold blockTailT
  refine fgt_obindC_eq rfl _ m6 _ (toOC_reaskL _ _) fun b2 m7 => ?_
  refine fgt_obindC_fst rfl _ m7 _ (fgt_proveSuffixT lo _ _ _ _ _ _ m3 cL m7) fun sfx m8 => ?_
  refine fgt_obindC_eq rfl _ m8 _ (toOC_reaskL _ _) fun b m9 => ?_
  split_ifs
  · exact fgt_obindC_eq rfl _ m9 _ (toOC_towerVerifyT lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun endTr _ => rfl
  · rfl

/-- **The twin forgets to the block tower prover**, with no premise. -/
theorem fgt_produceBlockTowerT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (offA offH cL c : ℕ) :
    fgt (Option.map Prod.fst) (produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c) =
      produceBlockTowerOC lo tags G C a h claims outer coins := by
  unfold produceBlockTowerT produceBlockTowerOC
  split_ifs
  · refine fgt_obindC_eq rfl _ c _ rfl fun source _ => ?_
    refine fgt_obindC_eq rfl _ c _ (toOC_ofOC _) fun r m1 => ?_
    refine fgt_bindC_ofOC _ m1 _ fun anchor m2 => ?_
    refine fgt_obindC_eq rfl _ m2 _ rfl fun tt _ => ?_
    refine fgt_obindC_eq rfl _ m2 _ rfl fun coeff _ => ?_
    refine fgt_obindC_eq rfl _ m2 _ (toOC_maskedFoldT _ _ _ _ _ _ m2) fun fs m3 => ?_
    refine fgt_obindC_eq rfl _ m3 _ rfl fun w2data _ => ?_
    refine fgt_obindC_eq rfl _ m3 _ (toOC_ofOC _) fun w2 m4 => ?_
    refine fgt_bindC_ofOC _ m4 _ fun t m5 => ?_
    refine fgt_obindC_eq rfl _ m5 _ (toOC_ofOC _) fun pr m6 => ?_
    refine fgt_obindC_eq rfl _ m6 _ rfl fun cols _ => ?_
    exact fgt_blockTailT lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rfl
  · rfl

/-- **The block twin's fresh-point count** is within the block prover's budget on every oracle. -/
theorem rlog_produceBlockTowerT_le (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
    (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (offA offH cL c : ℕ) :
    (rlog Gr (produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c)).length ≤
      blockPB lo.bd G C claims :=
  rlog_length_le_fgt Gr _ _ _ (fgt_produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c)
    (produceBlockTowerOC_bounded lo tags G C a h claims outer coins)

/-- **The tail is honest** at a log `L6` (of length `m6`) holding, in order, the bind block from `c`, the anchor block
from `m1`, and the W2 tree at `m3`; given the replay's, the encoder's and the decode's lists at `L6`. -/
theorem honest_blockTailT (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (offA offH cL N : ℕ) (p : FirstRungP) (w2 : Committed)
    (r : Tr × Dig × List Fp2) (BL : List ℕ) (c m1 m2 m3 m6 : ℕ) (L0 L6 : List (QB L)) (hL0 : L0.length = c)
    (hL6 : L6.length = m6)
    (hr : (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)
      C.allowZero).run Gr = some r)
    (hm1 : m1 = c + (rlog Gr (ofOC (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
      (claims.h.map Prod.snd) C.allowZero))).length)
    (hm2 : m2 = m1 + (rlog Gr (ofOC (jcContextOC C.kOpen C.later r.2.1))).length)
    (hpX : L0 ++ rlog Gr (ofOC (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
      (claims.h.map Prod.snd) C.allowZero)) ++ rlog Gr (ofOC (jcContextOC C.kOpen C.later r.2.1)) <+: L6)
    (hRep : ReaskOk Gr BL (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims
      ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 a.oracle.root h.oracle.root p) L6)
    (hdt : w2.oracle.tree = (treeOC lo (tags C.later.w2.role) C.later.w2 w2.oracle.rows w2.oracle.salts).run Gr)
    (hcL : ∀ i < C.later.w2.domain,
      (OC.queries Gr (leafF lo (tags C.later.w2.role) w2.oracle.rows w2.oracle.salts i)).length = cL)
    (hLC : LeafCnt lo Gr cL N) (hN3 : C.later.w3.lanes ≤ N) (hN4 : C.later.w4.lanes ≤ N)
    (hNM : (C.later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hlogW : ∀ x q, (OC.queries Gr (treeOC lo (tags C.later.w2.role) C.later.w2 w2.oracle.rows w2.oracle.salts))[x]? =
      some q → L6[m3 + x]? = some q)
    (hE : ReaskOk Gr (encL cL G offA offH a.oracle.tree h.oracle.tree p.cols)
      (firstEncodeOC lo tags G a.oracle.root h.oracle.root p) L6)
    (hDec : ∀ b, (firstEncodeOC lo tags G a.oracle.root h.oracle.root p).run Gr = some b → b.length < 2 ^ 32 →
      ∀ tail, TailOk C.later tail →
        (jcDecTowerOC C.later (firstDecodeOC lo tags G a.oracle.root h.oracle.root) (blockBytes b tail)).run Gr =
          some (p, tail) ∧
        ReaskOk Gr (encL cL G offA offH a.oracle.tree h.oracle.tree p.cols)
          (jcDecTowerOC C.later (firstDecodeOC lo tags G a.oracle.root h.oracle.root) (blockBytes b tail)) L6)
    (hw2 : p.w2Root = w2.oracle.root) :
    Honest Gr (blockTailT lo tags G C a h claims outer coins offA offH cL p w2
      ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 BL c m1 m2 m3 m6) L6 := by
  have hB : ReaskOk Gr ((List.range (m1 - c)).map (c + ·)) (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root
      (claims.a.map Prod.snd) (claims.h.map Prod.snd) C.allowZero) L6 := by
    have h1 := reaskOk_fresh_block Gr (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
      (claims.h.map Prod.snd) C.allowZero) L0 L6 c hL0 (by rw [← rlog_ofOC]; exact (List.prefix_append _ _).trans hpX)
    rwa [hm1, rlog_ofOC, Nat.add_sub_cancel_left]
  have hX : ReaskOk Gr ((List.range (m2 - m1)).map (m1 + ·)) (jcContextOC C.kOpen C.later r.2.1) L6 := by
    have h1 := reaskOk_fresh_block Gr (jcContextOC C.kOpen C.later r.2.1)
      (L0 ++ rlog Gr (ofOC (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
        (claims.h.map Prod.snd) C.allowZero))) L6 m1 (by rw [List.length_append, hL0, hm1])
      (by rw [← rlog_ofOC]; exact hpX)
    rwa [hm2, rlog_ofOC, Nat.add_sub_cancel_left]
  unfold blockTailT
  rw [honest_obindC]
  refine ⟨honest_reaskL Gr _ _ _ hRep, fun b2 hb2 => ?_⟩
  rw [run_reaskL] at hb2
  set R := rlog Gr (reaskL BL (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims
    ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 a.oracle.root h.oracle.root p)) with hR
  have hHS := honest_proveSuffixT lo Gr tags C.nttLog C.later w2 b2 coins m3 cL N (m6 + R.length) (L6 ++ R)
    (by rw [List.length_append, hL6]) hdt hcL hLC hN3 hN4 hNM h64 fun x q hx => b1_get_pfx (List.prefix_append _ _)
      (hlogW x q hx)
  have hF : ReaskOk Gr (BL ++ (List.range (firstRepB lo.bd G)).map (m6 + ·)) (firstBlockReplayOC lo tags G C.kOpen
      C.nttLog C.allowZero claims ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 a.oracle.root h.oracle.root p)
      (L6 ++ R) :=
    chainOk_of Gr BL _ L6 R [] (L6 ++ R) m6 m6 _ hL6 (reaskOk_mono Gr _ _ L6 _ hRep (List.prefix_append _ _))
      (by rw [hR, rlog_reaskL]; rfl) (by simp) (List.prefix_refl _)
  rw [honest_obindC]
  refine ⟨hHS, fun sfx hsfx => ?_⟩
  obtain ⟨hT, hc1, hc2, hc3⟩ := suffixT_tail lo Gr tags C.nttLog C.later w2 b2 coins m3 cL (m6 + R.length) sfx
    (L6 ++ R) (by rw [List.length_append, hL6]) hHS hsfx _ (List.prefix_refl _)
  rw [honest_obindC]
  refine ⟨honest_reaskL Gr _ _ _ (reaskOk_mono Gr _ _ L6 _ hE (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))),
    fun b hb => ?_⟩
  rw [run_reaskL] at hb
  split_ifs with g3
  swap
  · trivial
  rw [honest_obindC]
  refine ⟨?_, fun _ _ => trivial⟩
  obtain ⟨hdec, hD⟩ := hDec b hb g3 sfx.1.1 hT
  refine honest_towerVerifyT_path lo Gr tags G C claims outer _ _ _ _ _ _ _ _ _ _ _ _ _
    (reaskOk_mono Gr _ _ L6 _ hD (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))))
    (reaskOk_mono Gr _ _ L6 _ hB (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))))
    (fun r' hr' => ?_) (fun d r' hd hr' => ?_) (fun d r' b2' hd hr' hb2' => ?_)
    (fun d r' b2' b3 hd hr' hb2' hb3 => ?_) (fun d r' b2' b3 b4 hd hr' hb2' hb3 hb4 => ?_)
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    exact reaskOk_mono Gr _ _ L6 _ hX (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _))))
  · obtain rfl : (p, sfx.1.1) = d := Option.some.inj (hdec.symm.trans hd)
    obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    exact reaskOk_mono Gr _ _ _ _ hF (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))
  · obtain rfl : (p, sfx.1.1) = d := Option.some.inj (hdec.symm.trans hd)
    obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    show ReaskOk Gr _ (QLAuth.replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ p.w2Root b2 sfx.1.1.second) _
    rw [hw2]
    exact reaskOk_mono Gr _ _ _ _ hc1 (List.prefix_append _ _)
  · obtain rfl : (p, sfx.1.1) = d := Option.some.inj (hdec.symm.trans hd)
    obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    change (QLAuth.replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ p.w2Root b2 sfx.1.1.second).run Gr = some b3
      at hb3
    rw [hw2] at hb3
    exact reaskOk_mono Gr _ _ _ _ (hc2 b3 hb3) (List.prefix_append _ _)
  · obtain rfl : (p, sfx.1.1) = d := Option.some.inj (hdec.symm.trans hd)
    obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    change (QLAuth.replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ p.w2Root b2 sfx.1.1.second).run Gr = some b3
      at hb3
    rw [hw2] at hb3
    exact reaskOk_mono Gr _ _ _ _ (hc3 b3 b4 hb3 hb4) (List.prefix_append _ _)

/-- **The block twin is honest** at every oracle, given the A and H trees committed earlier at `Gr` (stored levels,
row counts, logs at `offA` and `offH`), the leaf count over at most `N` rows with every committed shape's row count at
most `N`, and the later geometry's depths at most 64. -/
theorem honest_produceBlockTowerT (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
    (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (offA offH cL N c : ℕ)
    (log : List (QB L)) (hc : log.length = c)
    (hdA : a.oracle.tree = (treeOC lo (tags G.a.role) G.a a.oracle.rows a.oracle.salts).run Gr)
    (hdH : h.oracle.tree = (treeOC lo (tags G.h.role) G.h h.oracle.rows h.oracle.salts).run Gr)
    (hrA : a.oracle.rows.length = G.a.lanes) (hrH : h.oracle.rows.length = G.h.lanes)
    (hlogA : ∀ x q, (OC.queries Gr (treeOC lo (tags G.a.role) G.a a.oracle.rows a.oracle.salts))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries Gr (treeOC lo (tags G.h.role) G.h h.oracle.rows h.oracle.salts))[x]? = some q →
      log[offH + x]? = some q)
    (hLC : LeafCnt lo Gr cL N) (hNA : G.a.lanes ≤ N) (hNH : G.h.lanes ≤ N) (hN2 : G.w2.lanes ≤ N)
    (hN3 : C.later.w3.lanes ≤ N) (hN4 : C.later.w4.lanes ≤ N) (hNM : (C.later.w4.withRole .baseMask).lanes ≤ N)
    (h64 : 64 ≤ L) (hd : C.later.w2.codeLog ≤ 64 ∧ C.later.w3.codeLog ≤ 64 ∧ C.later.w4.codeLog ≤ 64) :
    Honest Gr (produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c) log := by
  have hcA := leafCnt_tree lo Gr cL N hLC (tags G.a.role) G.a a.oracle.rows a.oracle.salts (hrA ▸ hNA)
  have hcH := leafCnt_tree lo Gr cL N hLC (tags G.h.role) G.h h.oracle.rows h.oracle.salts (hrH ▸ hNH)
  unfold produceBlockTowerT
  split_ifs with g1 g2
  swap
  · trivial
  swap
  · trivial
  -- the union witness
  rw [honest_obindC]
  refine ⟨trivial, fun source _ => ?_⟩
  rw [b1_rlog_ret, List.append_nil]
  -- the bind (fresh)
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ log, fun r hr => ?_⟩
  rw [run_ofOC] at hr
  -- the anchor (fresh)
  rw [honest_bindC]
  refine ⟨honest_ofOC Gr _ _, ?_⟩
  rw [run_ofOC]
  -- the claim batch and the weights (pure)
  rw [honest_obindC]
  refine ⟨trivial, fun tt htt => ?_⟩
  rw [b1_run_ret] at htt
  rw [b1_rlog_ret, List.append_nil]
  obtain ⟨tgt, ts⟩ := tt
  dsimp only
  rw [honest_obindC]
  refine ⟨trivial, fun coeff _ => ?_⟩
  rw [b1_rlog_ret, List.append_nil]
  -- the fold (fresh, its re-read re-asked)
  rw [honest_obindC]
  refine ⟨honest_maskedFoldT Gr _ _ _ _ _ _ _ _ (by simp only [List.length_append, hc]), fun fs hfs => ?_⟩
  obtain ⟨fp, nx⟩ := fs
  obtain ⟨r0, words, s', h0, h1, hfp, hnx, hrl⟩ := maskedFoldT_some Gr _ _ _ _ _ _ _ fp nx hfs
  obtain ⟨eps, tr, hdr, hr0⟩ := blockStartOC_some Gr _ _ _ _ _ _ _ _ r0 h0
  subst hr0 hfp
  -- the W2 commitment (fresh)
  rw [honest_obindC]
  refine ⟨trivial, fun w2data _ => ?_⟩
  rw [b1_rlog_ret, List.append_nil]
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ _, fun w2 hw2 => ?_⟩
  rw [run_ofOC] at hw2
  obtain ⟨hwq, hwt, -, hwr⟩ := commitSourceOC_some lo Gr tags G.w2 w2data _ w2 hw2
  -- the absorb and the positions (fresh)
  rw [honest_bindC]
  refine ⟨honest_ofOC Gr _ _, ?_⟩
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ _, fun pr hpr => ?_⟩
  simp only [run_ofOC] at hpr
  obtain ⟨pos, tP⟩ := pr
  -- the old columns (pure)
  rw [honest_obindC]
  refine ⟨trivial, fun cols hcols => ?_⟩
  rw [b1_run_ret] at hcols
  rw [b1_rlog_ret, List.append_nil]
  obtain ⟨hcp, hco⟩ := blockCols_some a h pos cols hcols
  have hok : ∀ o ∈ cols,
      ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols.OpenOk a.oracle.rows a.oracle.salts G.a
          ((treeOC lo (tags G.a.role) G.a a.oracle.rows a.oracle.salts).run Gr) o.pos o.a ∧
        ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols.OpenOk h.oracle.rows h.oracle.salts G.h
          ((treeOC lo (tags G.h.role) G.h h.oracle.rows h.oracle.salts).run Gr) o.pos o.h := by
    intro o ho
    have := hco o ho
    rw [g1.1, g1.2.1, hdA, hdH] at this
    exact this
  -- the rounds, without the coefficient list
  have hfe := foldRounds_eq_makeRounds Gr _ _ _ _ _ words s' h1
  obtain ⟨r2, hf2, hr2t, hq2⟩ := fold_noCoeff Gr words _ tr _ _ hfe.2
  have hq3 := hfe.1.symm.trans hq2.symm
  have hab : fbAb (L := L) (⟨w2.oracle.root, ⟨maskCubeSum (unionShape G).rowVars (source.u.take G.uWords), words⟩,
      cols⟩ : FirstRungP) r2 =
      jcAbOC nx.tr (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList := by
    unfold fbAb
    rw [hr2t, hnx]
  -- the tail
  exact honest_blockTailT lo Gr tags G C a h claims outer coins offA offH cL N
    ⟨w2.oracle.root, ⟨maskCubeSum (unionShape G).rowVars (source.u.take G.uWords), words⟩, cols⟩ w2 r _ c _ _ _ _ log _ hc
    (by simp only [List.length_append, hc]) hr rfl rfl (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _
      (List.prefix_refl _)))))
    (by
      rw [hdA, hdH]
      exact blockReplay_reaskOk lo Gr tags G C claims ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 a.oracle.root
        h.oracle.root ⟨w2.oracle.root, ⟨maskCubeSum (unionShape G).rowVars (source.u.take G.uWords), words⟩, cols⟩ tgt ts
        htt eps tr hdr r2
        hf2 pos tP (by rw [hab]; exact hpr) cL _ _ _ _ _ _ (by simp only [List.length_append, hc])
        (by rw [hrl, blockStartOC_queries, hq3]; simp only [List.append_assoc]; try rfl)
        (by rw [hab]; simp only [rlog_ofOC, run_ofOC]) a.oracle.rows h.oracle.rows a.oracle.salts h.oracle.salts hcA
        hcH h64 offA offH (fun x q hx => b1_get_pfx (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))
          (hlogA x q hx)) (fun x q hx => b1_get_pfx (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))
          (hlogH x q hx)) (fun x hx => by
            rw [← hcp] at hx
            obtain ⟨e1, e2⟩ := zip_map_pos cols x hx
            rw [e1]
            exact hok x.2 e2))
    (by rw [g1.2.2.1]; exact hwt) (by rw [g1.2.2.1]; exact leafCnt_tree lo Gr cL N hLC _ G.w2 _ _ (hwr ▸ hN2))
    hLC hN3 hN4 hNM h64
    (fun x q hx => by
      rw [g1.2.2.1, ← hwq, ← rlog_ofOC] at hx
      exact b1_get_pfx (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))
        (by rw [b1_getElem?_off _ _ _ _ (by simp only [List.length_append, hc])]; exact hx))
    (by
      rw [hdA, hdH]
      exact reaskOk_mono Gr _ _ log _ (firstEncodeOC_reaskOk lo Gr tags G a.oracle.root h.oracle.root _
        a.oracle.rows h.oracle.rows a.oracle.salts h.oracle.salts cL hcA hcH h64 offA offH log hlogA hlogH hrA hrH hok)
        (by simp only [List.append_assoc]; exact List.prefix_append _ _))
    (fun b hb hb32 tail ht => ⟨decodeTower_blockBytes lo Gr tags G C.later hd _ _ _ b hb hb32 a.oracle.rows
      h.oracle.rows a.oracle.salts h.oracle.salts _ _ hrA hrH hok tail ht, by
        rw [hdA, hdH]
        exact reaskOk_mono Gr _ _ log _ (decode_reaskOk_enc lo Gr tags G C.later _ _ _ b hb hb32 tail a.oracle.rows
          h.oracle.rows a.oracle.salts h.oracle.salts cL hcA hcH h64 offA offH log hlogA hlogH hrA hrH hok)
          (by simp only [List.append_assoc]; exact List.prefix_append _ _)⟩)
    rfl

end Block

/-! ## 3. Fixture and failure fixture -/

section NonVac

theorem b1bk_list : blockList 0 ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.ncSkewGeo 0 0 [] [] 0 1 2 4 [] [] =
    [0] ++ [2, 3] := rfl

/-- **Fixture**: a block whose fold block is position `0`, whose W2 commitment is position `1` and whose
absorb-and-positions block is `2, 3` has a replay list fitting the re-asked part `[7, 9, 10]` of `[7, 8, 9, 10]`. -/
theorem b1bk_fits :
    ListOk (blockList 0 ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.ncSkewGeo 0 0 [] [] 0 1 2 4 [] []) [7, 9, 10]
      [7, 8, 9, 10] := by
  rw [b1bk_list, show ([7, 9, 10] : List ℕ) = [7] ++ [9, 10] from rfl]
  exact listOk_append [0] [2, 3] [7] [9, 10] [7, 8, 9, 10] rfl (listOk_range 0 [7] _ (by decide))
    (listOk_range 2 [9, 10] _ (by decide))

/-- **Failure control**: the one block `0, 1, 2` (the W2 commitment inside the re-asked part) does not fit. -/
theorem b1bk_fails : ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10] := by
  intro h
  have := (h 1 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: the block replay list, with the W2 commitment between its two transcript blocks, fits the log;
the failure control: one contiguous block does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = blockList 0 ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.ncSkewGeo 0 0 [] [] 0 1 2 4 [] []
  honestAccepts ps := ListOk ps [7, 9, 10] [7, 8, 9, 10] ∧ ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, b1bk_fits, b1bk_fails⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Block
